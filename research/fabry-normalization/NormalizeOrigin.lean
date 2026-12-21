import ValueShift

open Filter FormalMultilinearSeries

namespace FabryGap

theorem gap_sub_first {n : ℕ → ℕ} (inc : StrictMono n) (gaps : gap n) :
    gap (fun k => n k - n 0) := by
  apply tendsto_atTop.mpr
  intro bound
  filter_upwards [(tendsto_atTop.mp gaps) (bound + (n 0 : ℝ))] with k large
  have pos : 0 < (k : ℝ) + 1 := by positivity
  have denom : 1 ≤ (k : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg k)
  have loss : (n 0 : ℝ) / ((k : ℝ) + 1) ≤ n 0 := by
    apply (div_le_iff₀ pos).2
    simpa using mul_le_mul_of_nonneg_left denom (Nat.cast_nonneg (n 0) : (0 : ℝ) ≤ n 0)
  change bound ≤ ((n k - n 0 : ℕ) : ℝ) / ((k : ℝ) + 1)
  rw [Nat.cast_sub (inc.monotone (Nat.zero_le k)), sub_div]
  linarith

/-- A scalar power series that converges everywhere defines an entire function. -/
theorem differentiable_of_full_series {c : ℕ → ℂ} {g : ℂ → ℂ}
    (series : ∀ z, HasSum (fun j => c j * z ^ j) (g z)) : Differentiable ℂ g := by
  let p := ofScalars ℂ c
  have rad : p.radius = ⊤ := by
    apply p.radius_eq_top_of_summable_norm
    intro r
    have absolute := (series ((r : ℝ) : ℂ)).summable.norm
    simpa [p, ofScalars_norm, norm_mul, norm_pow, Complex.norm_real, abs_of_nonneg r.2] using absolute
  have all : HasFPowerSeriesOnBall g p 0 ⊤ := by
    refine ⟨by rw [rad], by simp, ?_⟩
    intro z _
    simpa [p, ofScalars_apply_eq, smul_eq_mul, mul_comm] using series z
  intro z
  exact (all.analyticAt_of_mem (by simp)).differentiableAt

/-- Dividing by the first nonzero monomial leaves an entire Fabry series
with exponent zero and coefficient one at its first term. -/
theorem normalize_first_monomial (n : ℕ → ℕ) (a : ℕ → ℂ) (f : ℂ → ℂ)
    (inc : StrictMono n) (nz : ∀ k, a k ≠ 0)
    (series : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) (gaps : gap n) :
    ∃ (m : ℕ → ℕ) (b : ℕ → ℂ) (g : ℂ → ℂ),
      StrictMono m ∧ (∀ k, b k ≠ 0) ∧ m 0 = 0 ∧ b 0 = 1 ∧ gap m ∧ Differentiable ℂ g ∧
      (∀ z, HasSum (fun k => b k * z ^ m k) (g z)) ∧
      (∀ z, f z = a 0 * z ^ n 0 * g z) := by
  let m := fun k => n k - n 0
  let b := fun k => (a 0)⁻¹ * a k
  let g := fun z : ℂ => ∑' k, b k * z ^ m k
  have moved (k : ℕ) : n 0 + m k = n k := Nat.add_sub_of_le (inc.monotone (Nat.zero_le k))
  have mono : StrictMono m := by
    intro i j hij
    have h := inc hij
    rw [← moved i, ← moved j] at h
    omega
  have nonzero (k : ℕ) : b k ≠ 0 := mul_ne_zero (inv_ne_zero (nz 0)) (nz k)
  have mzero : m 0 = 0 := Nat.sub_self _
  have bone : b 0 = 1 := inv_mul_cancel₀ (nz 0)
  have normalized (z : ℂ) : HasSum (fun k => b k * z ^ m k) (g z) := by
    apply Summable.hasSum
    by_cases zero : z = 0
    · subst z
      refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).summable.congr ?_
      intro k
      by_cases first : k = 0
      · subst k
        simp [mzero, bone]
      · have mpos : 0 < m k := mzero ▸ mono (Nat.pos_of_ne_zero first)
        simp [first, zero_pow (ne_of_gt mpos)]
    · have h := (series z).mul_left ((a 0 * z ^ n 0)⁻¹)
      apply h.summable.congr
      intro k
      change (a 0 * z ^ n 0)⁻¹ * (a k * z ^ n k) = b k * z ^ m k
      rw [← moved k, pow_add]
      dsimp [b]
      field_simp [nz 0, zero]
  let c := Function.extend m b (fun _ => 0)
  have dense (z : ℂ) : HasSum (fun j => c j * z ^ j) (g z) := by
    rw [← mono.injective.hasSum_iff]
    · simpa [c, Function.comp_def, mono.injective.extend_apply] using normalized z
    · intro j absent
      change ¬ ∃ k, m k = j at absent
      simp [c, absent]
  refine ⟨m,b,g,mono,nonzero,mzero,bone,gap_sub_first inc gaps,
    differentiable_of_full_series dense,normalized,fun z => ?_⟩
  have recovered := (normalized z).mul_left (a 0 * z ^ n 0)
  apply (series z).unique
  refine recovered.congr_fun ?_
  intro k
  change a k * z ^ n k = (a 0 * z ^ n 0) * (b k * z ^ m k)
  rw [← moved k, pow_add]
  dsimp [b]
  field_simp [nz 0]

/-- The zero case only needs to be established for normalized entire
series whose first exponent is zero and whose constant coefficient is one. -/
theorem normalized_zero_case_suffices
    (normalized : ∀ (n : ℕ → ℕ) (a : ℕ → ℂ) (f : ℂ → ℂ),
      StrictMono n → (∀ k, a k ≠ 0) → n 0 = 0 → a 0 = 1 →
      Differentiable ℂ f → (∀ z, HasSum (fun k => a k * z ^ n k) (f z)) → gap n →
      Set.Infinite {z : ℂ | f z = 0}) : wishpool_target_prop := by
  apply zero_case_suffices
  intro n a f inc nz _ series gaps
  obtain ⟨m,b,g,mono,nonzero,mzero,bone,more,diff,series',factor⟩ :=
    normalize_first_monomial n a f inc nz series gaps
  refine (normalized m b g mono nonzero mzero bone diff series' more).mono ?_
  intro z hz
  change g z = 0 at hz
  change f z = 0
  rw [factor z, hz, mul_zero]

end FabryGap

#print axioms FabryGap.normalized_zero_case_suffices
