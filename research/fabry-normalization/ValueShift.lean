import Target

open Filter

namespace FabryGap

def gap (n : ℕ → ℕ) : Prop :=
  Tendsto (fun k : ℕ => (n k : ℝ) / ((k : ℝ) + 1)) atTop atTop

theorem gap_tail (n : ℕ → ℕ) (given : gap n) : gap (fun k => n (k+1)) := by
  have moved := (tendsto_add_atTop_iff_nat 1).mpr given
  apply tendsto_atTop_mono _ moved
  intro k
  change (n (k+1) : ℝ) / (((k+1 : ℕ) : ℝ) + 1) ≤ (n (k+1) : ℝ) / ((k : ℝ) + 1)
  push_cast
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

def cons {α : Type*} (head : α) (tail : ℕ → α) : ℕ → α
  | 0 => head
  | k+1 => tail k

theorem gap_cons (head : ℕ) (n : ℕ → ℕ) (given : gap n) : gap (cons head n) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  apply tendsto_atTop.mpr
  intro bound
  filter_upwards [(tendsto_atTop.mp given) (2 * max bound 0)] with k large
  change bound ≤ (n k : ℝ) / (((k+1 : ℕ) : ℝ) + 1)
  push_cast
  have denominator : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have upper := (le_div_iff₀ denominator).mp large
  apply (le_div_iff₀ (by positivity)).mpr
  have margin : 0 ≤ (max bound 0 : ℝ) * (k : ℝ) :=
    mul_nonneg (le_max_right _ _) (Nat.cast_nonneg _)
  have liftBound := mul_le_mul_of_nonneg_right (le_max_left bound 0)
    (show 0 ≤ ((k : ℝ) + 1) + 1 by positivity)
  nlinarith only [upper, margin, liftBound]

theorem tail_series {n : ℕ → ℕ} {a : ℕ → ℂ} {f : ℂ → ℂ}
    (series : ∀ z, HasSum (fun k => a k * z ^ n k) (f z)) :
    ∀ z, HasSum (fun k => a (k+1) * z ^ n (k+1)) (f z - a 0 * z ^ n 0) := by
  intro z
  simpa only [Finset.range_one, Finset.sum_singleton] using
    (hasSum_nat_add_iff' (f := fun k => a k * z ^ n k) 1).mpr (series z)

theorem zero_case_suffices
    (zeroCase : ∀ (n : ℕ → ℕ) (a : ℕ → ℂ) (f : ℂ → ℂ),
      StrictMono n → (∀ k, a k ≠ 0) → Differentiable ℂ f →
      (∀ z : ℂ, HasSum (fun k => a k * z ^ n k) (f z)) → gap n →
      Set.Infinite {z : ℂ | f z = 0}) :
    wishpool_target_prop := by
  intro n a f increasing nonzero diff series sparse w
  by_cases wZero : w = 0
  · subst w
    exact zeroCase n a f increasing nonzero diff series sparse
  let shifted : ℂ → ℂ := fun z => f z - w
  have shiftedDiff : Differentiable ℂ shifted := diff.sub_const w
  have applyShift (n' : ℕ → ℕ) (a' : ℕ → ℂ) (inc : StrictMono n')
      (nz : ∀ k, a' k ≠ 0) (hs : ∀ z, HasSum (fun k => a' k * z ^ n' k) (shifted z))
      (hg : gap n') :
      Set.Infinite {z : ℂ | f z = w} := by
    simpa only [shifted, sub_eq_zero] using zeroCase n' a' shifted inc nz shiftedDiff hs hg
  by_cases first : n 0 = 0
  · by_cases vanishes : a 0 = w
    · apply applyShift (fun k => n (k+1)) (fun k => a (k+1))
      · exact increasing.comp (fun _ _ h => Nat.add_lt_add_right h 1)
      · exact fun k => nonzero (k+1)
      · intro z
        simpa only [first, pow_zero, mul_one, vanishes, shifted] using tail_series series z
      · exact gap_tail n sparse
    · let a' := cons (a 0 - w) (fun k => a (k+1))
      apply applyShift n a' increasing
      · intro k
        cases k with
        | zero => exact sub_ne_zero.mpr vanishes
        | succ k => exact nonzero (k+1)
      · intro z
        apply (hasSum_nat_add_iff' (f := fun k => a' k * z ^ n k) 1).mp
        simp only [Finset.range_one, Finset.sum_singleton, a', cons, first, pow_zero, mul_one, shifted]
        convert tail_series series z using 1
        simp only [first, pow_zero, mul_one]
        ring
      · exact sparse
  · let n' := cons 0 n
    let a' := cons (-w) a
    have nPositive : 0 < n 0 := Nat.pos_of_ne_zero first
    apply applyShift n' a'
    · apply strictMono_nat_of_lt_succ
      intro k
      cases k with
      | zero => exact nPositive
      | succ k => exact increasing (Nat.lt_succ_self k)
    · intro k
      cases k with
      | zero => exact neg_ne_zero.mpr wZero
      | succ k => exact nonzero k
    · intro z
      apply (hasSum_nat_add_iff' (f := fun k => a' k * z ^ n' k) 1).mp
      simpa only [Finset.range_one, Finset.sum_singleton, a', n', cons, pow_zero, mul_one, shifted,
        sub_neg_eq_add, sub_add_cancel] using series z
    · exact gap_cons 0 n sparse

end FabryGap

#print axioms FabryGap.zero_case_suffices
