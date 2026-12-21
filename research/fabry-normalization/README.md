# Normalizing the origin in the Fabry gap problem

For the frozen Fejér–Pólya conjecture, Lean proves that it suffices to establish infinitely many zeros for series with first exponent zero and constant coefficient one.

First subtract the desired value. This adds, changes, or removes only the constant term. Next divide by the first nonzero monomial and its coefficient. Subtracting the first exponent from every exponent preserves the Fabry condition. The shifted power series converges everywhere and defines the entire extension of the normalized function at the origin. Its zeros are zeros of the original value-shifted function.

The source question is attributed to Fejér and Pólya and was recorded by Erdős. The public discussion provides a separate finite-lower-order result. An external report claims the unrestricted result, and its proof download returned HTTP 521 when checked. The normalized zero case remains open in this draft. [Frozen target](https://github.com/lean4human/L4H-20261216-123751-7D98-FejerPolyaFabryGapEntireFunctionValueDistribution/blob/18a2be0283b8a68e04c2929f600641102d8217dd/lean/targets/proposition/Target.lean) · [Public discussion](https://github.com/lean4human/L4H-20261216-123751-7D98-FejerPolyaFabryGapEntireFunctionValueDistribution/issues/2) · [Erdős Problem 517](https://www.erdosproblems.com/517)

## Verification

From the repository root, with the pinned Lean environment and mathlib cache available, run

```sh
set -eu
repo_root="$(pwd)"
build_dir="$(mktemp -d)"
trap 'rm -rf "$build_dir"' EXIT
cp "$repo_root/lean/targets/proposition/Target.lean" "$build_dir/"
cp "$repo_root/research/fabry-normalization/"*.lean "$build_dir/"
cd lean/environment
lake env sh -eu -c '
  cd "$1"
  export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
  for module in Target ValueShift NormalizeOrigin; do
    lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
  done
' sh "$build_dir"
```

The Lean 4.35.0 audit for `FabryGap.normalized_zero_case_suffices` reports `propext`, `Classical.choice` and `Quot.sound`.

Original research and exposition are provided under CC BY 4.0.
