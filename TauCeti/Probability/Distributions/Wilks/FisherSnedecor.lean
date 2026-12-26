/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.FisherSnedecor.Basic
public import TauCeti.Probability.Distributions.Wilks.Basic

/-!
# The exact F law for Wilks' lambda in one dimension

For a single response, let `E > 0` and `H ≥ 0` be the error and hypothesis sums of squares
with positive degrees of freedom `ν` and `q`, respectively. Wilks' lambda is `Λ = E / (E + H)`,
so the ratio of mean squares `(H / q) / (E / ν)` equals `(ν / q) * ((1 - Λ) / Λ)`.

`TauCeti.Probability.map_wilksMeasure_one_left_eq_fisherSnedecorMeasure` shows that
if `Λ` has law `wilksMeasure 1 ν q`, this ratio has law `F(q, ν)`. The measure identity
also holds when either degree is zero, in which case both measures vanish.

## References

* J. I. Marden, *Multivariate Statistics: Old School*, 2015, Exercise 7.6.7
  (the single-response case with positive degrees of freedom).
-/

public section

namespace TauCeti.Probability

/-- In dimension one, the image of Wilks' law under `x ↦ (ν / q) * ((1 - x) / x)` is
`F(q, ν)`. If either degree of freedom is zero, both measures are zero. -/
theorem map_wilksMeasure_one_left_eq_fisherSnedecorMeasure (ν q : ℕ) :
    (wilksMeasure 1 ν q).map (fun x ↦ (ν : ℝ) / q * ((1 - x) / x)) =
      fisherSnedecorMeasure q ν := by
  rw [wilksMeasure_one_left]
  exact betaMeasure_map_eq_fisherSnedecorMeasure (Nat.cast_nonneg _) (Nat.cast_nonneg _)

end TauCeti.Probability
