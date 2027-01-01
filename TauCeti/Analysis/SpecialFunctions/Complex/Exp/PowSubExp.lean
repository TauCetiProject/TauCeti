/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Complex.Basic
import TauCeti.Analysis.Normed.Ring.ProdSubProd

/-!
# Comparing `∏ i, z i` with `exp (∑ i, (z i - 1))`

For a finite family of complex numbers `z i` in the closed unit disc,
`‖∏ i, z i - exp (∑ i, (z i - 1))‖ ≤ 2 * ∑ i, ‖z i - 1‖ ^ 2`. Taking `n` equal factors gives the
special case: for `z` in the closed unit disc, `z ^ n` differs from `exp (n (z - 1))` by at most
`2 n ‖z - 1‖ ^ 2`. When each `z i` is the value at a point of the characteristic function of a law
`μ i`, `exp (∑ i, (z i - 1))` is the value of that of the compound Poisson law with jump measure
`∑ i, μ i`, and the estimate compares a sum of independent draws, one from each `μ i`, with that
compound Poisson law. For `n` equal factors, it compares a sum of `n` independent draws from a law
`μ` with the sum of a Poisson number of them, of mean `n`.

## Main results

* `Complex.norm_prod_sub_exp_sum_sub_one_le`: the product estimate for a finite product of
  arbitrary (not necessarily equal) factors.
* `Complex.norm_pow_sub_exp_natCast_mul_sub_one_le`: its special case for the power `z ^ n`.

## References

* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, Addison-Wesley, 1954, §24, where accompanying infinitely divisible laws are
  introduced.
-/

public section

namespace Complex

/-- For a finite family of complex numbers in the closed unit disc, the product `∏ i ∈ s, z i`
differs from `exp (∑ i ∈ s, (z i - 1))` by at most `2 ∑ i ∈ s, ‖z i - 1‖ ^ 2`. -/
theorem norm_prod_sub_exp_sum_sub_one_le {ι : Type*} (s : Finset ι) {z : ι → ℂ}
    (hz : ∀ i ∈ s, ‖z i‖ ≤ 1) :
    ‖∏ i ∈ s, z i - Complex.exp (∑ i ∈ s, (z i - 1))‖ ≤ 2 * ∑ i ∈ s, ‖z i - 1‖ ^ 2 := by
  have hexp (i : ι) (hi : i ∈ s) : ‖Complex.exp (z i - 1)‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff, Complex.sub_re, Complex.one_re, sub_nonpos]
    exact (Complex.re_le_norm _).trans (hz i hi)
  rw [Complex.exp_sum]
  refine (TauCeti.norm_prod_sub_prod_le_sum_norm_sub s hz hexp).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  rcases le_or_gt ‖z i - 1‖ 1 with h | h
  · have hquad := Complex.norm_exp_sub_one_sub_id_le h
    rw [norm_sub_rev, show Complex.exp (z i - 1) - z i =
      Complex.exp (z i - 1) - 1 - (z i - 1) by ring]
    linarith [sq_nonneg ‖z i - 1‖]
  · have : ‖z i - Complex.exp (z i - 1)‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith [hz i hi, hexp i hi])
    nlinarith

/-- For `‖z‖ ≤ 1`, the power `z ^ n` differs from `exp (n (z - 1))` by at most
`2 n ‖z - 1‖ ^ 2`. -/
theorem norm_pow_sub_exp_natCast_mul_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z ^ n - exp (n * (z - 1))‖ ≤ 2 * n * ‖z - 1‖ ^ 2 := by
  have h := norm_prod_sub_exp_sum_sub_one_le (Finset.range n) (z := fun _ ↦ z)
    (fun _ _ ↦ hz)
  simpa only [Finset.prod_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_assoc] using h

end Complex
