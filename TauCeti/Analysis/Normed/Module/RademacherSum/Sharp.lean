/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Influence
public import TauCeti.Analysis.Fourier.BooleanCube.Laplacian
public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.OptimalConstant.Basic
import TauCeti.Analysis.Normed.Module.RademacherSum.Hypercontractive
import TauCeti.Probability.Distributions.Rademacher.Moment

/-!
# Sharp low-exponent Rademacher moment comparison

The quadratic mean of the norm of a finite Rademacher sum is at most square root
two times its arithmetic mean. The estimate holds in every real seminormed space,
including complex spaces with scalars restricted to the reals, and needs no
completeness assumption.

The norm of a degree-one Walsh sum is even. The even-function spectral gap and
the pointwise bound on its cube Laplacian give the squared estimate. The cube
Laplacian sums the directional half-differences over all coordinates.

Logarithmic convexity of the moments extends the estimate to the comparison of the `q`-th
with the `p`-th moment, for all `0 < p ≤ 1` and `p ≤ q ≤ 2`, with constant
`2 ^ (1 / p - 1 / q)`. Two equal vectors attain this constant, so it is the value of
`TauCeti.bestSignConstant q p` in that range.

## References

* R. Latała and K. Oleszkiewicz, On the best constant in the Khinchin–Kahane
  inequality, Studia Mathematica 109 (1994), 101–104.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, Analysis in Banach Spaces II,
  Springer, 2017, Notes to §6.2, pp. 48–49.
-/

public section

open Finset
open scoped BigOperators

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private theorem expect_sq_norm_sum_walsh_singleton_smul_le (v : ι → E) :
    (𝔼 x : ι → ZMod 2, ‖∑ i, walsh {i} x • v i‖ ^ 2) ≤
      2 * (𝔼 x : ι → ZMod 2, ‖∑ i, walsh {i} x • v i‖) ^ 2 := by
  let h (x : ι → ZMod 2) := ‖∑ i, walsh {i} x • v i‖
  have hspectral := two_mul_variance_le_totalInfluence_of_add_one_eq (f := h)
    (norm_sum_walsh_singleton_add_one_smul v)
  have henergy : totalInfluence h ≤ 𝔼 x, h x ^ 2 := by
    calc
      _ = 𝔼 x, h x * ∑ i, (h x - h (x + Pi.single i 1)) / 2 := by
        simp only [mul_sum, expect_sum_comm, totalInfluence_def,
          expect_mul_sub_add_single_div_two_eq_influence]
      _ ≤ _ := expect_le_expect fun x _ ↦ by
        simpa only [sq] using
          mul_le_mul_of_nonneg_left
            (sum_norm_sub_add_single_div_two_le_norm_sum_walsh_singleton_smul v x) (norm_nonneg _)
  rw [variance_eq_expect_sq_sub_sq] at hspectral
  linarith

/-- The sharp first-to-second moment inequality for finite Rademacher sums in a
real seminormed space. Two equal vectors with positive seminorm attain the factor `√2`. -/
theorem rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment_one (v : ι → E) :
    rademacherSecondMoment v ≤ Real.sqrt 2 * rademacherMoment 1 v := by
  have h := expect_sq_norm_sum_walsh_singleton_smul_le v
  have hone := cubeNorm_rpow 1 (fun x ↦ ‖∑ i, walsh {i} x • v i‖)
  simp only [Real.rpow_one, abs_norm] at hone
  rw [← cubeNorm_two_sq, ← hone,
    cubeNorm_norm_sum_walsh_singleton_smul_eq_rademacherMoment,
    cubeNorm_norm_sum_walsh_singleton_smul_eq_rademacherMoment, rademacherMoment_two] at h
  apply rademacherSecondMoment_le_of_sq_le
    (mul_nonneg (Real.sqrt_nonneg _) (rademacherMoment_nonneg _ _))
  simpa only [rademacherSecondMoment_sq, mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] using h

/-- **Sharp low-exponent sign comparison.** For `0 < p ≤ 1` and `p ≤ q ≤ 2`, the `q`-th moment
of a finite Rademacher sum in a real seminormed space is at most `2 ^ (1 / p - 1 / q)` times its
`p`-th moment. Two equal vectors attain the factor. -/
theorem rademacherMoment_le_two_rpow_mul {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hpq : p ≤ q)
    (hq2 : q ≤ 2) (v : ι → E) :
    rademacherMoment q v ≤ (2 : ℝ) ^ (1 / p - 1 / q) * rademacherMoment p v := by
  have h := rademacherMoment_le_rpow_mul_of_rademacherMoment_le_mul hp hp1 one_lt_two hpq hq2
    ((rademacherMoment_two v).trans_le
      (rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment_one v))
  rwa [Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two,
    show 1 / 2 * ((1 / p - 1 / q) / (1 / 1 - 1 / 2)) = 1 / p - 1 / q by ring] at h

/-- For `0 < p ≤ 1` and `p ≤ q ≤ 2`, the least universal multiplier from the `p`-th to the `q`-th
Rademacher moment is `2 ^ (1 / p - 1 / q)`. -/
@[simp] theorem bestSignConstant_eq_two_rpow {p q : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hpq : p ≤ q)
    (hq2 : q ≤ 2) : (bestSignConstant q p : ℝ) = 2 ^ (1 / p - 1 / q) := by
  have hq : 0 < q := hp.trans_le hpq
  refine le_antisymm ?_ (two_rpow_one_div_sub_one_div_le_bestSignConstant hp hq)
  have h : bestSignConstant q p ≤ 2 ^ (1 / p - 1 / q) :=
    (bestSignConstant_le_iff hp hq).2 fun _ _ _ _ _ v ↦ by
      simpa only [NNReal.coe_rpow, NNReal.coe_ofNat] using
        rademacherMoment_le_two_rpow_mul hp hp1 hpq hq2 v
  exact_mod_cast h

end TauCeti
