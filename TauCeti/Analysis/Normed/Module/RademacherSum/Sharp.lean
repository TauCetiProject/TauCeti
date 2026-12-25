/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.BooleanCube.Influence
public import TauCeti.Analysis.Fourier.BooleanCube.Laplacian
public import TauCeti.Analysis.Normed.Module.RademacherSum.Basic

/-!
# The sharp first-to-second Rademacher moment comparison

The quadratic mean of the norm of a finite Rademacher sum is at most square root
two times its arithmetic mean. The estimate holds in every real seminormed space,
including complex spaces with scalars restricted to the reals, and needs no
completeness assumption.

The norm of a degree-one Walsh sum is even. The even-function spectral gap and
the pointwise bound on its directional Laplacian give the squared estimate.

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

private theorem expect_sq_norm_walsh_sum_le (v : ι → E) :
    (𝔼 x : ι → ZMod 2, ‖∑ i, walsh {i} x • v i‖ ^ 2) ≤
      2 * (𝔼 x : ι → ZMod 2, ‖∑ i, walsh {i} x • v i‖) ^ 2 := by
  let h (x : ι → ZMod 2) := ‖∑ i, walsh {i} x • v i‖
  have heven : ∀ x, h (x + 1) = h x := by
    intro x
    have hw (i : ι) : walsh {i} (x + 1) = -walsh {i} x := by
      simp [walsh_add, walsh_singleton, ZMod.val_one_eq_one_mod]
    simp only [h, hw, neg_smul, sum_neg_distrib, norm_neg]
  have hspectral := two_mul_variance_le_totalInfluence_of_add_one_eq heven
  have henergy : totalInfluence h ≤ 𝔼 x, h x ^ 2 := by
    calc
      _ = 𝔼 x, h x * ∑ i, (h x - h (x + Pi.single i 1)) / 2 := by
        simp only [mul_sum, expect_sum_comm, totalInfluence_def,
          expect_mul_sub_add_single_div_two_eq_influence]
      _ ≤ _ := expect_le_expect fun x _ ↦ by
        simpa only [sq] using
          mul_le_mul_of_nonneg_left (laplacian_norm_walsh_sum_le_norm_walsh_sum v x) (norm_nonneg _)
  rw [variance_eq_expect_sq_sub_sq] at hspectral
  linarith

/-- The sharp first-to-second moment inequality for finite Rademacher sums in a
real seminormed space. Two equal vectors with positive seminorm attain the factor `√2`. -/
theorem rademacherSecondMoment_le_sqrt_two_mul_rademacherMoment_one (v : ι → E) :
    rademacherSecondMoment v ≤ Real.sqrt 2 * rademacherMoment 1 v := by
  have h := expect_sq_norm_walsh_sum_le v
  have htransfer (g : E → ℝ) :
      (𝔼 x : ι → ZMod 2, g (∑ i, walsh {i} x • v i)) =
        𝔼 ε : ι → ℤˣ, g (∑ i, ε i • v i) := by
    refine (Fintype.expect_equiv (signCubeEquiv ι) _ _ ?_).symm
    intro ε
    rw [sum_walsh_singleton_signCubeEquiv_smul]
  rw [htransfer (fun z ↦ ‖z‖ ^ 2), htransfer (fun z ↦ ‖z‖)] at h
  apply rademacherSecondMoment_le_of_sq_le
    (mul_nonneg (Real.sqrt_nonneg _) (rademacherMoment_nonneg _ _))
  simpa only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    rademacherMoment_one] using h

end TauCeti
