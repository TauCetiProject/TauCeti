/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Second derivatives of ring inverses along affine families

Let `R` be a normed algebra over `𝕜` in which geometric series of small elements are summable, for
instance a complete one. For an affine family `y ↦ a + Λ y` with `Λ : E →L[𝕜] R`, the ring inverse
`f y = (a + Λ y)⁻¹` has derivative `h ↦ -f y (Λ h) f y` at every point where `a + Λ y` is a unit,
and its second derivative there has norm at most `2 ‖Λ‖² ‖(a + Λ y)⁻¹‖³`, since it is
`(h, k) ↦ f y (Λ h) f y (Λ k) f y + f y (Λ k) f y (Λ h) f y`. Invertibility is needed only at the
evaluation point, because the units of `R` form an open set.

For a Hermitian matrix family `A + Λ y` and a nonreal `z`, the resolvent `(A + Λ y - z)⁻¹` has
norm at most `|Im z|⁻¹`, so the bound is uniform in `y`. Such uniform bounds on second
derivatives are what Gaussian interpolation, as in
`TauCeti.Probability.hasDerivAt_integral_multivariateGaussian_interpolate`, needs to compare the
expected resolvent traces of random matrices with Gaussian entries of different covariances.

## Main results

* `TauCeti.hasFDerivAt_ringInverse_add`: the derivative `h ↦ -f y (Λ h) f y`.
* `TauCeti.norm_iteratedFDeriv_two_ringInverse_add_le`: the second derivative has norm at most
  `2 ‖Λ‖² ‖(a + Λ y)⁻¹‖³`.
-/

public section

open ContinuousLinearMap Filter
open scoped Topology

namespace TauCeti

variable {𝕜 E R : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedRing R] [NormedAlgebra 𝕜 R] [HasSummableGeomSeries R]

/-- The derivative of the ring inverse of an affine family `y ↦ a + Λ y` at a point where the
family takes a unit value is `h ↦ -(a + Λ x)⁻¹ (Λ h) (a + Λ x)⁻¹`. -/
theorem hasFDerivAt_ringInverse_add (a : R) (Λ : E →L[𝕜] R) {x : E} (hx : IsUnit (a + Λ x)) :
    HasFDerivAt (fun y ↦ Ring.inverse (a + Λ y))
      (-(mulLeftRight 𝕜 R (Ring.inverse (a + Λ x)) (Ring.inverse (a + Λ x))).comp Λ) x := by
  obtain ⟨u, hu⟩ := hx
  have hinv : HasFDerivAt Ring.inverse
      (-mulLeftRight 𝕜 R (Ring.inverse (a + Λ x)) (Ring.inverse (a + Λ x))) (a + Λ x) := by
    rw [← hu, Ring.inverse_unit]
    exact hasFDerivAt_ringInverse u
  exact hinv.comp x (Λ.hasFDerivAt.const_add a)

/-- **Second derivative of an inverse along an affine family.** At a point where `a + Λ x` is a
unit, the second derivative of `y ↦ (a + Λ y)⁻¹` has norm at most `2 ‖Λ‖² ‖(a + Λ x)⁻¹‖³`. -/
theorem norm_iteratedFDeriv_two_ringInverse_add_le (a : R) (Λ : E →L[𝕜] R) {x : E}
    (hx : IsUnit (a + Λ x)) :
    ‖iteratedFDeriv 𝕜 2 (fun y ↦ Ring.inverse (a + Λ y)) x‖ ≤
      2 * ‖Λ‖ ^ 2 * ‖Ring.inverse (a + Λ x)‖ ^ 3 := by
  set f : E → R := fun y ↦ Ring.inverse (a + Λ y)
  set M := mulLeftRight 𝕜 R
  -- Near `x` the family takes unit values, so its derivative is given by the same formula.
  have hU : ∀ᶠ y in 𝓝 x, IsUnit (a + Λ y) :=
    (Units.isOpen.preimage (by fun_prop : Continuous fun y ↦ a + Λ y)).mem_nhds hx
  have hdf : fderiv 𝕜 f =ᶠ[𝓝 x] fun y ↦ -(M (f y) (f y)).comp Λ :=
    hU.mono fun y hy ↦ (hasFDerivAt_ringInverse_add a Λ hy).fderiv
  have hfx := hasFDerivAt_ringInverse_add a Λ hx
  have hD := ((M.hasFDerivAt_of_bilinear hfx hfx).clm_comp (hasFDerivAt_const Λ x)).fun_neg
  have hf' : ‖-(M (f x) (f x)).comp Λ‖ ≤ ‖f x‖ ^ 2 * ‖Λ‖ := by
    rw [norm_neg, sq]
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_mulLeftRight_apply_apply_le 𝕜 R _ _) (norm_nonneg _))
  rw [← norm_fderiv_fderiv, hdf.fderiv_eq, hD.fderiv]
  refine opNorm_le_bound _ (by positivity) fun h ↦ ?_
  set g := (-(M (f x) (f x)).comp Λ) h
  have hg : ‖g‖ ≤ ‖f x‖ ^ 2 * ‖Λ‖ * ‖h‖ := (le_opNorm _ h).trans (by gcongr)
  simp only [neg_apply, add_apply, comp_apply, compL_apply, flip_apply, comp_zero,
    zero_add, precompR_apply, precompL_apply, norm_neg]
  calc ‖(M (f x) g + M g (f x)).comp Λ‖
      ≤ (‖f x‖ * ‖g‖ + ‖g‖ * ‖f x‖) * ‖Λ‖ :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
          (add_le_add (opNorm_mulLeftRight_apply_apply_le 𝕜 R _ _)
            (opNorm_mulLeftRight_apply_apply_le 𝕜 R _ _))) (norm_nonneg _))
    _ ≤ (‖f x‖ * (‖f x‖ ^ 2 * ‖Λ‖ * ‖h‖) + ‖f x‖ ^ 2 * ‖Λ‖ * ‖h‖ * ‖f x‖) * ‖Λ‖ := by gcongr
    _ = 2 * ‖Λ‖ ^ 2 * ‖f x‖ ^ 3 * ‖h‖ := by ring

end TauCeti
