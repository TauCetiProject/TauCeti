/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
import TauCeti.Analysis.InnerProductSpace.Trace.Continuous

/-!
# Pullback of one-forms under inversion

A one-form on a Euclidean space `E` with values in `V` is a function `a : E → E →L[ℝ] V`, and its
pullback under a map `φ` is `x ↦ (a (φ x)).comp (fderiv ℝ φ x)`. Its derivative is computed in
`TauCeti.Analysis.Calculus.FDeriv.ExactPullback`.

The inversion `φ` in the sphere of centre `c` and radius `R` is conformal with factor
`(R / dist x c) ^ 2`, so the divergence of the pullback is `(R / dist x c) ^ 4` times the divergence
of `a` at `φ x`, up to a term of order zero in `a`. On the sphere itself the derivative of `φ` is
the reflection in the tangent space, so there the pullback agrees with every one-form `a` whose
normal component is zero.

## Main statements

* `EuclideanGeometry.sum_apply_fderiv_inversion`: the trace of a bilinear map in the images of an
  orthonormal basis under the derivative of an inversion.
* `EuclideanGeometry.comp_fderiv_inversion_eq_self`: on the sphere the pullback under inversion
  fixes the one-forms with zero normal component.
-/

public section

noncomputable section

open EuclideanGeometry

namespace EuclideanGeometry

variable {E V ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

/-- **Inversion is conformal**: the trace of a bilinear map in the images of an orthonormal basis
under the derivative of the inversion of centre `c` and radius `R` is `(R / dist x c) ^ 4` times its
trace in the basis. At the centre both sides are zero. -/
theorem sum_apply_fderiv_inversion [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] V) (c x : E) (R : ℝ) :
    ∑ i, B (fderiv ℝ (inversion c R) x (b i)) (fderiv ℝ (inversion c R) x (b i)) =
      (R / dist x c) ^ 4 • ∑ i, B (b i) (b i) := by
  have := b.toBasis.finiteDimensional_of_finite
  have htr : ∑ i, B ((ℝ ∙ (x - c))ᗮ.reflection (b i)) ((ℝ ∙ (x - c))ᗮ.reflection (b i)) =
      ∑ i, B (b i) (b i) := by
    have h := B.traceL_bilinearComp_linearIsometryEquiv (ℝ ∙ (x - c))ᗮ.reflection
    rw [ContinuousLinearMap.traceL_apply_eq_sum _ b, B.traceL_apply_eq_sum b] at h
    simpa using h
  rw [← htr, Finset.smul_sum]
  have hφ (v : E) : fderiv ℝ (inversion c R) x v =
      (R / dist x c) ^ 2 • (ℝ ∙ (x - c))ᗮ.reflection v := by simp [fderiv_inversion]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [hφ, map_smul, ContinuousLinearMap.smul_apply, smul_smul, ← pow_add]

/-- **Inversion pulls back one-forms with zero normal component to themselves on the sphere.** At a
point `x` of the sphere of centre `c` and radius `R ≠ 0`, if the linear map `ℓ` vanishes on the
normal vector `x - c`, then composing it with the derivative of the inversion does not change it. -/
theorem comp_fderiv_inversion_eq_self {c x : E} {R : ℝ} (hR : R ≠ 0) (hx : dist x c = R)
    {ℓ : E →L[ℝ] V} (hℓ : ℓ (x - c) = 0) : ℓ.comp (fderiv ℝ (inversion c R) x) = ℓ := by
  ext v
  rw [fderiv_inversion, hx, div_self hR, one_pow, one_smul]
  simp [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hℓ]

end EuclideanGeometry
