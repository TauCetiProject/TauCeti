/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Inversion.Calculus
public import TauCeti.Analysis.InnerProductSpace.Trace.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Pullback of one-forms, and pullback under inversion

A one-form on a real normed space `E` with values in `V` is a function `a : E → E →L[ℝ] V`, and its
pullback under a map `φ` is `x ↦ (a (φ x)).comp (fderiv ℝ φ x)`. This file computes the derivative
of the pullback, whose antisymmetric part is the pullback of the antisymmetric part of `Da`: the
exterior derivative commutes with pullback.

For the inversion `φ` in the sphere of centre `c` and radius `R` of a Euclidean space, which is
conformal with factor `(R / dist x c) ^ 2`, the divergence of the pullback is `(R / dist x c) ^ 4`
times the divergence of `a` at `φ x`, up to a term of order zero in `a`. On the sphere itself the
derivative of `φ` is the reflection in the tangent space, so there the pullback agrees with every
one-form `a` whose normal component is zero.

## Main statements

* `HasFDerivAt.comp_fderiv`: the derivative of the pullback of a one-form.
* `ContDiffAt.fderiv_comp_fderiv_sub_flip`: its antisymmetric part.
* `EuclideanGeometry.sum_apply_fderiv_inversion`: the trace of a bilinear map in the images of an
  orthonormal basis under the derivative of an inversion.
* `EuclideanGeometry.norm_fderiv_inversion_le`: the operator norm of the derivative of an inversion
  is at most `(R / dist x c) ^ 2`.
* `EuclideanGeometry.comp_fderiv_inversion_eq_self`: on the sphere the pullback under inversion
  fixes the one-forms with zero normal component.
-/

public section

noncomputable section

open EuclideanGeometry

section Pullback

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] {φ : E → F} {a : F → F →L[ℝ] V} {x : E}

/-- **The derivative of the pullback of a one-form.** If `a` has derivative `A` at `φ x`, then the
pullback `y ↦ a (φ y) ∘ Dφ y` has derivative `v ↦ w ↦ A (Dφ v) (Dφ w) + a (φ x) (D²φ v w)`. -/
theorem HasFDerivAt.comp_fderiv {A : F →L[ℝ] F →L[ℝ] V} (ha : HasFDerivAt a A (φ x))
    (hφ : ContDiffAt ℝ 2 φ x) :
    HasFDerivAt (fun y ↦ (a (φ y)).comp (fderiv ℝ φ y))
      (A.bilinearComp (fderiv ℝ φ x) (fderiv ℝ φ x) +
        (ContinuousLinearMap.compL ℝ E F V (a (φ x))).comp (fderiv ℝ (fderiv ℝ φ) x)) x := by
  have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiableAt two_ne_zero).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  refine ((ha.comp x h1).clm_comp h2).congr_fderiv ?_
  ext v w
  simp [add_comm]

/-- **The exterior derivative commutes with pullback.** The antisymmetric part of the derivative of
the pullback `y ↦ a (φ y) ∘ Dφ y` is the pullback of the antisymmetric part of the derivative of
`a`. -/
theorem ContDiffAt.fderiv_comp_fderiv_sub_flip (ha : DifferentiableAt ℝ a (φ x))
    (hφ : ContDiffAt ℝ 2 φ x) :
    fderiv ℝ (fun y ↦ (a (φ y)).comp (fderiv ℝ φ y)) x -
        (fderiv ℝ (fun y ↦ (a (φ y)).comp (fderiv ℝ φ y)) x).flip =
      (fderiv ℝ a (φ x) - (fderiv ℝ a (φ x)).flip).bilinearComp (fderiv ℝ φ x) (fderiv ℝ φ x) := by
  rw [(ha.hasFDerivAt.comp_fderiv hφ).fderiv]
  ext v w
  have h := hφ.isSymmSndFDerivAt (by simp) v w
  simp [h]

end Pullback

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
    have h1 := LinearMap.BilinMap.metricTrace_eq_sum B.toLinearMap₁₂ b
    have h2 := LinearMap.BilinMap.metricTrace_eq_sum B.toLinearMap₁₂
      (b.map (ℝ ∙ (x - c))ᗮ.reflection)
    simpa using h2.symm.trans h1
  rw [← htr, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [fderiv_inversion, smul_smul]
  ring_nf

/-- The derivative of the inversion of centre `c` and radius `R` at `x` has norm at most
`(R / dist x c) ^ 2`. -/
theorem norm_fderiv_inversion_le (c x : E) (R : ℝ) :
    ‖fderiv ℝ (inversion c R) x‖ ≤ (R / dist x c) ^ 2 := by
  rw [fderiv_inversion, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_of_le_one_right (sq_nonneg _) (LinearIsometry.norm_toContinuousLinearMap_le
    (ℝ ∙ (x - c))ᗮ.reflection.toLinearIsometry)

/-- **Inversion pulls back one-forms with zero normal component to themselves on the sphere.** At a
point `x` of the sphere of centre `c` and radius `R ≠ 0`, if the linear map `ℓ` vanishes on the
normal vector `x - c`, then composing it with the derivative of the inversion does not change it. -/
theorem comp_fderiv_inversion_eq_self {c x : E} {R : ℝ} (hR : R ≠ 0) (hx : dist x c = R)
    {ℓ : E →L[ℝ] V} (hℓ : ℓ (x - c) = 0) : ℓ.comp (fderiv ℝ (inversion c R) x) = ℓ := by
  ext v
  rw [fderiv_inversion, hx, div_self hR, one_pow, one_smul]
  simp [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply, hℓ]

end EuclideanGeometry
