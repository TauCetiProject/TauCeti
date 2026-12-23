/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent
public import TauCeti.LinearAlgebra.BilinearForm.Lorentzian.Orthochronous
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Polar.Basic
import TauCeti.LinearAlgebra.QuadraticForm.OrthogonalGroup.Reflection

/-!
# Lorentz transformations and point reflections of the hyperboloid

The orthochronous isometries of the Minkowski form on `ℝ × E`, those which map the future cone to
itself, act on the hyperboloid.

For a point `p` of the hyperboloid, `v ↦ -v - 2 ⟨p, v⟩ p`, with `⟨·, ·⟩` the Lorentz form, is such
an isometry (`TauCeti.Hyperboloid.pointReflection`). It is the negative of the reflection in the
hyperplane orthogonal to `p`. It is an involution, fixes `p`, and is `-1` on the tangent hyperplane
at `p`. So it reflects hyperbolic space in the point `p`.

## Main definitions

* `TauCeti.Hyperboloid.pointReflection`: the reflection of `ℝ × E` in the line through `p`, as an
  isometry of the Minkowski form.

## Main results

* `TauCeti.map_mem_hyperboloid_of_mem_orthochronousSubgroup`: orthochronous isometries of the
  Minkowski form map the hyperboloid to itself.
* `TauCeti.Hyperboloid.pointReflection_mem_orthochronousSubgroup`: point reflections are
  orthochronous.

## References

* J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, third edition, Sections 3.1–3.2
  (the Lorentz form and the hyperboloid model).
-/

public section

noncomputable section

open Function Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An orthochronous isometry of the Minkowski form maps the hyperboloid to itself. -/
theorem map_mem_hyperboloid_of_mem_orthochronousSubgroup {g : (minkowskiForm E).isometryGroup}
    (hg : g ∈ (minkowskiForm E).orthochronousSubgroup ((1 : ℝ), (0 : E))) {v : ℝ × E}
    (hv : v ∈ hyperboloid E) : (g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) v ∈ hyperboloid E := by
  have hcone : (g : (ℝ × E) ≃ₗ[ℝ] ℝ × E) v ∈
      (minkowskiForm E).timeCone ((1 : ℝ), (0 : E)) := by
    rw [← LinearMap.BilinForm.mem_orthochronousSubgroup_iff.mp hg]
    refine mem_image_of_mem _ ?_
    rw [timeCone_minkowskiForm_of_pos one_pos]
    exact mem_futureCone.1 (hyperboloid_subset_futureCone hv)
  rw [timeCone_minkowskiForm_of_pos one_pos] at hcone
  refine mem_hyperboloid.2 ⟨(norm_nonneg _).trans_lt hcone, ?_⟩
  have h := LinearMap.isometryGroup_map_app _ g v v
  rw [minkowskiForm_apply_self, minkowskiForm_apply_self] at h
  have hv1 := (mem_hyperboloid.1 hv).2
  rw [minkowskiNormSq_def] at hv1 ⊢
  linarith

namespace Hyperboloid

variable (p : hyperboloid E)

private theorem minkowskiForm_self_eq_neg_one : minkowskiForm E (p : ℝ × E) p = -1 := by
  rw [← toBilinForm_lorentzForm, ContinuousLinearMap.toBilinForm_apply, lorentzForm_self_eq_neg_one]

private instance invertibleToQuadraticMap :
    Invertible ((minkowskiForm E).toQuadraticMap (p : ℝ × E)) :=
  invertibleOfNonzero (by
    rw [LinearMap.BilinMap.toQuadraticMap_apply, minkowskiForm_self_eq_neg_one]
    exact neg_ne_zero.2 one_ne_zero)

private theorem reflection_mem_isometryGroup :
    QuadraticMap.reflection (minkowskiForm E).toQuadraticMap (p : ℝ × E) ∈
      (minkowskiForm E).isometryGroup := by
  rw [← QuadraticMap.orthogonalGroup_toQuadraticMap_eq_isometryGroup
    ((isUnit_of_invertible (2 : ℝ)).isSMulRegular ℝ) isSymm_minkowskiForm]
  exact QuadraticMap.reflection_mem_orthogonalGroup _ _

/-- **The reflection of `ℝ × E` in the line through a point `p` of the hyperboloid**,
`v ↦ -v - 2 ⟨p, v⟩ p` for the Lorentz form `⟨·, ·⟩`, as an isometry of the Minkowski form. It is the
negative of the reflection in the hyperplane orthogonal to `p`, and it restricts to the point
reflection of hyperbolic space in `p`. -/
def pointReflection : (minkowskiForm E).isometryGroup :=
  ⟨LinearEquiv.neg ℝ, (minkowskiForm E).neg_mem_isometryGroup⟩ *
    ⟨_, reflection_mem_isometryGroup p⟩

private theorem pointReflection_apply_eq_neg_reflection (v : ℝ × E) :
    (pointReflection p : (ℝ × E) ≃ₗ[ℝ] ℝ × E) v =
      -QuadraticMap.reflection (minkowskiForm E).toQuadraticMap (p : ℝ × E) v := by
  simp [pointReflection]

/-- The defining formula of the point reflection. -/
theorem pointReflection_apply (v : ℝ × E) :
    (pointReflection p : (ℝ × E) ≃ₗ[ℝ] ℝ × E) v =
      -v - (2 * lorentzForm (p : ℝ × E) v) • (p : ℝ × E) := by
  have hpolar : QuadraticMap.polar (minkowskiForm E).toQuadraticMap (p : ℝ × E) v =
      2 * lorentzForm (p : ℝ × E) v := by
    rw [LinearMap.BilinMap.polar_toQuadraticMap, ← toBilinForm_lorentzForm,
      ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      lorentzForm_comm v, two_mul]
  rw [pointReflection_apply_eq_neg_reflection, QuadraticMap.reflection_apply, hpolar,
    invOf_eq_inv, LinearMap.BilinMap.toQuadraticMap_apply, minkowskiForm_self_eq_neg_one]
  module

/-- A point reflection is an involution. -/
theorem pointReflection_involutive :
    Involutive (pointReflection p : (ℝ × E) ≃ₗ[ℝ] ℝ × E) := fun v ↦ by
  rw [pointReflection_apply_eq_neg_reflection, pointReflection_apply_eq_neg_reflection, map_neg,
    neg_neg, ← mul_apply_eq_comp, QuadraticMap.reflection_mul_self, one_apply_eq_self]

/-- A point reflection is its own inverse. -/
@[simp]
theorem pointReflection_inv : (pointReflection p)⁻¹ = pointReflection p :=
  inv_eq_of_mul_eq_one_left (Subtype.ext (LinearEquiv.ext (pointReflection_involutive p)))

/-- The point reflection in `p` fixes `p`. -/
@[simp]
theorem pointReflection_self : (pointReflection p : (ℝ × E) ≃ₗ[ℝ] ℝ × E) p = p := by
  rw [pointReflection_apply_eq_neg_reflection, QuadraticMap.reflection_apply_self, neg_neg]

/-- The point reflection in `p` is `-1` on the tangent hyperplane at `p`. -/
theorem pointReflection_apply_of_mem_tangent {v : ℝ × E} (hv : v ∈ tangent p) :
    (pointReflection p : (ℝ × E) ≃ₗ[ℝ] ℝ × E) v = -v := by
  rw [pointReflection_apply, lorentzForm_eq_zero_of_mem_tangent p hv, mul_zero, zero_smul, sub_zero]

/-- **Point reflections are orthochronous**: they preserve the future cone. -/
theorem pointReflection_mem_orthochronousSubgroup [FiniteDimensional ℝ E] :
    pointReflection p ∈ (minkowskiForm E).orthochronousSubgroup ((1 : ℝ), (0 : E)) := by
  have hp : (minkowskiForm E).IsTimelike (p : ℝ × E) := by
    rw [LinearMap.BilinForm.isTimelike_iff, minkowskiForm_self_eq_neg_one]
    exact neg_one_lt_zero
  have h1 : (minkowskiForm E).IsTimelike ((1 : ℝ), (0 : E)) := by
    simp [Prod.isTimelike_minkowskiForm_iff]
  -- the orthochronous subgroup can be tested at `p`, which the reflection fixes
  rw [← isLorentzian_minkowskiForm.orthochronousSubgroup_eq h1.isCausal hp.isCausal,
    isLorentzian_minkowskiForm.mem_orthochronousSubgroup_iff_apply_neg hp, pointReflection_self]
  exact LinearMap.BilinForm.isTimelike_iff.1 hp

end Hyperboloid

end TauCeti
