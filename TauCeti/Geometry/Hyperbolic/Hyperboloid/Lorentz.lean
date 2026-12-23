/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Hyperbolic.Hyperboloid.Tangent

/-!
# Lorentz transformations and point reflections of the hyperboloid

A linear automorphism of `ℝ × E` preserving the Minkowski square norm preserves the Lorentz form,
and if it maps the future cone to itself, so does its inverse. Such maps act on the hyperboloid.

For a point `p` of the hyperboloid, `v ↦ -v - 2 ⟨p, v⟩ p`, with `⟨·, ·⟩` the Lorentz form, is such a
map (`TauCeti.Hyperboloid.pointReflection`). It is an involution, fixes `p`, and is `-1` on the
tangent hyperplane at `p`. So it reflects hyperbolic space in the point `p`.

## Main definitions

* `TauCeti.Hyperboloid.pointReflection`: the reflection of `ℝ × E` in the line through `p`.

## Main results

* `TauCeti.lorentzForm_map_map`: linear maps preserving the Minkowski square norm preserve the
  Lorentz form.
* `TauCeti.mapsTo_futureCone_symm`: the inverse of a time-orientation preserving Lorentz
  transformation preserves the time orientation.
* `TauCeti.Hyperboloid.mapsTo_futureCone_pointReflection`: point reflections preserve the future
  cone.

## References

* J. Ratcliffe, *Foundations of Hyperbolic Manifolds*, third edition, Sections 3.1–3.2
  (the Lorentz form and the hyperboloid model).
-/

public section

noncomputable section

open Function Set
open scoped InnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A linear map preserving the Minkowski square norm preserves the Lorentz form. -/
theorem lorentzForm_map_map {L : (ℝ × E) →L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v) (v w : ℝ × E) :
    lorentzForm (L v) (L w) = lorentzForm v w := by
  have h (u : ℝ × E) : lorentzForm (L u) (L u) = lorentzForm u u := by
    rw [lorentzForm_self, lorentzForm_self, hq]
  have hadd := h (v + w)
  simp only [map_add, add_apply, h v, h w, lorentzForm_comm (L w) (L v),
    lorentzForm_comm w v] at hadd
  linarith

/-- The inverse of a linear automorphism preserving the Minkowski square norm and the future cone
preserves the future cone. -/
theorem mapsTo_futureCone_symm {L : (ℝ × E) ≃L[ℝ] ℝ × E}
    (hq : ∀ v, minkowskiNormSq (L v) = minkowskiNormSq v)
    (hL : MapsTo L (futureCone E) (futureCone E)) :
    MapsTo L.symm (futureCone E) (futureCone E) := by
  intro v hv
  have hw := minkowskiNormSq_pos hv
  rw [← L.apply_symm_apply v, hq, minkowskiNormSq_def, sub_pos, sq_lt_sq, abs_norm, lt_abs] at hw
  refine mem_futureCone.2 (hw.resolve_right fun hneg ↦ ?_)
  -- otherwise `-L⁻¹ v` is in the future cone, and so is its image `-v`
  have h : -v ∈ futureCone E := by
    have h' := hL (show -L.symm v ∈ futureCone E by simpa using hneg)
    rwa [map_neg, L.apply_symm_apply] at h'
  have h1 := (norm_nonneg _).trans_lt (mem_futureCone.1 hv)
  have h2 := (norm_nonneg _).trans_lt (mem_futureCone.1 h)
  rw [Prod.fst_neg] at h2
  linarith

namespace Hyperboloid

variable (p : hyperboloid E)

private def pointReflectionAux : (ℝ × E) →L[ℝ] ℝ × E :=
  -ContinuousLinearMap.id ℝ (ℝ × E) - (2 : ℝ) • (lorentzForm (p : ℝ × E)).smulRight (p : ℝ × E)

private theorem pointReflectionAux_comp_self :
    pointReflectionAux p ∘L pointReflectionAux p = ContinuousLinearMap.id ℝ (ℝ × E) := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [pointReflectionAux, ContinuousLinearMap.comp_apply, sub_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, map_sub, map_neg, map_smul,
    lorentzForm_self_eq_neg_one]
  module

/-- **The reflection of `ℝ × E` in the line through a point `p` of the hyperboloid**,
`v ↦ -v - 2 ⟨p, v⟩ p` for the Lorentz form `⟨·, ·⟩`. It restricts to the point reflection of
hyperbolic space in `p`. -/
def pointReflection : (ℝ × E) ≃L[ℝ] ℝ × E :=
  .ofContinuousLinearMap (pointReflectionAux p) (pointReflectionAux p)
    (pointReflectionAux_comp_self p) (pointReflectionAux_comp_self p)

/-- The defining formula of the point reflection. -/
theorem pointReflection_apply (v : ℝ × E) :
    pointReflection p v = -v - (2 * lorentzForm (p : ℝ × E) v) • (p : ℝ × E) := by
  simp [pointReflection, pointReflectionAux, mul_smul]

/-- A point reflection is its own inverse. -/
@[simp]
theorem pointReflection_symm : (pointReflection p).symm = pointReflection p :=
  (rfl)

/-- A point reflection is an involution. -/
theorem involutive_pointReflection : Involutive (pointReflection p) :=
  (pointReflection p).symm_apply_apply

/-- The point reflection in `p` fixes `p`. -/
@[simp]
theorem pointReflection_self : pointReflection p (p : ℝ × E) = p := by
  rw [pointReflection_apply, lorentzForm_self_eq_neg_one]
  module

/-- The point reflection in `p` is `-1` on the tangent hyperplane at `p`. -/
theorem pointReflection_of_mem_tangent {v : ℝ × E} (hv : v ∈ tangent p) :
    pointReflection p v = -v := by
  rw [pointReflection_apply, lorentzForm_eq_zero_of_mem_tangent p hv, mul_zero, zero_smul, sub_zero]

/-- Point reflections preserve the Minkowski square norm. -/
@[simp]
theorem minkowskiNormSq_pointReflection (v : ℝ × E) :
    minkowskiNormSq (pointReflection p v) = minkowskiNormSq v := by
  rw [← neg_inj, ← lorentzForm_self, ← lorentzForm_self, pointReflection_apply]
  simp only [map_sub, map_neg, map_smul, sub_apply, neg_apply, smul_apply,
    lorentzForm_self_eq_neg_one, lorentzForm_comm v (p : ℝ × E), smul_eq_mul]
  ring

/-- **Point reflections preserve the future cone.** -/
theorem mapsTo_futureCone_pointReflection :
    MapsTo (pointReflection p) (futureCone E) (futureCone E) := by
  intro v hv
  -- `v` and `p` are in the future cone, so `⟨p, v⟩ < 0`; and reflecting preserves `⟨p, v⟩`
  have hneg : lorentzForm (p : ℝ × E) (pointReflection p v) < 0 := by
    have h := neg_minkowskiForm_pos_of_mem_futureCone
      (hyperboloid_subset_futureCone p.property) hv
    rw [← toBilinForm_lorentzForm, ContinuousLinearMap.toBilinForm_apply] at h
    rw [pointReflection_apply, map_sub, map_neg, map_smul, lorentzForm_self_eq_neg_one,
      smul_eq_mul]
    linarith
  have hw := minkowskiNormSq_pos hv
  rw [← minkowskiNormSq_pointReflection p, minkowskiNormSq_def, sub_pos, sq_lt_sq, abs_norm,
    lt_abs] at hw
  refine mem_futureCone.2 (hw.resolve_right fun h ↦ hneg.not_ge ?_)
  -- a vector of the past cone pairs nonnegatively with `p`
  have h' := neg_minkowskiForm_pos_of_mem_futureCone
    (hyperboloid_subset_futureCone p.property)
    (show -pointReflection p v ∈ futureCone E by simpa using h)
  rw [← toBilinForm_lorentzForm, ContinuousLinearMap.toBilinForm_apply, map_neg, neg_neg] at h'
  exact h'.le

end Hyperboloid

end TauCeti
