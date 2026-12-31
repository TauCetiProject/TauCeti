/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# The isometry between the hyperplanes orthogonal to two unit vectors

Two unit vectors `v` and `w` of a real inner product space are exchanged by the reflection in the
hyperplane orthogonal to `v - w`. This reflection restricts to a linear isometry between the
hyperplanes `(ℝ ∙ v)ᗮ` and `(ℝ ∙ w)ᗮ`, in every dimension.

## Main definitions

* `TauCeti.orthogonalUnitIsometry v w`: the isometry `(ℝ ∙ v)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ w)ᗮ`. Its inverse is
  `TauCeti.orthogonalUnitIsometry w v`.
-/

public section

noncomputable section

open Metric Set

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The isometry between the hyperplanes orthogonal to two unit vectors `v` and `w` given by the
reflection exchanging `v` and `w`. -/
def orthogonalUnitIsometry (v w : sphere (0 : E) 1) : (ℝ ∙ (v : E))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ (w : E))ᗮ :=
  ((ℝ ∙ (v - w : E))ᗮ.reflection.submoduleMap (ℝ ∙ (v : E))ᗮ).trans <|
    LinearIsometryEquiv.ofEq _ _ <| by
      have h : (ℝ ∙ (v - w : E))ᗮ.reflection (v : E) = w := Submodule.reflection_sub (by simp)
      refine (Submodule.map_orthogonal_equiv (ℝ ∙ (v : E)) (ℝ ∙ (v - w : E))ᗮ.reflection).trans ?_
      rw [Submodule.map_span, image_singleton]
      exact congrArg (fun z : E ↦ (ℝ ∙ z)ᗮ) h

@[simp]
theorem coe_orthogonalUnitIsometry_apply (v w : sphere (0 : E) 1) (x : (ℝ ∙ (v : E))ᗮ) :
    (orthogonalUnitIsometry v w x : E) = (ℝ ∙ (v - w : E))ᗮ.reflection x :=
  (rfl)

@[simp]
theorem orthogonalUnitIsometry_symm (v w : sphere (0 : E) 1) :
    (orthogonalUnitIsometry v w).symm = orthogonalUnitIsometry w v := by
  refine LinearIsometryEquiv.ext fun x ↦
    (orthogonalUnitIsometry v w).symm_apply_eq.2 (Subtype.ext ?_)
  have h : (ℝ ∙ (w - v : E)) = ℝ ∙ (v - w : E) := by
    rw [← neg_sub, ← neg_singleton, Submodule.span_neg]
  simp only [coe_orthogonalUnitIsometry_apply, h, Submodule.reflection_reflection]

end TauCeti
