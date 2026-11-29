/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic

/-!
# Descent of Weierstrass function-field maps

`WeierstrassCurve.exists_functionFieldMap_of_mem_range` descends a map between base-changed
function fields when it preserves ground-field functions. It uses Mathlib's
`AlgEquiv.ofInjectiveField` to identify the ground-field functions with the range.
-/

public section

open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W₁ W₂ : WeierstrassCurve F)

/-- A map between base-changed function fields descends if it sends ground-field functions
to ground-field functions. The resulting map satisfies the base-change square. -/
theorem exists_functionFieldMap_of_mem_range
    (g : (W₂⁄K).toAffine.FunctionField →ₐ[K] (W₁⁄K).toAffine.FunctionField)
    (hg : ∀ z : W₂.toAffine.FunctionField,
      g (Affine.FunctionField.map W₂.toAffine (algebraMap F K) z) ∈
        Set.range (Affine.FunctionField.map W₁.toAffine (algebraMap F K))) :
    ∃ f : W₂.toAffine.FunctionField →ₐ[F] W₁.toAffine.FunctionField,
      ∀ z, Affine.FunctionField.map W₁.toAffine (algebraMap F K) (f z) =
        g (Affine.FunctionField.map W₂.toAffine (algebraMap F K) z) := by
  classical
  -- Restrict to the ground-field image and invert its embedding.
  let b₁ : W₁.toAffine.FunctionField →ₐ[F] (W₁⁄K).toAffine.FunctionField :=
    { toRingHom := Affine.FunctionField.map W₁.toAffine (algebraMap F K)
      commutes' := fun a ↦ (Affine.FunctionField.map_algebraMap ..).trans
        (IsScalarTower.algebraMap_apply F K (W₁⁄K).toAffine.FunctionField a).symm }
  let b₂ : W₂.toAffine.FunctionField →ₐ[F] (W₂⁄K).toAffine.FunctionField :=
    { toRingHom := Affine.FunctionField.map W₂.toAffine (algebraMap F K)
      commutes' := fun a ↦ (Affine.FunctionField.map_algebraMap ..).trans
        (IsScalarTower.algebraMap_apply F K (W₂⁄K).toAffine.FunctionField a).symm }
  let r : W₂.toAffine.FunctionField →ₐ[F] (W₁⁄K).toAffine.FunctionField :=
    (g.restrictScalars F).comp b₂
  have hr (z : W₂.toAffine.FunctionField) : r z ∈ b₁.fieldRange.toSubalgebra := hg z
  -- Mathlib's `AlgEquiv.ofInjectiveField` identifies the ground function field with its image.
  let f : W₂.toAffine.FunctionField →ₐ[F] W₁.toAffine.FunctionField :=
    (AlgEquiv.ofInjectiveField b₁).symm.toAlgHom.comp (r.codRestrict _ hr)
  have hf (z : W₂.toAffine.FunctionField) :
      Affine.FunctionField.map W₁.toAffine (algebraMap F K) (f z) =
        g (Affine.FunctionField.map W₂.toAffine (algebraMap F K) z) := by
    -- Evaluate `f` through its restricted composite, and identify the two base-change maps.
    change b₁ ((AlgEquiv.ofInjectiveField b₁).symm ⟨r z, hr z⟩) = r z
    simpa only [AlgEquiv.ofInjectiveField, AlgEquiv.ofInjective_apply] using
      congrArg Subtype.val ((AlgEquiv.ofInjectiveField b₁).apply_symm_apply ⟨r z, hr z⟩)
  exact ⟨f, hf⟩

end WeierstrassCurve

end
