/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Map.Basic

/-!
# Descent of Weierstrass function-field maps

`WeierstrassCurve.existsUnique_functionFieldMap_of_mem_range` descends a map between base-changed
function fields uniquely when it preserves ground-field functions. It uses Mathlib's
`AlgEquiv.ofInjective` to identify the ground-field functions with the range.
-/

public section

open scoped WeierstrassCurve

namespace WeierstrassCurve

variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W₁ W₂ : WeierstrassCurve F)

/-- A map between base-changed function fields descends if it sends ground-field functions
to ground-field functions. The resulting map is uniquely determined by the base-change square. -/
theorem existsUnique_functionFieldMap_of_mem_range
    (g : (W₂⁄K).toAffine.FunctionField →ₐ[K] (W₁⁄K).toAffine.FunctionField)
    (hg : ∀ z : W₂.toAffine.FunctionField,
      g (Affine.FunctionField.map W₂.toAffine (algebraMap F K) z) ∈
        Set.range (Affine.FunctionField.map W₁.toAffine (algebraMap F K))) :
    ∃! f : W₂.toAffine.FunctionField →ₐ[F] W₁.toAffine.FunctionField,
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
  have hr (z : W₂.toAffine.FunctionField) : r z ∈ b₁.range := b₁.mem_range.mpr (hg z)
  let e := AlgEquiv.ofInjective b₁ b₁.injective
  let f : W₂.toAffine.FunctionField →ₐ[F] W₁.toAffine.FunctionField :=
    e.symm.toAlgHom.comp (r.codRestrict b₁.range hr)
  have hf (z : W₂.toAffine.FunctionField) :
      Affine.FunctionField.map W₁.toAffine (algebraMap F K) (f z) =
        g (Affine.FunctionField.map W₂.toAffine (algebraMap F K) z) := by
    have h : b₁ (f z) = r z := by
      simpa only [f, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e, AlgEquiv.ofInjective_apply,
        AlgHom.coe_codRestrict] using
        congrArg Subtype.val (e.apply_symm_apply (r.codRestrict b₁.range hr z))
    simp only [r, AlgHom.comp_apply, AlgHom.restrictScalars_apply] at h
    exact h
  refine ⟨f, hf, fun f' hf' ↦ AlgHom.ext fun z ↦ ?_⟩
  exact b₁.injective ((hf' z).trans (hf z).symm)

end WeierstrassCurve

end
