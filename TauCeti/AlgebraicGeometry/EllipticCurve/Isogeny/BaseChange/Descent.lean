/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.FunctionField.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InfinityPlace.Basic

/-!
# Isogeny descent along a field extension

* `TauCeti.Isogeny.existsUnique_map_eq_of_fieldPullback_mem_range`: descent over any field
  extension if pullback preserves ground-field functions, using
  `WeierstrassCurve.exists_functionFieldMap_of_mem_range`.

Pointedness is preserved and reflected by change of the coefficient field: a coordinate pullback
satisfies `MapsInfinity` exactly when its base change does. Equivalently, the pulled-back target
`x`-coordinate has a pole at the source's point at infinity before base change exactly when it
does afterwards.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], II.2 and III.6.
-/

public section

open WeierstrassCurve WeierstrassCurve.Affine

open scoped WeierstrassCurve

namespace TauCeti.Isogeny

variable {F K : Type*} [Field F] [Field K] [Algebra F K] (W₁ W₂ : WeierstrassCurve F)

/-- An isogeny descends uniquely when its field pullback sends functions defined over the
ground field to functions defined over that field. -/
theorem existsUnique_map_eq_of_fieldPullback_mem_range
    (φ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine)
    (hφ : ∀ z : W₂.toAffine.FunctionField,
      φ.fieldPullback (FunctionField.map W₂.toAffine (algebraMap F K) z) ∈
        Set.range (FunctionField.map W₁.toAffine (algebraMap F K))) :
    ∃! ψ : Isogeny W₁.toAffine W₂.toAffine, ψ.map (algebraMap F K) = φ := by
  obtain ⟨f, hf⟩ := W₁.exists_functionFieldMap_of_mem_range W₂ φ.fieldPullback hφ
  let p : CoordinatePullback W₁.toAffine W₂.toAffine :=
    f.comp (IsScalarTower.toAlgHom F W₂.toAffine.CoordinateRing W₂.toAffine.FunctionField)
  -- Constants and the two coordinates determine a coordinate pullback. The field-map square
  -- therefore identifies the base change of the restriction with the original pullback.
  have hmap : p.map (algebraMap F K) = φ.pullback := by
    apply CoordinateRing.algHom_ext
    · simp only [CoordinatePullback.map_of_X, p, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
        hf, FunctionField.map_algebraMap_coordinateRing, CoordinateRing.map_of_X]
      exact φ.fieldPullback_algebraMap _
    · simp only [CoordinatePullback.map_root, p, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
        hf, FunctionField.map_algebraMap_coordinateRing, CoordinateRing.map_root]
      exact φ.fieldPullback_algebraMap _
  -- Reflection of pointedness is available before packaging the restriction as an isogeny.
  have hp : p.MapsInfinity := (CoordinatePullback.mapsInfinity_map_iff p _).mp
    (hmap.symm ▸ φ.mapsInfinity)
  let ψ : Isogeny W₁.toAffine W₂.toAffine := ⟨p, hp⟩
  have hψ : ψ.map (algebraMap F K) = φ := by
    apply Isogeny.ext
    rw [map_pullback]
    exact hmap
  refine ⟨ψ, hψ, ?_⟩
  -- Field-map uniqueness identifies every other descended pullback with the same restriction.
  intro ψ' hψ'
  have hfield : ψ'.fieldPullback = f := by
    apply AlgHom.ext
    intro z
    apply (FunctionField.map W₁.toAffine (algebraMap F K)).injective
    exact (map_fieldPullback_map ψ' (algebraMap F K) z).symm.trans
      ((congrArg (fun χ : Isogeny (W₁⁄K).toAffine (W₂⁄K).toAffine ↦
        χ.fieldPullback (FunctionField.map W₂.toAffine (algebraMap F K) z)) hψ').trans (hf z).symm)
  apply Isogeny.ext
  apply AlgHom.ext
  intro z
  exact (ψ'.fieldPullback_algebraMap z).symm.trans
    (DFunLike.congr_fun hfield (algebraMap _ _ z))

end TauCeti.Isogeny

end
