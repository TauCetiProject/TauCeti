/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Relative.Affine
import TauCeti.AlgebraicGeometry.Modules.Restriction.FinitePresentation
import TauCeti.AlgebraicGeometry.Modules.Restriction.FiniteType
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Basic

/-!
# Quasi-coherence and finiteness of the relative differentials of a morphism

Let `f : X ⟶ S` be a morphism of schemes. The sheaf of relative differentials `Ω_{X/S}` is
quasi-coherent; it is of finite type if `f` is locally of finite type, and of finite presentation
if `f` is locally of finite presentation. The base `S` is any scheme.

For a scheme over the spectrum of a ring this is
`TauCeti.AlgebraicGeometry.isQuasicoherent_relativeDifferentials` and the statements after it. The
general case is reduced to it: over an affine open `V` of `S` the restriction of `Ω_{X/S}` to
`f⁻¹(V)` is the sheaf of differentials of `f⁻¹(V)` over the ring `Γ(S, V)`
(`AlgebraicGeometry.IsAffineOpen.relativeDifferentialsRestrictPreimageIso`), because an open
immersion has no differentials.

## Main statements

* `AlgebraicGeometry.Scheme.Hom.isQuasicoherent_relativeDifferentials`
* `AlgebraicGeometry.Scheme.Hom.isFiniteType_relativeDifferentials`
* `AlgebraicGeometry.Scheme.Hom.isFinitePresentation_relativeDifferentials`

## References

* [The Stacks Project, Tag 01UM](https://stacks.math.columbia.edu/tag/01UM) (the sheaf of
  differentials of a morphism of schemes)
* [The Stacks Project, Tag 08S2](https://stacks.math.columbia.edu/tag/08S2) (the sheaf is the
  conormal sheaf of the diagonal, and therefore quasi-coherent)
* [The Stacks Project, Tag 01UT](https://stacks.math.columbia.edu/tag/01UT) (its sections over
  compatible affine opens)
* [The Stacks Project, Tag 01V2](https://stacks.math.columbia.edu/tag/01V2) (finite type)
* [The Stacks Project, Tag 01V3](https://stacks.math.columbia.edu/tag/01V3) (finite
  presentation)
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- **The sheaf of relative differentials of a morphism of schemes is quasi-coherent.** -/
instance isQuasicoherent_relativeDifferentials : f.relativeDifferentials.IsQuasicoherent := by
  refine (Modules.isQuasicoherent_iff_of_iSup_eq_top _ _
    (f.iSup_preimage_eq_top (iSup_affineOpens_eq_top S))).mpr fun V ↦ ?_
  let := f.preimageOverAffineOpen V.property
  exact (SheafOfModules.isQuasicoherent (f ⁻¹ᵁ V.val).toScheme.ringCatSheaf).prop_of_iso
    (V.property.relativeDifferentialsRestrictPreimageIso f ≪≫
      relativeDifferentialsOverSpecIso _ Γ(S, V.val)).symm
    (TauCeti.AlgebraicGeometry.isQuasicoherent_relativeDifferentials Γ(S, V.val) _)

/-- The sheaf of relative differentials of a morphism locally of finite type is of finite type. -/
instance isFiniteType_relativeDifferentials [LocallyOfFiniteType f] :
    f.relativeDifferentials.IsFiniteType := by
  refine isFiniteType_of_isFiniteType_restrict _ _
    (f.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) fun V ↦ ?_
  let := f.preimageOverAffineOpen V.property
  have : LocallyOfFiniteType ((f ⁻¹ᵁ V.val).toScheme ↘ Spec (.of Γ(S, V.val))) :=
    f.property_preimageOverAffineOpen V.property @LocallyOfFiniteType inferInstance
  have := TauCeti.AlgebraicGeometry.isFiniteType_relativeDifferentials Γ(S, V.val)
    (f ⁻¹ᵁ V.val).toScheme
  exact SheafOfModules.IsFiniteType.of_iso (R := (f ⁻¹ᵁ V.val).toScheme.ringCatSheaf)
    (V.property.relativeDifferentialsRestrictPreimageIso f ≪≫
      relativeDifferentialsOverSpecIso _ Γ(S, V.val)).symm

/-- The sheaf of relative differentials of a morphism locally of finite presentation is of finite
presentation. -/
instance isFinitePresentation_relativeDifferentials [LocallyOfFinitePresentation f] :
    f.relativeDifferentials.IsFinitePresentation := by
  refine Modules.isFinitePresentation_of_isFinitePresentation_restrict _ _
    (f.iSup_preimage_eq_top (iSup_affineOpens_eq_top S)) fun V ↦ ?_
  let := f.preimageOverAffineOpen V.property
  have : LocallyOfFinitePresentation ((f ⁻¹ᵁ V.val).toScheme ↘ Spec (.of Γ(S, V.val))) :=
    f.property_preimageOverAffineOpen V.property @LocallyOfFinitePresentation inferInstance
  exact (SheafOfModules.isFinitePresentation (f ⁻¹ᵁ V.val).toScheme.ringCatSheaf).prop_of_iso
    (V.property.relativeDifferentialsRestrictPreimageIso f ≪≫
      relativeDifferentialsOverSpecIso _ Γ(S, V.val)).symm
    (TauCeti.AlgebraicGeometry.isFinitePresentation_relativeDifferentials Γ(S, V.val) _)

end AlgebraicGeometry.Scheme.Hom
