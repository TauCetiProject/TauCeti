/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianScheme.Basic
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Morphisms.Contraction.Basic
import TauCeti.AlgebraicGeometry.AbelianScheme.SpreadingOut
import TauCeti.AlgebraicGeometry.Cohomology.Proper.StructureSheaf
import TauCeti.AlgebraicGeometry.Limits.Noetherian.Approximation
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Global functions on abelian schemes

The structure morphism `π : A ⟶ S` of an abelian scheme satisfies `𝒪_S ≅ π_*𝒪_A`, over an
arbitrary base `S`. Being proper, `π` is therefore a contraction
(`AbelianScheme.isContraction_toOver_hom`). Since the base change of an abelian scheme is an
abelian scheme, `𝒪_S ≅ π_*𝒪_A` holds universally.

An abelian scheme is proper, flat, geometrically reduced and geometrically connected. Over a
locally Noetherian base the statement is that of
`AlgebraicGeometry.Scheme.Hom.isIso_app_of_flat_of_geometricallyReduced_of_geometricallyConnected`,
which moreover holds after an arbitrary base change. An affine scheme `S` is a cofiltered limit of
affine Noetherian schemes, and an abelian scheme over `S` is the base change of an abelian scheme
over one of them, so the statement holds over every affine base. The general case follows because
being a contraction is local on the base.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianScheme.isContraction_toOver_hom`: the structure morphism of an
  abelian scheme is a contraction.
* `TauCeti.AlgebraicGeometry.AbelianScheme.isIso_app`: the maps `Γ(S, V) ⟶ Γ(A, π⁻¹ V)` are
  isomorphisms.
* `TauCeti.AlgebraicGeometry.AbelianScheme.baseRingToGlobalSections_bijective`: the global
  functions on an abelian scheme over `Spec B` are the elements of `B`.

## References

* [The Stacks Project, Tag 01ZA](https://stacks.math.columbia.edu/tag/01ZA) (absolute Noetherian
  approximation).

## Provenance

In place of the hypothesis `New.HasConstFunctions` of `src/Lib/Shimura/AbelianScheme/Basic.lean`
and its proofs for pull-backs of geometric fibres in
`src/Lib/Shimura/IntegralModel/UniversalFamily.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianScheme

variable {S : Scheme.{u}}

/-- The structure morphism of an abelian scheme over an affine scheme is a contraction. -/
private theorem isContraction_toOver_hom_of_isAffine [IsAffine S] (A : AbelianScheme S) :
    IsContraction A.toOver.hom := by
  -- `S` is a limit of Noetherian schemes, and `A` comes from an abelian scheme `B` over one of them.
  obtain ⟨I, _, _, D, π, ⟨hc⟩, hD, hN⟩ := S.exists_isLimit_noetherian_of_isAffine
  have (i j : I) (f : i ⟶ j) : IsAffineHom (D.map f) := hD f
  have (i : I) : IsNoetherian (D.obj i) := (hN i).2.1
  obtain ⟨i, B, ⟨e⟩⟩ := exists_baseChange_iso_of_isLimit hc A
  -- An isomorphism over `S` is a cartesian square along `𝟙 S`; paste it with that of `B`.
  let φ : A.toOver ⟶ (B.baseChange (π.app i)).toOver := toOverFunctor.map e.inv
  have : IsIso φ := toOverFunctor.map_isIso e.inv
  have : IsIso φ.left := (Over.forget S).map_isIso φ
  have h : IsPullback φ.left A.toOver.hom (pullback.snd B.toOver.hom (π.app i)) (𝟙 S) :=
    .of_horiz_isIso ⟨(Over.w φ).trans (Category.comp_id _).symm⟩
  exact ⟨fun V ↦
    Scheme.Hom.isIso_app_of_isPullback_of_geometricallyReduced_of_geometricallyConnected
      (h.paste_horiz (.of_hasPullback B.toOver.hom (π.app i))) V⟩

/-- **The structure morphism of an abelian scheme is a contraction**: it is proper, and
`𝒪_S ≅ π_*𝒪_A`. There is no condition on the base `S`. -/
instance isContraction_toOver_hom (A : AbelianScheme S) : IsContraction A.toOver.hom :=
  (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsContraction) S.affineCover).mpr fun i ↦
    -- The restriction to a member of the cover is the structure morphism of the base change.
    (A.baseChange (S.affineCover.f i)).isContraction_toOver_hom_of_isAffine

/-- **Regular functions on an abelian scheme come from the base.** The structure morphism `π` of an
abelian scheme over any scheme `S` induces isomorphisms `Γ(S, V) ≅ Γ(A, π⁻¹ V)` for all opens `V` of
`S`, that is, `𝒪_S ≅ π_*𝒪_A`. -/
theorem isIso_app (A : AbelianScheme S) (V : S.Opens) : IsIso (A.toOver.hom.app V) :=
  IsContraction.isIso_app V

/-- **Global functions on an abelian scheme are constant.** The global functions on an abelian
scheme over `Spec B` are the elements of the ring `B`. -/
theorem baseRingToGlobalSections_bijective {B : Type u} [CommRing B]
    (A : AbelianScheme (Spec (.of B))) :
    Function.Bijective (Scheme.Modules.baseRingToGlobalSections B A.toScheme) := by
  -- The structure morphism `A ↘ Spec B` is `A.toOver.hom` by definition.
  have : IsIso (A.toScheme ↘ Spec (.of B)).appTop := A.isIso_app ⊤
  have h := ConcreteCategory.bijective_of_isIso
    ((Scheme.ΓSpecIso (.of B)).inv ≫ (A.toScheme ↘ Spec (.of B)).appTop)
  rwa [← Scheme.Modules.ofHom_baseRingToGlobalSections] at h

end TauCeti.AlgebraicGeometry.AbelianScheme
