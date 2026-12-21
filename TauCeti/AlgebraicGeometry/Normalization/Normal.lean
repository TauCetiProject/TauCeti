/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Normalization.Integral
import TauCeti.AlgebraicGeometry.Normalization.IsIso
import TauCeti.RingTheory.IntegralClosure.ReducedArtinian
import TauCeti.RingTheory.Localization.Reduced
import TauCeti.RingTheory.SerreCondition.Normal

/-!
# Normality of relative normalization in a normal scheme

For an affine morphism `f : X ⟶ Y` with `X` normal and locally Noetherian, the relative
normalization of `Y` in `X` is normal. Neither finiteness of the normalization nor integrality
of `X` or `Y` is required. In particular the source may be disconnected.

On an affine open of `Y`, write `A → B` for the map on sections. The ring `B` is normal and
Noetherian, so it is integrally closed in its total quotient ring, a reduced Artinian ring.
The integral closure of `A` in `B` is therefore also integrally closed in that reduced Artinian
ring, which makes its localizations at primes integrally closed domains.

This ensures that normalizing a model in its smooth generic fibre produces a normal total
space, as required when iterating normalized blowups.

Conversely, a normal integral scheme is its own normalization in its function field
(`AlgebraicGeometry.Scheme.isIso_fromNormalization_fromSpecStalk_genericPoint`), since the
normalization is an isomorphism over each affine open with integrally closed ring of sections.

A dominant generic section of a morphism with reduced source identifies its normalization
with the normal integral target (`Hom.isIso_fromNormalization_of_isDominant_section`).
For a locally Noetherian normal scheme, normalization in a dense open is likewise trivial
(`Opens.isIso_fromNormalization_of_dense`). An integral morphism from such a scheme realizes the
relative normalization in an open when it is an isomorphism there and the preimage is dense
(`Hom.isIso_normalizationDesc_of_isIso_morphismRestrict`).

## References

* The Stacks Project, Definition 29.54.3 (035H), relative normalization.
* The Stacks Project, Lemma 10.37.16 (030C), normal rings and total quotient rings.
* The Stacks Project, Lemma 10.157.4 (031S), Serre's criterion for normality.
* `AlgebraicGeometry.Scheme.isIso_fromNormalization_fromSpecStalk_genericPoint` adapts
  `QPainleve/AlgebraicGeometry/Normalization/Lift.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
* `AlgebraicGeometry.Scheme.Hom.isIso_fromNormalization_of_isDominant_section` adapts
  `QPainleve/AlgebraicGeometry/Morphisms/Modification/IsoLocus.lean` (Apache-2.0).
-/

public section

open CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

/-- The relative normalization in a locally Noetherian normal scheme along an affine morphism
is normal. No finiteness hypothesis on the normalization or irreducibility hypothesis is needed.
-/
instance isNormalScheme_normalization {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    [IsLocallyNoetherian X] [IsNormalScheme X] : IsNormalScheme f.normalization := by
  refine isNormalScheme_iff_forall_exists_affineOpens.mpr fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f.fromNormalization x))
      isOpen_univ
  refine ⟨⟨_, hU.preimage f.fromNormalization⟩, hxU, ?_⟩
  let := (f.app U).hom.toAlgebra
  let B := Γ(X, f ⁻¹ᵁ U)
  have : IsNoetherianRing B := IsLocallyNoetherian.component_noetherian
    ⟨_, hU.preimage f⟩
  have hB := (isNormalScheme_Spec_iff_forall_localization B).mp
    (isNormalScheme_iff_forall_affineOpens.mp ‹IsNormalScheme X› ⟨_, hU.preimage f⟩)
  obtain ⟨hR, hS⟩ :=
    forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two.mp hB
  have : IsIntegrallyClosed B :=
    isIntegrallyClosed_of_satisfiesSerreR_one_of_satisfiesSerreS_two hR hS
  let E := FractionRing B
  let A := Γ(Y, U)
  let C := integralClosure A B
  have : IsIntegralClosure C A E :=
    IsIntegralClosure.of_isIntegralClosure_of_isIntegrallyClosedIn A C B E
  have : IsIntegrallyClosedIn C E := IsIntegrallyClosedIn.of_isIntegralClosure (R := A)
  have : IsArtinianRing E := IsFractionRing.isArtinianRing_of_isReduced B E
  have : _root_.IsReduced E := IsLocalization.isReduced (nonZeroDivisors B) E
  have hC : IsNormalScheme (Spec (.of C)) :=
    (isNormalScheme_Spec_iff_forall_localization _).mpr fun p _ ↦
      ⟨IsIntegrallyClosedIn.isDomain_localization_atPrime E p,
        IsIntegrallyClosedIn.isIntegrallyClosed_localization_atPrime E p⟩
  exact IsNormalScheme.of_isOpenImmersion
    (Spec.map (f.normalizationObjIso hU).inv)


end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.Scheme

universe u

/-- **A normal integral scheme is its own normalization** in its function field: the
normalization of `Y` along `Spec k(Y) ⟶ Y` is an isomorphism. -/
instance isIso_fromNormalization_fromSpecStalk_genericPoint
    (Y : Scheme.{u}) [IsIntegral Y] [IsNormalScheme Y] :
    IsIso (Y.fromSpecStalk (genericPoint Y)).fromNormalization := by
  let f := Y.fromSpecStalk (genericPoint Y)
  -- The normalization and its map depend on the quasi-compact and quasi-separated morphism.
  have iso (g : Spec Y.functionField ⟶ Y) [QuasiCompact g] [QuasiSeparated g]
      (hg : g = f ≫ 𝟙 Y) : IsIso g.fromNormalization := by
    subst g
    rw [← (f ≫ 𝟙 Y).normalizationDesc_comp f (𝟙 Y) rfl, isIso_comp_right_iff]
    exact isIso_normalizationDesc_fromSpecStalk_genericPoint
      IsNormalScheme.isIntegrallyClosed_stalk (𝟙 Y)
  exact iso f (Category.comp_id f).symm

/-- A dominant generic section over a normal integral scheme identifies the relative
normalization with the target when the source is reduced. -/
theorem Hom.isIso_fromNormalization_of_isDominant_section {X Y : Scheme.{u}}
    [IsReduced X] [IsIntegral Y] [IsNormalScheme Y] (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] (s : Spec Y.functionField ⟶ X)
    (hs : s ≫ f = Y.fromSpecStalk (genericPoint Y)) [IsDominant s] :
    IsIso f.fromNormalization := by
  let g := Y.fromSpecStalk (genericPoint Y)
  -- The generic section `s` induces `m` from the normalization of `Y` in its function field,
  -- which is `Y` itself, to the normalization of `Y` in `X`; it is a section with dense range.
  let m := g.normalizationMap f s hs
  have : IsDominant (g.toNormalization ≫ m) :=
    (g.toNormalization_normalizationMap f s hs).symm ▸
      inferInstanceAs (IsDominant (s ≫ f.toNormalization))
  have : IsDominant m := IsDominant.of_comp g.toNormalization m
  have : IsDominant (inv g.fromNormalization ≫ m) := inferInstance
  exact isIso_of_isDominant_of_comp_eq_id (s := inv g.fromNormalization ≫ m)
    (by rw [Category.assoc, g.normalizationMap_fromNormalization, IsIso.inv_hom_id])

/-- A nonempty quasi-compact open immersion into a normal integral scheme has trivial
relative normalization. -/
theorem Hom.isIso_fromNormalization_of_nonempty {W Z : Scheme.{u}} [IsIntegral Z]
    [IsNormalScheme Z] (f : W ⟶ Z) [IsOpenImmersion f] [QuasiCompact f]
    (hW : Nonempty W) : IsIso f.fromNormalization := by
  obtain ⟨z⟩ := hW
  have hη : genericPoint Z ∈ f.opensRange :=
    (genericPoint_specializes (f z)).mem_open f.opensRange.isOpen ⟨z, rfl⟩
  let g := Z.fromSpecStalk (genericPoint Z)
  let s := f.opensRange.fromSpecStalkOfMem (genericPoint Z) hη ≫ f.isoOpensRange.inv
  have hs : s ≫ f = g := by
    simp only [s, Category.assoc, Scheme.Hom.isoOpensRange_inv_comp,
      Scheme.Opens.fromSpecStalkOfMem_ι, g]
  have : IsDominant (s ≫ f) := hs.symm ▸ inferInstance
  have : IsDominant s := IsDominant.of_comp_of_isOpenImmersion s f
  have : IsReduced W := isReduced_of_isOpenImmersion f
  exact f.isIso_fromNormalization_of_isDominant_section s hs

private def componentOpen {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (c : irreducibleComponents (Y : Type u)) : Y.Opens :=
  ⟨c.val, isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk
    (fun _ ↦ inferInstance) c.property⟩

private lemma isIso_morphismRestrict_fromNormalization_of_irreducibleComponent
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (U : Y.Opens) (hU : Dense (U : Set Y))
    (c : irreducibleComponents (Y : Type u)) :
    IsIso (U.ι.fromNormalization ∣_ componentOpen c) := by
  let V := componentOpen c
  have : IrreducibleSpace V.toScheme := Subtype.irreducibleSpace c.property.1
  have : IsIntegral V.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsNormalScheme V.toScheme := IsNormalScheme.of_isOpenImmersion V.ι
  have hne : Nonempty (U.ι ⁻¹ᵁ V).toScheme := by
    obtain ⟨z, hzV, hzU⟩ := hU.inter_open_nonempty (V : Set Y) V.isOpen c.property.1.1
    exact ⟨⟨⟨z, hzU⟩, hzV⟩⟩
  have hpull : IsIso (pullback.snd U.ι V.ι).fromNormalization :=
    (pullback.snd U.ι V.ι).isIso_fromNormalization_of_nonempty
      (Nonempty.map (pullbackRestrictIsoRestrict U.ι V).inv hne)
  have : IsIso (U.ι.normalizationPullback V.ι ≫ pullback.snd _ _) := by
    rw [Scheme.Hom.normalizationPullback_snd]; exact hpull
  have : IsIso (pullback.snd U.ι.fromNormalization V.ι) :=
    IsIso.of_isIso_comp_left (U.ι.normalizationPullback V.ι) _
  have h := pullbackRestrictIsoRestrict_hom_morphismRestrict U.ι.fromNormalization V
  have : IsIso ((pullbackRestrictIsoRestrict U.ι.fromNormalization V).hom ≫
      U.ι.fromNormalization ∣_ V) := h.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_left (pullbackRestrictIsoRestrict U.ι.fromNormalization V).hom _

/-- A locally Noetherian normal scheme is its own relative normalization in any dense open
subscheme. -/
theorem Opens.isIso_fromNormalization_of_dense {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormalScheme Y] (U : Y.Opens)
    (hU : Dense (U : Set Y)) : IsIso U.ι.fromNormalization := by
  have hcov : ⨆ c, componentOpen (Y := Y) c = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨c, hc, hyc⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {y}
      isIrreducible_singleton
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨c, hc⟩, hyc rfl⟩
  rw [← MorphismProperty.isomorphisms.iff]
  exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms Scheme) _ hcov).mpr
    (isIso_morphismRestrict_fromNormalization_of_irreducibleComponent U hU)

/-- If `f₂ : T ⟶ Y` is an integral morphism from a locally Noetherian normal scheme `T` which is
an isomorphism over an open `U ⊆ Y` with dense preimage `f₂ ⁻¹ᵁ U`, then `T` is the relative
normalization of `Y` in `U`. -/
theorem Hom.isIso_normalizationDesc_of_isIso_morphismRestrict
    {T Y : Scheme.{u}} (f₂ : T ⟶ Y) [IsIntegralHom f₂]
    [IsLocallyNoetherian T] [IsNormalScheme T]
    (U : Y.Opens) [QuasiCompact U.ι]
    (hpre : Dense (f₂ ⁻¹ᵁ U : Set T)) [IsIso (f₂ ∣_ U)] :
    IsIso (U.ι.normalizationDesc (inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι) f₂
      (by rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc])) := by
  have hcomp : U.ι = (inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι) ≫ f₂ := by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let a := inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι
  have := (f₂ ⁻¹ᵁ U).isIso_fromNormalization_of_dense hpre
  have : IsIso a.fromNormalization :=
    Hom.isIso_fromNormalization_of_sourceIso (f₂ ⁻¹ᵁ U).ι a (asIso (f₂ ∣_ U)) (by simp [a])
  -- The integral-composition comparison applies when the base map is literally `a ≫ f₂`.
  -- A variable for the base map lets substitution put the normalization in that form.
  have aux (b : U.toScheme ⟶ Y) [QuasiCompact b] [QuasiSeparated b] (hb : b = a ≫ f₂) :
      IsIso (b.normalizationDesc a f₂ hb) := by
    subst b
    rw [← Hom.normalizationCompIntegralInv_fromNormalization,
      ← Hom.normalizationCompIntegralIso_inv]
    infer_instance
  exact aux U.ι hcomp

end AlgebraicGeometry.Scheme
