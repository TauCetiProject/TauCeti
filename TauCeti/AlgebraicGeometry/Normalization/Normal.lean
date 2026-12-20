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

## References

* The Stacks Project, Definition 29.54.3 (035H), relative normalization.
* The Stacks Project, Lemma 10.37.16 (030C), normal rings and total quotient rings.
* The Stacks Project, Lemma 10.157.4 (031S), Serre's criterion for normality.
* `AlgebraicGeometry.Scheme.isIso_fromNormalization_fromSpecStalk_genericPoint` adapts
  `QPainleve/AlgebraicGeometry/Normalization/Lift.lean` of
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0).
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
theorem Hom.isIso_fromNormalization_of_dominant_section {X Y : Scheme.{u}}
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

private lemma isIso_fromNormalization_of_sourceIso {X Y Z : Scheme.{u}}
    (f : X ⟶ Z) (g : Y ⟶ Z) [QuasiCompact f] [QuasiSeparated f]
    [QuasiCompact g] [QuasiSeparated g] (e : X ≅ Y) (he : e.hom ≫ g = f)
    [IsIso f.fromNormalization] : IsIso g.fromNormalization := by
  let m := f.normalizationMap g e.hom he
  have : IsIso m :=
    ⟨⟨g.normalizationMap f e.inv
        (by rw [← he, Iso.inv_hom_id_assoc]),
      by simp [m, Hom.normalizationMap_comp, Hom.normalizationMap_id],
      by simp [m, Hom.normalizationMap_comp, Hom.normalizationMap_id]⟩⟩
  have : IsIso (m ≫ g.fromNormalization) := by
    dsimp only [m]; rw [Hom.normalizationMap_fromNormalization]; infer_instance
  exact IsIso.of_isIso_comp_left m _

private theorem isIso_fromNormalization_of_nonempty {W Z : Scheme.{u}} [IsIntegral Z]
    [IsNormalScheme Z] (f : W ⟶ Z) [IsOpenImmersion f] [QuasiCompact f] [QuasiSeparated f]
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
  exact f.isIso_fromNormalization_of_dominant_section s hs

private lemma isIso_morphismRestrict_fromNormalization_of_irreducibleComponent
    {Y : Scheme.{u}} [IsLocallyNoetherian Y] [IsNormalScheme Y]
    (U : Y.Opens) [QuasiCompact U.ι] [QuasiSeparated U.ι] (hU : Dense (U : Set Y))
    (c : irreducibleComponents (Y : Type u)) :
    IsIso (U.ι.fromNormalization ∣_ (⟨c.val,
      isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk
        (fun _ ↦ inferInstance) c.property⟩ : Y.Opens)) := by
  let V : Y.Opens := ⟨c.val,
    isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk
      (fun _ ↦ inferInstance) c.property⟩
  have : IrreducibleSpace V.toScheme := Subtype.irreducibleSpace c.property.1
  have : IsIntegral V.toScheme := isIntegral_of_irreducibleSpace_of_isReduced _
  have : IsNormalScheme V.toScheme := IsNormalScheme.of_isOpenImmersion V.ι
  have hne : Nonempty (U.ι ⁻¹ᵁ V).toScheme := by
    obtain ⟨z, hzV, hzU⟩ := hU.inter_open_nonempty (V : Set Y) V.isOpen c.property.1.1
    exact ⟨⟨⟨z, hzU⟩, hzV⟩⟩
  have hpb := (isPullback_morphismRestrict U.ι V).flip
  let e := hpb.isoPullback
  have he : e.hom ≫ pullback.snd U.ι V.ι = U.ι ∣_ V := hpb.isoPullback_hom_snd
  have : IsIso (U.ι ∣_ V).fromNormalization :=
    isIso_fromNormalization_of_nonempty (U.ι ∣_ V) hne
  have hpull : IsIso (pullback.snd U.ι V.ι).fromNormalization :=
    isIso_fromNormalization_of_sourceIso (U.ι ∣_ V) _ e he
  have : IsIso (U.ι.normalizationPullback V.ι ≫ pullback.snd _ _) := by
    rw [Scheme.Hom.normalizationPullback_snd]; exact hpull
  have : IsIso (pullback.snd U.ι.fromNormalization V.ι) :=
    IsIso.of_isIso_comp_left (U.ι.normalizationPullback V.ι) _
  have hpb' := (isPullback_morphismRestrict U.ι.fromNormalization V).flip
  rw [← hpb'.isoPullback_hom_snd]; infer_instance

/-- A locally Noetherian normal scheme is its own relative normalization in any dense open
subscheme. -/
theorem Hom.isIso_fromNormalization_of_dense {Y : Scheme.{u}} [IsLocallyNoetherian Y]
    [IsNormalScheme Y] (U : Y.Opens) [QuasiCompact U.ι] [QuasiSeparated U.ι]
    (hU : Dense (U : Set Y)) : IsIso U.ι.fromNormalization := by
  let V (c : irreducibleComponents (Y : Type u)) : Y.Opens :=
    ⟨c.val, isOpen_of_mem_irreducibleComponents_of_unique_minimalPrime_stalk
      (fun _ ↦ inferInstance) c.property⟩
  have hcov : ⨆ c, V c = ⊤ := eq_top_iff.mpr fun y _ ↦ by
    obtain ⟨c, hc, hyc⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {y}
      isIrreducible_singleton
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨c, hc⟩, hyc rfl⟩
  rw [← MorphismProperty.isomorphisms.iff]
  exact (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := .isomorphisms Scheme) _ hcov).mpr
    (isIso_morphismRestrict_fromNormalization_of_irreducibleComponent U hU)

/-- If `f₂ : T ⟶ Y` is an integral morphism from a locally Noetherian normal scheme `T` which is
an isomorphism over a dense open `U ⊆ Y` with dense preimage `f₂ ⁻¹ᵁ U`, then `T` is the relative
normalization of `Y` in `U`. -/
theorem Hom.isIso_normalizationDesc_of_isIso_morphismRestrict
    {T Y : Scheme.{u}} (f₂ : T ⟶ Y) [IsIntegralHom f₂]
    [IsLocallyNoetherian T] [IsNormalScheme T]
    (U : Y.Opens) [QuasiCompact U.ι] [QuasiSeparated U.ι]
    (hpre : Dense (f₂ ⁻¹ᵁ U : Set T)) [IsIso (f₂ ∣_ U)] :
    IsIso (U.ι.normalizationDesc (inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι) f₂
      (by rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc])) := by
  have hcomp : U.ι = (inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι) ≫ f₂ := by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  let a := inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι
  have := Hom.isIso_fromNormalization_of_dense (f₂ ⁻¹ᵁ U) hpre
  have : IsIso a.fromNormalization :=
    isIso_fromNormalization_of_sourceIso (f₂ ⁻¹ᵁ U).ι a (asIso (f₂ ∣_ U)) (by simp [a])
  have aux (b : U.toScheme ⟶ Y) [QuasiCompact b] [QuasiSeparated b] (hb : b = a ≫ f₂) :
      IsIso (b.normalizationDesc a f₂ hb) := by
    subst b
    rw [← Hom.normalizationCompIntegralInv_fromNormalization,
      ← Hom.normalizationCompIntegralIso_inv]
    infer_instance
  exact aux U.ι hcomp

end AlgebraicGeometry.Scheme
