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
  let m := g.normalizationMap f s hs
  have : IsDominant (g.toNormalization ≫ m) := by
    have : IsDominant (s ≫ f) := hs.symm ▸ inferInstance
    have : IsDominant s := IsDominant.of_comp_of_isOpenImmersion s f
    rw [g.toNormalization_normalizationMap f s hs]
    infer_instance
  have : IsDominant m := IsDominant.of_comp g.toNormalization m
  have : IsDominant (inv g.fromNormalization ≫ m) := inferInstance
  have : IsReduced f.normalization := by
    have : IsSchemeTheoreticallyDominant f.toNormalization := inferInstance
    have : IsReduced W := isReduced_of_isOpenImmersion f
    exact IsSchemeTheoreticallyDominant.isReduced f.toNormalization
  exact isIso_of_isDominant_of_comp_eq_id (s := inv g.fromNormalization ≫ m)
    (by rw [Category.assoc, g.normalizationMap_fromNormalization, IsIso.inv_hom_id])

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
  have : PreirreducibleSpace V.toScheme := by
    refine ⟨fun u v hu hv ⟨x, _, hxu⟩ ⟨y, _, hyv⟩ ↦ ?_⟩
    obtain ⟨z, _, ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, hz₂eq⟩⟩ :=
      c.property.1.2 (V.ι '' u) (V.ι '' v)
        (V.ι.isOpenEmbedding.isOpenMap _ hu) (V.ι.isOpenEmbedding.isOpenMap _ hv)
        ⟨V.ι x, x.property, x, hxu, rfl⟩ ⟨V.ι y, y.property, y, hyv, rfl⟩
    exact ⟨z₁, trivial, hz₁, (V.ι.isOpenEmbedding.injective hz₂eq) ▸ hz₂⟩
  have : Nonempty V.toScheme := c.property.1.1.to_subtype
  have : IrreducibleSpace V.toScheme := ⟨inferInstance⟩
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
  let m := (U.ι ∣_ V).normalizationMap (pullback.snd U.ι V.ι) e.hom he
  have : IsIso m :=
    ⟨⟨(pullback.snd U.ι V.ι).normalizationMap (U.ι ∣_ V) e.inv
        (by rw [← he, Iso.inv_hom_id_assoc]),
      by simp [m, Hom.normalizationMap_comp, Hom.normalizationMap_id],
      by simp [m, Hom.normalizationMap_comp, Hom.normalizationMap_id]⟩⟩
  have : IsIso (m ≫ (pullback.snd U.ι V.ι).fromNormalization) := by
    dsimp only [m]; rw [Hom.normalizationMap_fromNormalization]; infer_instance
  have hpull : IsIso (pullback.snd U.ι V.ι).fromNormalization :=
    IsIso.of_isIso_comp_left m _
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

private lemma isIso_appLE_of_isIso {A B : Scheme.{u}} (e : A ⟶ B) [IsIso e]
    {U : B.Opens} {V : A.Opens} (heq : V = e ⁻¹ᵁ U) :
    IsIso (e.appLE U V heq.le) := by
  subst heq; rw [← Scheme.Hom.app_eq_appLE]; infer_instance

private lemma comp_app_eq_of_eq_comp {T Y : Scheme.{u}} (f₂ : T ⟶ Y) (U : Y.Opens)
    [IsIso (f₂ ∣_ U)] (V : Y.Opens) :
    let hcomp : U.ι = (inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι) ≫ f₂ := by
      rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
    U.ι.app V = f₂.app V ≫ ((f₂ ⁻¹ᵁ U).ι.app (f₂ ⁻¹ᵁ V) ≫
      (inv (f₂ ∣_ U)).appLE ((f₂ ⁻¹ᵁ U).ι ⁻¹ᵁ f₂ ⁻¹ᵁ V) (U.ι ⁻¹ᵁ V) (by simp [hcomp])) := by
  intro hcomp
  have hmap_eq : (inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι).appLE (f₂ ⁻¹ᵁ V) (U.ι ⁻¹ᵁ V) (by simp [hcomp]) =
      (f₂ ⁻¹ᵁ U).ι.app (f₂ ⁻¹ᵁ V) ≫
        (inv (f₂ ∣_ U)).appLE ((f₂ ⁻¹ᵁ U).ι ⁻¹ᵁ f₂ ⁻¹ᵁ V) (U.ι ⁻¹ᵁ V) (by simp [hcomp]) := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  calc U.ι.app V
      = ((inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι) ≫ f₂).app V ≫
          U.toScheme.presheaf.map (eqToHom (by simp [hcomp])).op :=
        Scheme.Hom.congr_app hcomp V
    _ = (f₂.app V ≫ (inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι).app (f₂ ⁻¹ᵁ V)) ≫
          U.toScheme.presheaf.map (eqToHom (by simp [hcomp])).op := by
        rw [Scheme.Hom.comp_app]; rfl
    _ = f₂.app V ≫ (inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι).appLE (f₂ ⁻¹ᵁ V) (U.ι ⁻¹ᵁ V)
          (by simp [hcomp]) := by
        rw [Category.assoc]; rfl
    _ = f₂.app V ≫ ((f₂ ⁻¹ᵁ U).ι.app (f₂ ⁻¹ᵁ V) ≫
          (inv (f₂ ∣_ U)).appLE ((f₂ ⁻¹ᵁ U).ι ⁻¹ᵁ f₂ ⁻¹ᵁ V) (U.ι ⁻¹ᵁ V) (by simp [hcomp])) := by
        rw [hmap_eq]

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
  rw [U.ι.isIso_normalizationDesc_iff (inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι) f₂ hcomp]
  intro V hV
  have hV' : IsAffineOpen (f₂ ⁻¹ᵁ V) := hV.preimage f₂
  have := Hom.isIso_fromNormalization_of_dense (f₂ ⁻¹ᵁ U) hpre
  have hnorm : IsIso ((f₂ ⁻¹ᵁ U).ι.fromNormalization ∣_ (f₂ ⁻¹ᵁ V)) := inferInstance
  rw [(f₂ ⁻¹ᵁ U).ι.isIso_morphismRestrict_fromNormalization_iff hV'] at hnorm
  have hmap_eq : (inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι).appLE (f₂ ⁻¹ᵁ V) (U.ι ⁻¹ᵁ V) (by simp [hcomp]) =
      (f₂ ⁻¹ᵁ U).ι.app (f₂ ⁻¹ᵁ V) ≫
        (inv (f₂ ∣_ U)).appLE ((f₂ ⁻¹ᵁ U).ι ⁻¹ᵁ f₂ ⁻¹ᵁ V) (U.ι ⁻¹ᵁ V) (by simp [hcomp]) := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_comp_appLE]
  have heq : U.ι ⁻¹ᵁ V = inv (f₂ ∣_ U) ⁻¹ᵁ ((f₂ ⁻¹ᵁ U).ι ⁻¹ᵁ f₂ ⁻¹ᵁ V) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, Category.assoc,
      ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have hinv_iso : IsIso ((inv (f₂ ∣_ U)).appLE ((f₂ ⁻¹ᵁ U).ι ⁻¹ᵁ f₂ ⁻¹ᵁ V) (U.ι ⁻¹ᵁ V)
      (by simp [hcomp])) := isIso_appLE_of_isIso (inv (f₂ ∣_ U)) heq
  let ψ := (inv (f₂ ∣_ U)).appLE ((f₂ ⁻¹ᵁ U).ι ⁻¹ᵁ f₂ ⁻¹ᵁ V) (U.ι ⁻¹ᵁ V) (by simp [hcomp])
  have hbij : Function.Bijective ψ.hom := ConcreteCategory.bijective_of_isIso ψ
  have hf2_eq : U.ι.app V = f₂.app V ≫ ((f₂ ⁻¹ᵁ U).ι.app (f₂ ⁻¹ᵁ V) ≫ ψ) :=
    comp_app_eq_of_eq_comp f₂ U V
  refine ⟨fun a b hab ↦ hnorm.1 (hbij.1 ?_), fun s hs ↦ ?_⟩
  · simpa only [hmap_eq, CommRingCat.hom_comp, RingHom.comp_apply] using hab
  obtain ⟨t, ht⟩ := hbij.surjective s
  have ht_int : ((f₂ ⁻¹ᵁ U).ι.app (f₂ ⁻¹ᵁ V)).hom.IsIntegralElem t := by
    obtain ⟨p, hpM, hpeval⟩ := hs
    refine ⟨p.map (f₂.app V).hom, hpM.map _, hbij.injective ?_⟩
    rw [map_zero, ← hpeval, Polynomial.eval₂_map, Polynomial.hom_eval₂, ht]
    congr 1; ext r
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using
      (congrArg (fun k ↦ k.hom r) hf2_eq).symm
  obtain ⟨u, hu⟩ := hnorm.2 t ht_int
  exact ⟨u, by rw [hmap_eq, CommRingCat.comp_apply, hu, ht]⟩

end AlgebraicGeometry.Scheme
