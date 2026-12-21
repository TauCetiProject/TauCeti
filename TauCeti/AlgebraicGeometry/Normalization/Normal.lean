/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Normal
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Basic
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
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
For a normal scheme, normalization in a quasi-compact dense open is likewise trivial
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

private theorem isIso_of_isIso_pullback_stalk {X Y : Scheme.{u}} (p : X ⟶ Y)
    [UniversallyClosed p] [Surjective p]
    (h : ∀ y : Y, IsIso (pullback.snd p (Y.fromSpecStalk y))) : IsIso p := by
  have lift (x : X) (y : Y) (he : p x = y) :
      ∃ z, pullback.fst p (Y.fromSpecStalk y) z = x := by
    rw [← Set.mem_range, Pullback.range_fst]
    exact ⟨_, fromSpecStalk_closedPoint.trans he.symm⟩
  have inj (y : Y) (z : (Limits.pullback p (Y.fromSpecStalk y) : Scheme.{u})) :
      Y.fromSpecStalk y (pullback.snd p (Y.fromSpecStalk y) z) =
        p (pullback.fst p (Y.fromSpecStalk y) z) :=
    by rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
  refine (isIso_iff_isIso_stalkMap p).mpr ⟨(TopCat.isIso_iff_isHomeomorph _).mpr
    (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
      ⟨p.continuous, p.isClosedMap, ?_, p.surjective⟩), fun x ↦ ?_⟩
  · intro x x' he
    obtain ⟨z, hz⟩ := lift x (p x') he
    obtain ⟨w, hw⟩ := lift x' (p x') rfl
    have := h (p x')
    have hzw := (pullback.snd p (Y.fromSpecStalk (p x'))).injective
      ((Y.fromSpecStalk (p x')).injective ((inj _ z).trans (by rw [hz, he, inj, hw])))
    exact hz.symm.trans ((congrArg _ hzw).trans hw)
  · obtain ⟨z, hz⟩ := lift x (p x) rfl
    let a := pullback.fst p (Y.fromSpecStalk (p x))
    let b := pullback.snd p (Y.fromSpecStalk (p x))
    have : IsIso b := h _
    have : IsIso (a.stalkMap z) := (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨(a.faithfullyFlat_stalkMap z (Flat.stalkMap a z)).injective, a.stalkMap_surjective z⟩
    have hc : IsIso ((a ≫ p).stalkMap z) := by
      rw [show a ≫ p = b ≫ Y.fromSpecStalk (p x) from pullback.condition, Hom.stalkMap_comp]
      have hb : IsIso (b.stalkMap z) := (isIso_iff_isIso_stalkMap b).mp inferInstance |>.2 z
      have hg := isIso_stalkMap_fromSpecStalk Y (p x) (b z)
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ hg hb
    rw [Hom.stalkMap_comp] at hc
    have : IsIso (p.stalkMap (a z) ≫ a.stalkMap z) := hc
    have hi := IsIso.of_isIso_comp_right (p.stalkMap (a z)) (a.stalkMap z)
    exact hz ▸ hi

private theorem isIso_pullback_normalization {X Y S : Scheme.{u}}
    [IsReduced X] [IsIntegral S] [IsNormalScheme S]
    (f : X ⟶ Y) [QuasiCompact f] [IsOpenImmersion f] [IsSchemeTheoreticallyDominant f]
    (g : S ⟶ Y) [Flat g] : IsIso (pullback.snd f.fromNormalization g) := by
  let m := (pullback.snd f g).toNormalization ≫ f.normalizationPullback g
  have sq : IsPullback (pullback.fst f g) m f.toNormalization
      (pullback.fst f.fromNormalization g) :=
    IsPullback.of_bot (by
      simp only [m, Category.assoc, Hom.normalizationPullback_snd,
        Hom.toNormalization_fromNormalization]
      exact IsPullback.of_hasPullback f g)
      (by simp [m]) (IsPullback.of_hasPullback f.fromNormalization g)
  have : IsSchemeTheoreticallyDominant m := IsSchemeTheoreticallyDominant.of_isPullback sq
  have : IsReduced (Limits.pullback f g) := isReduced_of_isOpenImmersion (pullback.snd f g)
  have : IsReduced (Limits.pullback f.fromNormalization g) :=
    IsSchemeTheoreticallyDominant.isReduced m
  have : IsDominant (f.normalizationPullback g) :=
    IsDominant.of_comp (pullback.snd f g).toNormalization _
  have hn : Nonempty (Limits.pullback f g : Scheme.{u}) := (pullback.snd f g).denseRange.nonempty
  have := (pullback.snd f g).isIso_fromNormalization_of_nonempty hn
  exact isIso_of_isDominant_of_comp_eq_id
    (s := inv (pullback.snd f g).fromNormalization ≫ f.normalizationPullback g)
    (by rw [Category.assoc, Hom.normalizationPullback_snd, IsIso.inv_hom_id])

/-- A normal scheme agrees with its normalization in a dense quasi-compact open immersion.
After base change to the spectrum of each stalk the base is integral, and schematic
dominance persists by flatness. -/
theorem Opens.isIso_fromNormalization_of_dense {Y : Scheme.{u}} [IsNormalScheme Y] (U : Y.Opens)
    [QuasiCompact U.ι] (hU : Dense (U : Set Y)) : IsIso U.ι.fromNormalization := by
  have : IsDominant U.ι := (isDominant_iff _).mpr (by rwa [DenseRange, U.range_ι])
  have : IsSchemeTheoreticallyDominant U.ι := .of_isDominant _
  have : IsDominant U.ι.fromNormalization := by
    have : IsDominant (U.ι.toNormalization ≫ U.ι.fromNormalization) := by simpa
    exact IsDominant.of_comp U.ι.toNormalization _
  have : Surjective U.ι.fromNormalization :=
    ⟨Set.range_eq_univ.mp <| U.ι.fromNormalization.isClosedMap.isClosed_range.closure_eq.symm.trans
      (dense_iff_closure_eq.mp U.ι.fromNormalization.denseRange)⟩
  apply isIso_of_isIso_pullback_stalk
  intro y
  have := IsNormalScheme.isDomain_stalk y
  have : IsNormalScheme (Spec (Y.presheaf.stalk y)) :=
    (isNormalScheme_Spec_iff _).mpr (IsNormalScheme.isIntegrallyClosed_stalk y)
  exact isIso_pullback_normalization U.ι (Y.fromSpecStalk y)

/-- If `f₂ : T ⟶ Y` is an integral morphism from a normal scheme `T` which is
an isomorphism over an open `U ⊆ Y` with dense preimage `f₂ ⁻¹ᵁ U`, then `T` is the relative
normalization of `Y` in `U`. -/
theorem Hom.isIso_normalizationDesc_of_isIso_morphismRestrict
    {T Y : Scheme.{u}} (f₂ : T ⟶ Y) [IsIntegralHom f₂]
    [IsNormalScheme T] (U : Y.Opens) [QuasiCompact U.ι]
    (hpre : Dense (f₂ ⁻¹ᵁ U : Set T)) [IsIso (f₂ ∣_ U)] :
    IsIso (U.ι.normalizationDesc (inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι) f₂
      (by rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc])) := by
  have hcomp : U.ι = (inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι) ≫ f₂ := by
    rw [Category.assoc, ← morphismRestrict_ι, IsIso.inv_hom_id_assoc]
  have : QuasiCompact (f₂ ⁻¹ᵁ U).ι :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict f₂ U) inferInstance
  let a := inv (f₂ ∣_ U) ≫ (f₂ ⁻¹ᵁ U).ι
  have := (f₂ ⁻¹ᵁ U).isIso_fromNormalization_of_dense hpre
  have : IsIso a.fromNormalization :=
    a.isIso_fromNormalization_of_iso (f := (f₂ ⁻¹ᵁ U).ι) (asIso (f₂ ∣_ U)) (by simp [a])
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
