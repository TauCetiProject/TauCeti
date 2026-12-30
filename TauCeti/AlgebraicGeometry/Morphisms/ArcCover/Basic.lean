/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.LocalIso
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.RingTheory.RingHom.Arc.Cover

import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Arc-covers of schemes

A morphism of schemes `f : Y ⟶ X` is an *arc-cover* (`TauCeti.AlgebraicGeometry.IsArcCover`) when
every morphism `Spec V ⟶ X` from the spectrum of a valuation domain `V` of rank at most one lifts
along `f` after an injective local homomorphism `V →+* W` to another valuation domain of rank at
most one: there is `Spec W ⟶ Y` making the square commute. This is the arc-cover condition of
Bhatt and Mathew. It differs from the v-cover condition only in testing valuation rings of rank at
most one, and the covers it admits include `Spec (A ⧸ I) ⨿ Spec B ⟶ Spec A` for every Milnor
square, among them the splitting of a valuation domain at a prime, which is not a v-cover when the
prime is neither zero nor maximal.

On affine schemes the predicate is the arc-cover condition `RingHom.IsArcCover` on ring
homomorphisms, read through `Spec`. Arc-covers contain the isomorphisms, compose, are stable under
base change and are local on the target; a morphism through which an arc-cover factors is one. They
are surjective, since a point is the image of the spectrum of its residue field, a valuation domain
of rank zero. Conversely every surjective local isomorphism, such as the map to a scheme from the
disjoint union of an open cover, is an arc-cover: a test map from the spectrum of a local ring
factors through every open subscheme containing the image of its closed point. Consequently the
source of an arc-cover may be refined by an open cover.

## Main definitions

* `TauCeti.AlgebraicGeometry.IsArcCover`: the rank-at-most-one valuative lifting property of a
  morphism of schemes.

## Main results

* `TauCeti.AlgebraicGeometry.IsArcCover.SpecMap_iff`: on spectra, arc-covers are the arc-covers of
  rings.
* `TauCeti.AlgebraicGeometry.IsArcCover.comp`, `TauCeti.AlgebraicGeometry.IsArcCover.of_comp`,
  `TauCeti.AlgebraicGeometry.IsArcCover.isStableUnderBaseChange`: composition, right cancellation
  and base change.
* `TauCeti.AlgebraicGeometry.IsArcCover.isZariskiLocalAtTarget`: being an arc-cover is local on
  the target.
* `TauCeti.AlgebraicGeometry.IsArcCover.surjective`: arc-covers are surjective.
* `TauCeti.AlgebraicGeometry.isArcCover_iff_exists_specializes_of_valuationRing`: over a valuation
  spectrum of rank at most one, lifting the generic-to-closed specialization characterizes
  arc-covers.
* `TauCeti.AlgebraicGeometry.IsArcCover.comp_iff`: precomposing with an arc-cover does not change
  whether a morphism is an arc-cover.
* `TauCeti.AlgebraicGeometry.IsArcCover.of_isLocalIso`: surjective local isomorphisms are
  arc-covers, so by `TauCeti.AlgebraicGeometry.IsArcCover.comp_iff` the source may be refined by
  an open cover.
* `TauCeti.AlgebraicGeometry.isArcCover_coprodDesc_SpecMap_quotientMk`: a Milnor square gives the
  arc-cover `Spec (A ⧸ I) ⨿ Spec B ⟶ Spec A`; the prime-splitting cover
  `Spec (V ⧸ p) ⨿ Spec V_p ⟶ Spec V` of a valuation domain is the case
  `TauCeti.AlgebraicGeometry.isArcCover_coprodDesc_SpecMap_quotientMk_algebraMap`.

## References

* B. Bhatt and A. Mathew, *The arc-topology*, Duke Math. J. 170 (2021), 1899–1988,
  arXiv:1807.04725v4, Definition 1.2, Example 1.3, Lemmas 2.3, 2.4 and 2.7 and Corollary 2.9.
-/

public section

open CategoryTheory Limits MorphismProperty AlgebraicGeometry IsLocalRing

universe u

namespace TauCeti.AlgebraicGeometry

variable {X Y Z : Scheme.{u}}

/-- A morphism of schemes `f : Y ⟶ X` is an *arc-cover* if for every valuation domain `V` of rank
at most one, every morphism `a : Spec V ⟶ X` lifts along `f` after an injective local homomorphism
`e : V →+* W` to a valuation domain `W` of rank at most one: there is `b : Spec W ⟶ Y` with
`b ≫ f = Spec.map e ≫ a`. The test rings live in the universe of `X` and `Y`. -/
@[mk_iff]
class IsArcCover {Y X : Scheme.{u}} (f : Y ⟶ X) : Prop where
  /-- Every test morphism from the spectrum of a valuation domain of rank at most one lifts, after
  an extension of valuation domains of rank at most one. -/
  exists_lift (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
    (a : Spec (.of V) ⟶ X) :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : ValuationRing W)
      (_ : Ring.KrullDimLE 1 W) (e : V →+* W) (b : Spec (.of W) ⟶ Y),
      Function.Injective e ∧ IsLocalHom e ∧ b ≫ f = Spec.map (CommRingCat.ofHom e) ≫ a

namespace IsArcCover

/-- If every test morphism factors through `f` without enlarging the valuation ring, then `f` is
an arc-cover. -/
theorem of_forall_exists_comp_eq {f : Y ⟶ X}
    (h : ∀ (V : Type u) [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
      (a : Spec (.of V) ⟶ X), ∃ b : Spec (.of V) ⟶ Y, b ≫ f = a) :
    IsArcCover f := by
  refine ⟨fun V _ _ _ _ a ↦ ?_⟩
  obtain ⟨b, hb⟩ := h V a
  exact ⟨V, ‹_›, ‹_›, ‹_›, ‹_›, RingHom.id V, b, Function.injective_id, inferInstance,
    by simpa using hb⟩

/-- Isomorphisms are arc-covers. -/
instance (priority := 100) of_isIso (f : Y ⟶ X) [IsIso f] : IsArcCover f :=
  of_forall_exists_comp_eq fun _ _ _ _ _ a ↦ ⟨a ≫ inv f, by simp⟩

/-- Arc-covers compose. -/
instance comp (f : Z ⟶ Y) (g : Y ⟶ X) [IsArcCover f] [IsArcCover g] : IsArcCover (f ≫ g) := by
  refine ⟨fun V _ _ _ _ a ↦ ?_⟩
  obtain ⟨W₁, _, _, _, _, e₁, b₁, he₁, he₁', hb₁⟩ := exists_lift (f := g) V a
  obtain ⟨W₂, _, _, _, _, e₂, b₂, he₂, he₂', hb₂⟩ := exists_lift (f := f) W₁ b₁
  refine ⟨W₂, ‹_›, ‹_›, ‹_›, ‹_›, e₂.comp e₁, b₂, he₂.comp he₁, inferInstance, ?_⟩
  rw [← Category.assoc, hb₂, Category.assoc, hb₁, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc]

/-- Right cancellation: if `f ≫ g` is an arc-cover, then so is `g`. -/
theorem of_comp (f : Z ⟶ Y) (g : Y ⟶ X) [IsArcCover (f ≫ g)] : IsArcCover g := by
  refine ⟨fun V _ _ _ _ a ↦ ?_⟩
  obtain ⟨W, _, _, _, _, e, b, he, he', hb⟩ := exists_lift (f := f ≫ g) V a
  exact ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, e, b ≫ f, he, he', by rw [Category.assoc, hb]⟩

instance : ContainsIdentities @IsArcCover.{u} :=
  ⟨fun X ↦ of_isIso (𝟙 X)⟩

instance : IsStableUnderComposition @IsArcCover.{u} :=
  ⟨fun f g _ _ ↦ comp f g⟩

instance : IsMultiplicative @IsArcCover.{u} where

instance (P : MorphismProperty Scheme.{u}) : HasOfPrecompProperty @IsArcCover.{u} P where
  of_precomp f g _ _ := of_comp f g

instance respectsIso : RespectsIso @IsArcCover.{u} :=
  respectsIso_of_isStableUnderComposition fun _ _ f (_ : IsIso f) ↦ of_isIso f

/-- Arc-covers are stable under base change. -/
instance isStableUnderBaseChange : IsStableUnderBaseChange @IsArcCover.{u} where
  of_isPullback {X Y Y' S f g f' g'} sq hg := by
    refine ⟨fun V _ _ _ _ a ↦ ?_⟩
    obtain ⟨W, _, _, _, _, e, b, he, he', hb⟩ := hg.exists_lift V (a ≫ f)
    have w : b ≫ g = (Spec.map (CommRingCat.ofHom e) ≫ a) ≫ f := by rw [hb, Category.assoc]
    exact ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, e, sq.lift b _ w, he, he', sq.lift_snd _ _ w⟩

/-- The base change of an arc-cover, as a first projection, is an arc-cover. -/
instance pullback_fst (f : X ⟶ Z) (g : Y ⟶ Z) [IsArcCover g] :
    IsArcCover (pullback.fst f g) :=
  isStableUnderBaseChange.of_isPullback (.flip <| .of_hasPullback f g) ‹_›

/-- The base change of an arc-cover, as a second projection, is an arc-cover. -/
instance pullback_snd (f : X ⟶ Z) (g : Y ⟶ Z) [IsArcCover f] :
    IsArcCover (pullback.snd f g) :=
  isStableUnderBaseChange.of_isPullback (.of_hasPullback f g) ‹_›

/-- Being an arc-cover is local on the target. -/
instance isZariskiLocalAtTarget : IsZariskiLocalAtTarget @IsArcCover.{u} := by
  refine .mk' (fun f U hf ↦ of_isPullback (isPullback_morphismRestrict f U).flip hf)
    fun {X Y} f ι U hU H ↦ ⟨fun V _ _ _ _ a ↦ ?_⟩
  -- The closed point of `Spec V` maps into some `U i`, through which `a` then factors.
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp
    (hU.ge (Set.mem_univ (a (closedPoint (CommRingCat.of V)))))
  have ha : Set.range a ⊆ Set.range (U i).ι :=
    Scheme.range_subset_range_of_closedPoint_mem a (U i).ι (by rwa [Scheme.Opens.range_ι])
  obtain ⟨W, _, _, _, _, e, b, he, he', hb⟩ :=
    (H i).exists_lift V (IsOpenImmersion.lift (U i).ι a ha)
  refine ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, e, b ≫ (f ⁻¹ᵁ U i).ι, he, he', ?_⟩
  rw [Category.assoc, ← morphismRestrict_ι, reassoc_of% hb, IsOpenImmersion.lift_fac]

/-- Arc-covers are surjective. -/
instance (priority := 100) surjective (f : Y ⟶ X) [IsArcCover f] : Surjective f := by
  -- A point is the image of the spectrum of its residue field, a valuation domain of rank zero.
  refine ⟨fun (x : X) ↦ ?_⟩
  -- The bundled ring structure of the residue field is passed explicitly: it is the one for which
  -- `Spec (.of _)` is `Spec (X.residueField x)`, and the domain instance is found for it.
  obtain ⟨W, _, _, _, _, e, b, -, -, hb⟩ :=
    @exists_lift _ _ f _ (X.residueField x) (CommRingCat.commRing _) inferInstance inferInstance
      inferInstance (X.fromSpecResidueField x)
  -- Any point of `Spec W` works, since the whole of `Spec (X.residueField x)` lies over `x`.
  obtain ⟨w⟩ : Nonempty (Spec (.of W)) := inferInstance
  refine ⟨b w, ?_⟩
  rw [← Scheme.Hom.comp_apply, hb, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

/-- An arc-cover lifts the images of the two endpoints of every valuation test of rank
at most one to a specialization in the source. -/
theorem exists_specializes (f : Y ⟶ X) [IsArcCover f]
    {V : Type u} [CommRing V] [IsDomain V] [ValuationRing V] [Ring.KrullDimLE 1 V]
    (g : Spec (.of V) ⟶ X) :
    ∃ a b : Y, a ⤳ b ∧ f a = g (⊥ : PrimeSpectrum V) ∧ f b = g (closedPoint V) := by
  obtain ⟨W, _, _, _, _, e, b, he, _, hb⟩ := exists_lift (f := f) V g
  have h₀ : PrimeSpectrum.comap e ⊥ = ⊥ :=
    PrimeSpectrum.ext (Ideal.comap_bot_of_injective e he)
  have hmap (w : Spec (.of W)) : f (b w) = g (PrimeSpectrum.comap e w) := by
    rw [← Scheme.Hom.comp_apply b f, hb, Scheme.Hom.comp_apply, Spec.map_apply,
      CommRingCat.hom_ofHom]
  exact ⟨b (⊥ : PrimeSpectrum W), b (closedPoint W),
    (specializes_closedPoint _).map b.continuous, (hmap _).trans (congrArg g h₀),
    (hmap _).trans (congrArg g (comap_closedPoint e))⟩

/-- Surjective local isomorphisms are arc-covers, and no enlargement of the valuation ring is
needed. In particular the map from the disjoint union of an open cover is an arc-cover. -/
instance (priority := 100) of_isLocalIso (f : Y ⟶ X) [IsLocalIso f] [Surjective f] :
    IsArcCover f := by
  refine of_forall_exists_comp_eq fun V _ _ _ _ a ↦ ?_
  -- Some open `U` around a preimage of the image of the closed point is an open subscheme of `X`.
  obtain ⟨y, hy⟩ := f.surjective (a (closedPoint (CommRingCat.of V)))
  obtain ⟨U, hyU, _⟩ := IsLocalIso.exists_isOpenImmersion (f := f) y
  have ha : Set.range a ⊆ Set.range (U.ι ≫ f) :=
    Scheme.range_subset_range_of_closedPoint_mem a (U.ι ≫ f) ⟨⟨y, hyU⟩, hy⟩
  exact ⟨IsOpenImmersion.lift (U.ι ≫ f) a ha ≫ U.ι, by
    rw [Category.assoc, IsOpenImmersion.lift_fac]⟩

/-- Precomposing with an arc-cover, such as a surjective local isomorphism (for instance the map
from the disjoint union of an open cover), does not change whether a morphism is an arc-cover. -/
theorem comp_iff (g : Z ⟶ Y) [IsArcCover g] (f : Y ⟶ X) :
    IsArcCover (g ≫ f) ↔ IsArcCover f :=
  ⟨fun _ ↦ of_comp g f, fun _ ↦ inferInstance⟩

/-- On spectra, arc-covers are the arc-covers of rings: `Spec S ⟶ Spec R` is an arc-cover if and
only if `R ⟶ S` is. -/
@[simp]
theorem SpecMap_iff {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    IsArcCover (Spec.map φ) ↔ φ.hom.IsArcCover := by
  constructor
  · refine fun h ↦ (RingHom.isArcCover_iff _).mpr fun V _ _ _ _ ψ ↦ ?_
    obtain ⟨W, _, _, _, _, e, b, he, he', hb⟩ := h.exists_lift V (Spec.map (CommRingCat.ofHom ψ))
    obtain ⟨χ, rfl⟩ := Spec.map_surjective b
    refine RingHom.hasArcLift_iff.mpr ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, e, χ.hom, he, he', ?_⟩
    rw [← Spec.map_comp, ← Spec.map_comp] at hb
    simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective hb)
  · refine fun h ↦ ⟨fun V _ _ _ _ a ↦ ?_⟩
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective a
    obtain ⟨W, _, _, _, _, e, χ, he, he', hχ⟩ :=
      RingHom.hasArcLift_iff.mp ((RingHom.isArcCover_iff _).mp h V ψ.hom)
    refine ⟨W, ‹_›, ‹_›, ‹_›, ‹_›, e, Spec.map (CommRingCat.ofHom χ), he, he', ?_⟩
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext x
    exact RingHom.congr_fun hχ x

/-- The two spectra `Spec B ⨿ Spec C` arc-cover `Spec A` along `φ : A →+* B` and `ψ : A →+* C` if
and only if `φ.prod ψ : A →+* B × C` is an arc-cover. -/
theorem coprodDesc_SpecMap_iff {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : A →+* C) :
    IsArcCover (coprod.desc (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom ψ))) ↔
      (φ.prod ψ).IsArcCover := by
  have : coprod.desc (Spec.map (CommRingCat.ofHom φ)) (Spec.map (CommRingCat.ofHom ψ)) =
      coprodSpec B C ≫ Spec.map (CommRingCat.ofHom (φ.prod ψ)) := by
    ext1
    · rw [coprod.inl_desc, coprodSpec_inl_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        RingHom.fst_comp_prod]
    · rw [coprod.inr_desc, coprodSpec_inr_assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
        RingHom.snd_comp_prod]
  rw [this, cancel_left_of_respectsIso (P := @IsArcCover), SpecMap_iff, CommRingCat.hom_ofHom]

end IsArcCover

/-- A morphism to a rank-at-most-one valuation spectrum is an arc-cover exactly when it lifts
the specialization from the generic to the closed point. This includes field spectra. -/
theorem isArcCover_iff_exists_specializes_of_valuationRing {V : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] [Ring.KrullDimLE 1 V] (f : Y ⟶ Spec (.of V)) :
    IsArcCover f ↔ ∃ a b : Y, a ⤳ b ∧ f a = (⊥ : PrimeSpectrum V) ∧ f b = closedPoint V := by
  refine ⟨fun _ ↦ IsArcCover.exists_specializes f (𝟙 _), ?_⟩
  rintro ⟨a, b, hab, ha, hb⟩
  obtain ⟨p, hp⟩ := Scheme.range_fromSpecStalk.superset hab
  suffices IsArcCover (Y.fromSpecStalk b ≫ f) from IsArcCover.of_comp (Y.fromSpecStalk b) f
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (Y.fromSpecStalk b ≫ f)
  rw [← hφ, IsArcCover.SpecMap_iff, RingHom.isArcCover_iff_exists_isPrime_le_of_valuationRing]
  have hmap (w : Spec (Y.presheaf.stalk b)) :
      PrimeSpectrum.comap φ.hom w = f (Y.fromSpecStalk b w) := by
    refine (Spec.map_apply φ w).symm.trans ?_
    rw [hφ, Scheme.Hom.comp_apply]
  refine ⟨p.asIdeal, maximalIdeal _, p.isPrime, inferInstance, le_maximalIdeal p.isPrime.ne_top,
    ?_, ?_⟩
  · have he := (hmap p).trans ((congrArg f hp).trans ha)
    exact (PrimeSpectrum.comap_asIdeal φ.hom p).symm.trans
      ((PrimeSpectrum.ext_iff.mp he).trans PrimeSpectrum.asIdeal_bot)
  · have he := (hmap (closedPoint (Y.presheaf.stalk b))).trans
      ((congrArg f Scheme.fromSpecStalk_closedPoint).trans hb)
    -- The ideal of the closed point is the maximal ideal on both spectra.
    rw [PrimeSpectrum.ext_iff, PrimeSpectrum.comap_asIdeal] at he
    exact he

/-- A Milnor square gives an arc-cover of schemes: if `f : A →+* B` carries the ideal `I`
bijectively onto an ideal of `B`, then `Spec (A ⧸ I) ⨿ Spec B ⟶ Spec A` is an arc-cover. -/
theorem isArcCover_coprodDesc_SpecMap_quotientMk {A B : Type u} [CommRing A] [CommRing B]
    (f : A →+* B) {I : Ideal A} (hinj : Set.InjOn f I) (himage : (I.map f : Set B) ⊆ f '' I) :
    IsArcCover (coprod.desc (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
      (Spec.map (CommRingCat.ofHom f))) :=
  (IsArcCover.coprodDesc_SpecMap_iff _ _).mpr (RingHom.isArcCover_quotientMk_prod f hinj himage)

/-- The prime-splitting arc-cover: for a prime `p` of a valuation domain `V`,
`Spec (V ⧸ p) ⨿ Spec V_p ⟶ Spec V` is an arc-cover. It is not a v-cover when `p` is neither zero
nor maximal, as `TauCeti.ValuationRing.not_isVCover_quotientMk_prod_algebraMap` shows on rings. -/
theorem isArcCover_coprodDesc_SpecMap_quotientMk_algebraMap {V : Type u} [CommRing V] [IsDomain V]
    [ValuationRing V] (p : Ideal V) [p.IsPrime] :
    IsArcCover (coprod.desc (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk p)))
      (Spec.map (CommRingCat.ofHom (algebraMap V (Localization.AtPrime p))))) :=
  (IsArcCover.coprodDesc_SpecMap_iff _ _).mpr
    (TauCeti.ValuationRing.isArcCover_quotientMk_prod_algebraMap p)

end TauCeti.AlgebraicGeometry
