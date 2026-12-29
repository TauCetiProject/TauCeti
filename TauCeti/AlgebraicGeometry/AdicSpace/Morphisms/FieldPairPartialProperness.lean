/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.AlgebraicGeometry.AdicSpace.NormedField
public import TauCeti.Data.Set.Prod
import Mathlib.RingTheory.Valuation.LocalSubring
import TauCeti.AlgebraicGeometry.AdicSpace.Cont.NormedField

/-!
# Field-pair partial properness

For a complete nontrivially normed ultrametric field `K`, `fieldPairRestriction` is the
map from `Spa(K, K°)` to `Spa(K, K⁺)` induced by the identity of `K`.
For an adic space `X`, write `X(K, K⁺)` for the maps from `Spa(K, K⁺)` to `X`.
A map `f : X ⟶ Y` is field-pair partially proper if for every such field and every open
bounded valuation subring `K⁺` the comparison
`X(K, K⁺) → X(K, K°) ×_{Y(K, K°)} Y(K, K⁺)` is bijective. It sends `a` to
`(fieldPairRestriction S ≫ a, a ≫ f)`, where `S` is the pair `(K, K⁺)`.
This test imposes no finite-type hypothesis. Huber's `TauCeti.AdicSpace.IsPartiallyProper`
also requires local +weak finite type. We prove no comparison between the two properties.

* `isFieldPairPartiallyProper_def` exposes the bijectivity criterion.
* `isFieldPairPartiallyProper_iff` expresses the test as unique lifting.
* `IsFieldPairPartiallyProper.isMultiplicative` gives identities and composition.
* `IsFieldPairPartiallyProper.hasOfPostcompProperty` gives cancellation of a postcomposition.
* `IsFieldPairPartiallyProper.isStableUnderBaseChange` gives stability for any pullback square.

* `isFieldPairPartiallyProper_comapOfPair_of_le_plusClosure` gives the affinoid criterion
  for containment of the target plus ring in the plus closure of the image of the source plus ring.
* `isFieldPairPartiallyProper_comapOfPair_of_mem_closure_isIntegral` gives the test for maps of
  complete Hausdorff sheafy pairs when the target plus ring lies in the closure of the
  elements integral over the image of the source plus ring.
* `isFieldPairPartiallyProper_comapOfPair_iff` characterizes the test by containment of the
  target plus ring in the plus closure of the image of the source plus ring
  for maps from the spectrum of a pair on a complete nontrivially normed ultrametric field
  to a complete Hausdorff sheafy affinoid.
* `not_isFieldPairPartiallyProper_fieldPairRestriction` rules out restriction to a strictly
  smaller plus ring.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary
  Shimura varieties*, §4.2, Remark 4.2.20, p. 712, for the criterion defining
  `IsFieldPairPartiallyProper`.
-/

public section

open CategoryTheory

namespace TauCeti.AdicSpace

open Huber

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

variable {X Y : AdicSpace.{u}}

/-- A map `f : X ⟶ Y` is field-pair partially proper if for every complete nontrivially
normed ultrametric field `T` and Huber pair `S = (T, T⁺)` with valuation subring `T⁺`,
the comparison `X(T, T⁺) → X(T, T°) ×_{Y(T, T°)} Y(T, T⁺)` is bijective.
It sends `a` to `(fieldPairRestriction S ≫ a, a ≫ f)`. -/
def IsFieldPairPartiallyProper : MorphismProperty AdicSpace.{u} := fun _ _ f ↦
  ∀ (T : Type u) [NontriviallyNormedField T] [IsUltrametricDist T] [CompleteSpace T]
    (S : Pair T), (∀ x, x ∈ S.plus ∨ x⁻¹ ∈ S.plus) →
    Function.Bijective (fun (a : ofPair S (isSheafyForEveryPresentation_of_isStronglyNoetherian
      S.isRingOfIntegralElements) ⟶ _) ↦
      (⟨(fieldPairRestriction S ≫ a, a ≫ f), Category.assoc _ _ _⟩ :
        Function.Pullback (· ≫ f) (fieldPairRestriction S ≫ ·)))

/-- `f` is field-pair partially proper iff the comparison
`a ↦ (fieldPairRestriction S ≫ a, a ≫ f)` is bijective for every test pair `S`. -/
theorem isFieldPairPartiallyProper_def (f : X ⟶ Y) :
    IsFieldPairPartiallyProper f ↔
      ∀ (T : Type u) [NontriviallyNormedField T] [IsUltrametricDist T] [CompleteSpace T]
        (S : Pair T), (∀ x, x ∈ S.plus ∨ x⁻¹ ∈ S.plus) →
        Function.Bijective (fun (a : ofPair S (isSheafyForEveryPresentation_of_isStronglyNoetherian
          S.isRingOfIntegralElements) ⟶ X) ↦
          (⟨(fieldPairRestriction S ≫ a, a ≫ f), Category.assoc _ _ _⟩ :
            Function.Pullback (· ≫ f) (fieldPairRestriction S ≫ ·))) :=
  Iff.rfl

/-- `f` is field-pair partially proper iff every compatible pair of points has a unique
lift along `a ↦ (fieldPairRestriction S ≫ a, a ≫ f)` for each test pair `S`. -/
theorem isFieldPairPartiallyProper_iff (f : X ⟶ Y) :
    IsFieldPairPartiallyProper f ↔
      ∀ (T : Type u) [NontriviallyNormedField T] [IsUltrametricDist T] [CompleteSpace T]
        (S : Pair T), (∀ x, x ∈ S.plus ∨ x⁻¹ ∈ S.plus) →
        ∀ (a : _ ⟶ X) (b : _ ⟶ Y), a ≫ f = fieldPairRestriction S ≫ b →
          ∃! c, fieldPairRestriction S ≫ c = a ∧ c ≫ f = b := by
  rw [isFieldPairPartiallyProper_def]
  constructor
  · intro h T _ _ _ S hS a b hab
    obtain ⟨c, hc, hu⟩ := (Function.bijective_iff_existsUnique _).mp (h T S hS) ⟨(a, b), hab⟩
    refine ⟨c, Prod.mk.inj (congrArg Subtype.val hc), fun d hd ↦ hu d ?_⟩
    apply Function.Pullback.ext (f := fun a : ofNormedField T ⟶ X ↦ a ≫ f)
      (g := fun b : _ ⟶ Y ↦ fieldPairRestriction S ≫ b)
    · exact hd.1
    · exact hd.2
  · intro h T _ _ _ S hS
    refine (Function.bijective_iff_existsUnique _).mpr fun p ↦ ?_
    obtain ⟨c, hc, hu⟩ := h T S hS p.val.1 p.val.2 p.property
    refine ⟨c, ?_, fun d hd ↦ hu d (Prod.ext_iff.mp (congrArg Subtype.val hd))⟩
    apply Function.Pullback.ext (f := fun a : ofNormedField T ⟶ X ↦ a ≫ f)
      (g := fun b : _ ⟶ Y ↦ fieldPairRestriction S ≫ b)
    · exact hc.1
    · exact hc.2

/-- For complete Hausdorff sheafy Huber pairs, the map of affinoids induced by
`φ : Pair.Hom S T` is field-pair partially proper if `T.plus` is contained in the
smallest ring of integral elements containing the image of `S.plus`. -/
theorem isFieldPairPartiallyProper_comapOfPair_of_le_plusClosure
    {A B : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]
    {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T)
    (hint : T.plus ≤ plusClosure (φ.toRingHom '' (S.plus : Set A))) :
    IsFieldPairPartiallyProper (comapOfPair hS hT φ) := by
  refine (isFieldPairPartiallyProper_iff _).mpr ?_
  intro L _ _ _ R _ a b hab
  let hR := isSheafyForEveryPresentation_of_isStronglyNoetherian R.isRingOfIntegralElements
  let hL := isSheafyForEveryPresentation_of_isStronglyNoetherian
    (Pair.powerBounded L).isRingOfIntegralElements
  let α := ofPairHomEquiv hT hL a
  let β := ofPairHomEquiv hS hR b
  have h : α.toRingHom.comp φ.toRingHom = β.toRingHom := by
    simpa only [ofPairHomEquiv_comp, ofPairHomEquiv_comapOfPair, Pair.Hom.toRingHom_comp,
      ofPairHomEquiv_fieldPairRestriction, RingHom.id_comp] using
      congrArg (fun f ↦ (ofPairHomEquiv hS hL f).toRingHom) hab
  have := R.isRingOfIntegralElements.isIntegrallyClosedIn
  have hmap : T.plus ≤ R.plus.comap α.toRingHom := by
    refine hint.trans (Subring.map_le_iff_le_comap.mp
      ((map_plusClosure_le α.continuous_toRingHom _).trans ?_))
    apply plusClosure_le R.isRingOfIntegralElements.isOpen
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [← RingHom.comp_apply, h]
    exact β.map_mem_plus x hx
  let ψ : Pair.Hom T R :=
    { toRingHom := α.toRingHom
      continuous_toRingHom := α.continuous_toRingHom
      map_mem_plus := fun _ hx ↦ hmap hx }
  have inj := (ofPairHomEquiv hR hL (fieldPairRestriction R)).toRingHom.injective
  have ha : fieldPairRestriction R ≫ comapOfPair hT hR ψ = a := by
    apply (ofPairHomEquiv hT hL).injective
    apply Pair.Hom.ext
    rw [ofPairHomEquiv_comp, ofPairHomEquiv_comapOfPair, Pair.Hom.toRingHom_comp,
      ofPairHomEquiv_fieldPairRestriction, RingHom.id_comp]
  refine ⟨comapOfPair hT hR ψ, ⟨ha, ?_⟩, fun c hc ↦ ?_⟩
  · apply (ofPair_comp_right_inj _ inj).mp
    rw [← Category.assoc, ha, hab]
  · exact (ofPair_comp_right_inj _ inj).mp (hc.1.trans ha.symm)

/-- For complete Hausdorff sheafy Huber pairs, the map of affinoids satisfies the field-pair
test if the target plus ring lies in the closure of the elements integral over the image
of the source plus ring. This includes integral extensions by `subset_closure`. -/
theorem isFieldPairPartiallyProper_comapOfPair_of_mem_closure_isIntegral
    {A B : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]
    {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T)
    (hint : ∀ x ∈ T.plus, x ∈ closure {y : B | IsIntegral (S.plus.map φ.toRingHom) y}) :
    IsFieldPairPartiallyProper (comapOfPair hS hT φ) := by
  apply isFieldPairPartiallyProper_comapOfPair_of_le_plusClosure
  let U := plusClosure (φ.toRingHom '' (S.plus : Set A))
  have hU : IsRingOfIntegralElements U :=
    isRingOfIntegralElements_plusClosure
      ((Set.image_subset_iff.mpr φ.map_mem_plus).trans
        T.isRingOfIntegralElements.le_powerBoundedSubring)
  let ψ : Pair.Hom S ⟨U, hU⟩ :=
    ⟨φ.toRingHom, φ.continuous_toRingHom, fun a ha ↦ subset_plusClosure _ ⟨a, ha, rfl⟩⟩
  exact fun x hx ↦ closure_minimal (fun _ hy ↦ ψ.mem_plus_of_isIntegral hy)
    (U.toAddSubgroup.isClosed_of_isOpen hU.isOpen) (hint x hx)

/-- For a map from the spectrum of a complete nontrivially normed ultrametric field
pair to a complete Hausdorff sheafy affinoid, the field-pair test is equivalent to
containment of the field pair's plus ring in the plus closure of the image of the
other plus ring. -/
theorem isFieldPairPartiallyProper_comapOfPair_iff
    {A : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]
    {S : Pair A} {T : Pair K}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) :
    IsFieldPairPartiallyProper (comapOfPair hS hT φ) ↔
      T.plus ≤ plusClosure (φ.toRingHom '' (S.plus : Set A)) := by
  refine ⟨fun h ↦ ?_, isFieldPairPartiallyProper_comapOfPair_of_le_plusClosure hS hT φ⟩
  let U := plusClosure (φ.toRingHom '' (S.plus : Set A))
  have hU : IsRingOfIntegralElements U :=
    isRingOfIntegralElements_plusClosure
      ((Set.image_subset_iff.mpr φ.map_mem_plus).trans
        T.isRingOfIntegralElements.le_powerBoundedSubring)
  -- The separating valuation supplies a single test square for each excluded element.
  by_contra hnot
  obtain ⟨x, hx, hxU⟩ := Set.not_subset.mp hnot
  have := hU.isIntegrallyClosedIn
  obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxU
  have htop : V ≠ ⊤ := by
    rintro rfl
    exact hxV (by simp)
  have hb : V.toSubring ≤ powerBoundedSubring K := by
    have hspa := (ValuationSpectrum.ofValuation_valuation_mem_spa_iff
      hU V).mpr ⟨hV, htop⟩
    have hc := ValuationSpectrum.isContinuous_iff_valuationSubring_le.mp
      ((ValuationSpectrum.mem_spa_iff _ _).mp hspa).1
    rw [ValuationSubring.valuationSubring_valuation_ofValuation] at hc
    rw [powerBoundedSubring_eq_integer]
    exact hc
  have hI : IsIntegrallyClosedIn V.toSubring K := inferInstanceAs (IsIntegrallyClosedIn V K)
  let R : Pair K := ⟨V.toSubring,
    ⟨AddSubgroup.isOpen_mono (H₁ := U.toAddSubgroup) (H₂ := V.toSubring.toAddSubgroup)
      hV hU.isOpen, hI, hb⟩⟩
  let ψ : Pair.Hom S R :=
    ⟨φ.toRingHom, φ.continuous_toRingHom, fun a ha ↦
      hV (subset_plusClosure _ ⟨a, ha, rfl⟩)⟩
  let hR := isSheafyForEveryPresentation_of_isStronglyNoetherian R.isRingOfIntegralElements
  -- The source ring A need not be a field, so compare the two maps by their ring maps.
  have heq : fieldPairRestriction T ≫ comapOfPair hS hT φ =
      fieldPairRestriction R ≫ comapOfPair hS hR ψ := by
    apply (ofPairHomEquiv hS _).injective
    apply Pair.Hom.ext
    simp only [ofPairHomEquiv_comp, ofPairHomEquiv_comapOfPair, Pair.Hom.toRingHom_comp,
      ofPairHomEquiv_fieldPairRestriction, RingHom.id_comp, ψ]
  obtain ⟨c, hc, _⟩ := (isFieldPairPartiallyProper_iff _).mp h K R V.mem_or_inv_mem
    (fieldPairRestriction T) (comapOfPair hS hR ψ) heq
  let hK := isSheafyForEveryPresentation_of_isStronglyNoetherian
    (Pair.powerBounded K).isRingOfIntegralElements
  have he : (ofPairHomEquiv hT hR c).toRingHom = RingHom.id K := by
    simpa only [ofPairHomEquiv_comp, Pair.Hom.toRingHom_comp,
      ofPairHomEquiv_fieldPairRestriction, RingHom.id_comp] using
      congrArg (fun f ↦ (ofPairHomEquiv hT hK f).toRingHom) hc.1
  apply hxV
  apply (V.mem_toSubring x).mp
  simpa only [← Pair.Hom.coe_toRingHom, he, RingHom.id_apply] using
    (ofPairHomEquiv hT hR c).map_mem_plus x hx

/-- Restriction to any strictly smaller plus ring fails the field-pair test. -/
theorem not_isFieldPairPartiallyProper_fieldPairRestriction (S : Pair K)
    (hne : S.plus ≠ (Pair.powerBounded K).plus) :
    ¬ IsFieldPairPartiallyProper (fieldPairRestriction S) := by
  intro h
  have hle : S.plus ≤ (Pair.powerBounded K).plus := by
    rw [Pair.powerBounded_plus]
    exact S.isRingOfIntegralElements.le_powerBoundedSubring
  rw [fieldPairRestriction_eq_comapOfPair] at h
  have hcl := (isFieldPairPartiallyProper_comapOfPair_iff _ _ S.toPowerBounded).mp h
  have := S.isRingOfIntegralElements.isIntegrallyClosedIn
  apply hne (le_antisymm hle (hcl.trans ?_))
  apply plusClosure_le S.isRingOfIntegralElements.isOpen
  rintro _ ⟨x, hx, rfl⟩
  simpa using hx

/-- Identities and composites of field-pair partially proper morphisms satisfy the test. -/
instance IsFieldPairPartiallyProper.isMultiplicative :
    IsFieldPairPartiallyProper.{u}.IsMultiplicative where
  id_mem X := (isFieldPairPartiallyProper_iff _).mpr fun _ _ _ _ S _ a b h ↦
    ⟨b, ⟨by simpa using h.symm, Category.comp_id _⟩, fun _ hc ↦ by simpa using hc.2⟩
  comp_mem f g hf hg := by
    refine (isFieldPairPartiallyProper_iff _).mpr fun T _ _ _ S hS a b h ↦ ?_
    obtain ⟨d, hd, ud⟩ := (isFieldPairPartiallyProper_iff g).mp hg T S hS (a ≫ f) b
      ((Category.assoc _ _ _).trans h)
    obtain ⟨c, hc, uc⟩ := (isFieldPairPartiallyProper_iff f).mp hf T S hS a d hd.1.symm
    refine ⟨c, ⟨hc.1, by rw [← Category.assoc, hc.2, hd.2]⟩, fun e he ↦ uc e ⟨he.1, ?_⟩⟩
    exact ud _ ⟨by rw [← Category.assoc, he.1], by rw [Category.assoc, he.2]⟩

/-- If `g` and `f ≫ g` satisfy the field-pair test, so does `f`. -/
instance IsFieldPairPartiallyProper.hasOfPostcompProperty :
    IsFieldPairPartiallyProper.{u}.HasOfPostcompProperty IsFieldPairPartiallyProper.{u} := by
  refine ⟨fun f g hg hfg ↦ (isFieldPairPartiallyProper_iff f).mpr ?_⟩
  intro T _ _ _ S hS a b h
  obtain ⟨c, hc, uc⟩ := (isFieldPairPartiallyProper_iff _).mp hfg T S hS a (b ≫ g)
    (by rw [← Category.assoc, h, Category.assoc])
  refine ⟨c, ⟨hc.1, ?_⟩, fun d hd ↦ uc d ⟨hd.1, by rw [← Category.assoc, hd.2]⟩⟩
  exact ((isFieldPairPartiallyProper_iff g).mp hg T S hS (a ≫ f) (b ≫ g)
    (by rw [h, Category.assoc])).unique
      ⟨by rw [← Category.assoc, hc.1], by rw [Category.assoc, hc.2]⟩ ⟨h.symm, rfl⟩

/-- A pullback of a field-pair partially proper morphism satisfies the test. -/
instance IsFieldPairPartiallyProper.isStableUnderBaseChange :
    IsFieldPairPartiallyProper.{u}.IsStableUnderBaseChange where
  of_isPullback {X Y P Z f g p q} sq hg := by
    refine (isFieldPairPartiallyProper_iff _).mpr fun T _ _ _ S hS a b h ↦ ?_
    have hab : (a ≫ p) ≫ g = fieldPairRestriction S ≫ (b ≫ f) := by
      rw [Category.assoc, sq.w, ← Category.assoc, h, Category.assoc]
    obtain ⟨d, hd, ud⟩ := (isFieldPairPartiallyProper_iff g).mp hg T S hS _ _ hab
    refine ⟨sq.lift d b hd.2, ⟨sq.hom_ext ?_ ?_, sq.lift_snd _ _ _⟩, fun e he ↦ ?_⟩
    · rw [Category.assoc, sq.lift_fst, hd.1]
    · rw [Category.assoc, sq.lift_snd, h]
    · apply sq.hom_ext
      · rw [sq.lift_fst]
        exact ud _ ⟨by rw [← Category.assoc, he.1], by
          rw [Category.assoc, sq.w, ← Category.assoc, he.2]⟩
      · rw [sq.lift_snd, he.2]

end TauCeti.AdicSpace
