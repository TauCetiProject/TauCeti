/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.RingTheory.Huber.Restricted.Noetherian

/-!
# Field-pair partial properness

For a complete nontrivially normed ultrametric field `K`, `fieldPairRestriction` is the
map from `Spa(K, K°)` to `Spa(K, K⁺)` induced by the identity of `K`. The property
`IsFieldPairPartiallyProper` tests the bijectivity of the comparison map for every such
field and every open bounded valuation subring `K⁺`. It applies to arbitrary adic spaces.

* `isFieldPairPartiallyProper_iff` expresses the test as unique lifting.
* `IsFieldPairPartiallyProper.isMultiplicative` gives identities and composition.
* `IsFieldPairPartiallyProper.isStableUnderBaseChange` gives stability for any pullback square.

* `isFieldPairPartiallyProper_comapOfPair_of_isIntegral` gives the test for maps of complete
  Hausdorff sheafy pairs with integral extension of plus rings.
* `not_isFieldPairPartiallyProper_fieldPairRestriction` rules out restriction to a strictly
  smaller valuation subring.

## References

* A. Caraiani and P. Scholze, *On the generic part of the cohomology of compact unitary
  Shimura varieties*, §4.2, Proposition 4.2.19.
-/

public section

open CategoryTheory

namespace TauCeti.AdicSpace

open Huber

universe u

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The restriction from the power-bounded pair to a Huber pair on the same field. -/
noncomputable def fieldPairRestriction (S : Pair K) :
    ofPair (Pair.powerBounded K) (isSheafyForEveryPresentation_of_isStronglyNoetherian
      (Pair.powerBounded K).isRingOfIntegralElements) ⟶
    ofPair S (isSheafyForEveryPresentation_of_isStronglyNoetherian S.isRingOfIntegralElements) :=
  comapOfPair _ _ {
    toRingHom := RingHom.id K
    continuous_toRingHom := continuous_id
    map_mem_plus := fun x hx ↦ by
      rw [Pair.powerBounded_plus]
      exact S.isRingOfIntegralElements.le_powerBoundedSubring hx }

/-- The ring map of the restriction is the identity on the field. -/
@[simp]
theorem fieldPairRestriction_toRingHom (S : Pair K) :
    (ofPairHomEquiv _ _ (fieldPairRestriction S)).toRingHom = RingHom.id K := by
  simp [fieldPairRestriction]

variable {X Y : AdicSpace.{u}}

/-- For each complete nontrivially normed ultrametric field and Huber pair `S` on it
whose plus ring is a valuation subring, the comparison to the fibre product of points
is bijective. -/
def IsFieldPairPartiallyProper : MorphismProperty AdicSpace.{u} := fun _ _ f ↦
  ∀ (T : Type u) [NontriviallyNormedField T] [IsUltrametricDist T] [CompleteSpace T]
    (S : Pair T), (∀ x, x ∈ S.plus ∨ x⁻¹ ∈ S.plus) →
    Function.Bijective (fun (a : ofPair S (isSheafyForEveryPresentation_of_isStronglyNoetherian
      S.isRingOfIntegralElements) ⟶ _) ↦
      (⟨(fieldPairRestriction S ≫ a, a ≫ f), Category.assoc _ _ _⟩ :
        {p : (_ ⟶ _) × (_ ⟶ _) // p.1 ≫ f = fieldPairRestriction S ≫ p.2}))

/-- The comparison is bijective precisely when each compatible pair of points has a
unique lift. -/
theorem isFieldPairPartiallyProper_iff (f : X ⟶ Y) :
    IsFieldPairPartiallyProper f ↔
      ∀ (T : Type u) [NontriviallyNormedField T] [IsUltrametricDist T] [CompleteSpace T]
        (S : Pair T), (∀ x, x ∈ S.plus ∨ x⁻¹ ∈ S.plus) →
        ∀ (a : _ ⟶ X) (b : _ ⟶ Y), a ≫ f = fieldPairRestriction S ≫ b →
          ∃! c, fieldPairRestriction S ≫ c = a ∧ c ≫ f = b := by
  constructor
  · intro h T _ _ _ S hS a b hab
    obtain ⟨c, hc, hu⟩ := (Function.bijective_iff_existsUnique _).mp (h T S hS) ⟨(a, b), hab⟩
    exact ⟨c, Prod.mk.inj (congrArg Subtype.val hc), fun d hd ↦
      hu d (Subtype.ext (Prod.ext hd.1 hd.2))⟩
  · intro h T _ _ _ S hS
    refine (Function.bijective_iff_existsUnique _).mpr fun p ↦ ?_
    obtain ⟨c, hc, hu⟩ := h T S hS p.val.1 p.val.2 p.property
    exact ⟨c, Subtype.ext (Prod.ext hc.1 hc.2), fun d hd ↦
      hu d (Prod.ext_iff.mp (congrArg Subtype.val hd))⟩

/-- For complete Hausdorff sheafy Huber pairs, the map of affinoids satisfies the field-pair
test if every element of the target plus ring is integral over the image of the source
plus ring. -/
theorem isFieldPairPartiallyProper_comapOfPair_of_isIntegral
    {A B : Type u} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T0Space B] [IsHuberRing B]
    {S : Pair A} {T : Pair B}
    (hS : IsSheafyForEveryPresentation S.plus) (hT : IsSheafyForEveryPresentation T.plus)
    (φ : Pair.Hom S T) (hint : ∀ x ∈ T.plus, IsIntegral (S.plus.map φ.toRingHom) x) :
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
      fieldPairRestriction_toRingHom, RingHom.id_comp] using
      congrArg (fun f ↦ (ofPairHomEquiv hS hL f).toRingHom) hab
  let ψ : Pair.Hom T R :=
    { toRingHom := α.toRingHom
      continuous_toRingHom := α.continuous_toRingHom
      map_mem_plus := fun x hx ↦ β.map_mem_plus_of_isIntegral α.toRingHom h (hint x hx) }
  have inj : Function.Injective (ofPairHomEquiv hR hL (fieldPairRestriction R)).toRingHom := by
    rw [fieldPairRestriction_toRingHom]
    exact Function.injective_id
  have ha : fieldPairRestriction R ≫ comapOfPair hT hR ψ = a := by
    apply (ofPairHomEquiv hT hL).injective
    apply Pair.Hom.ext
    rw [ofPairHomEquiv_comp, ofPairHomEquiv_comapOfPair, Pair.Hom.toRingHom_comp,
      fieldPairRestriction_toRingHom, RingHom.id_comp]
  refine ⟨comapOfPair hT hR ψ, ⟨ha, ?_⟩, fun c hc ↦ ?_⟩
  · apply (ofPair_comp_right_inj _ inj).mp
    rw [← Category.assoc, ha, hab]
  · exact (ofPair_comp_right_inj _ inj).mp (hc.1.trans ha.symm)

/-- Restriction to a strictly smaller valuation subring fails the field-pair test. -/
theorem not_isFieldPairPartiallyProper_fieldPairRestriction (S : Pair K)
    (hS : ∀ x, x ∈ S.plus ∨ x⁻¹ ∈ S.plus) (hne : S.plus ≠ (Pair.powerBounded K).plus) :
    ¬ IsFieldPairPartiallyProper (fieldPairRestriction S) := by
  intro h
  obtain ⟨c, hc, _⟩ := (isFieldPairPartiallyProper_iff _).mp h K S hS (𝟙 _) (𝟙 _)
    (by rw [Category.id_comp, Category.comp_id])
  let hK := isSheafyForEveryPresentation_of_isStronglyNoetherian
    (Pair.powerBounded K).isRingOfIntegralElements
  have he : (ofPairHomEquiv hK _ c).toRingHom = RingHom.id K := by
    simpa only [ofPairHomEquiv_comp, ofPairHomEquiv_id, Pair.Hom.toRingHom_comp,
      fieldPairRestriction_toRingHom, RingHom.id_comp, Pair.Hom.toRingHom_id] using
      congrArg (fun f ↦ (ofPairHomEquiv hK hK f).toRingHom) hc.1
  apply hne
  refine le_antisymm ?_ fun x hx ↦ ?_
  · rw [Pair.powerBounded_plus]
    exact S.isRingOfIntegralElements.le_powerBoundedSubring
  · simpa only [← Pair.Hom.coe_toRingHom, he, RingHom.id_apply] using
      (ofPairHomEquiv hK _ c).map_mem_plus x hx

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
