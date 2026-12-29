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

/-!
# Field-pair partial properness

For a complete nontrivially normed ultrametric field `K`, `fieldPairRestriction` is the
map from `Spa(K, K°)` to `Spa(K, K⁺)` induced by the identity of `K`. The property
`IsFieldPairPartiallyProper` tests the bijectivity of the comparison map for every such
field and every open bounded valuation subring `K⁺`. It applies to arbitrary adic spaces.
This test imposes no finite-type hypothesis. Huber's `TauCeti.AdicSpace.IsPartiallyProper`
also requires local +weak finite type. We prove no comparison between the two properties.

* `isFieldPairPartiallyProper_def` exposes the bijectivity criterion.
* `isFieldPairPartiallyProper_iff` expresses the test as unique lifting.
* `IsFieldPairPartiallyProper.isMultiplicative` gives identities and composition.
* `IsFieldPairPartiallyProper.hasOfPostcompProperty` gives cancellation of a postcomposition.
* `IsFieldPairPartiallyProper.isStableUnderBaseChange` gives stability for any pullback square.

* `isFieldPairPartiallyProper_comapOfPair_of_mem_closure_isIntegral` gives the test for maps of
  complete Hausdorff sheafy pairs when the target plus ring lies in the closure of the
  elements integral over the image of the source plus ring.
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

/-- For each complete nontrivially normed ultrametric field and Huber pair `S` on it
whose plus ring is a valuation subring, the comparison to the fibre product of points
is bijective. -/
def IsFieldPairPartiallyProper : MorphismProperty AdicSpace.{u} := fun _ _ f ↦
  ∀ (T : Type u) [NontriviallyNormedField T] [IsUltrametricDist T] [CompleteSpace T]
    (S : Pair T), (∀ x, x ∈ S.plus ∨ x⁻¹ ∈ S.plus) →
    Function.Bijective (fun (a : ofPair S (isSheafyForEveryPresentation_of_isStronglyNoetherian
      S.isRingOfIntegralElements) ⟶ _) ↦
      (⟨(fieldPairRestriction S ≫ a, a ≫ f), Category.assoc _ _ _⟩ :
        Function.Pullback (· ≫ f) (fieldPairRestriction S ≫ ·)))

/-- The comparison to the pullback of sets of points is bijective for every test pair. -/
theorem isFieldPairPartiallyProper_def (f : X ⟶ Y) :
    IsFieldPairPartiallyProper f ↔
      ∀ (T : Type u) [NontriviallyNormedField T] [IsUltrametricDist T] [CompleteSpace T]
        (S : Pair T), (∀ x, x ∈ S.plus ∨ x⁻¹ ∈ S.plus) →
        Function.Bijective (fun (a : ofPair S (isSheafyForEveryPresentation_of_isStronglyNoetherian
          S.isRingOfIntegralElements) ⟶ X) ↦
          (⟨(fieldPairRestriction S ≫ a, a ≫ f), Category.assoc _ _ _⟩ :
            Function.Pullback (· ≫ f) (fieldPairRestriction S ≫ ·))) :=
  Iff.rfl

/-- The comparison is bijective precisely when each compatible pair of points has a
unique lift. -/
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

/-- The smallest ring of integral elements containing the image of the source plus ring
suffices for field-pair partial properness. -/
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
  have hU : IsRingOfIntegralElements U := by
    apply isRingOfIntegralElements_plusClosure
    rintro _ ⟨x, hx, rfl⟩
    exact T.isRingOfIntegralElements.le_powerBoundedSubring (φ.map_mem_plus x hx)
  have := hU.isIntegrallyClosedIn
  have hm : Set.MapsTo id {y : B | IsIntegral (S.plus.map φ.toRingHom) y} (U : Set B) := by
    intro x hx
    have hle : (integralClosure (S.plus.map φ.toRingHom) B).toSubring ≤ U :=
      Subring.integralClosure_subring_le_iff.mpr (subset_plusClosure _)
    exact hle ((mem_integralClosure_iff _ _).mpr hx)
  exact fun x hx ↦ hm.closure_left continuous_id
    (U.toAddSubgroup.isClosed_of_isOpen hU.isOpen) (hint x hx)

/-- Restriction to any strictly smaller plus ring fails the field-pair test. -/
theorem not_isFieldPairPartiallyProper_fieldPairRestriction (S : Pair K)
    (hne : S.plus ≠ (Pair.powerBounded K).plus) :
    ¬ IsFieldPairPartiallyProper (fieldPairRestriction S) := by
  intro h
  have hle : S.plus ≤ (Pair.powerBounded K).plus := by
    rw [Pair.powerBounded_plus]
    exact S.isRingOfIntegralElements.le_powerBoundedSubring
  have hnot : ¬ (Pair.powerBounded K).plus ≤ S.plus := fun hl ↦ hne (le_antisymm hle hl)
  obtain ⟨x, hx, hxS⟩ := Set.not_subset.mp hnot
  have := S.isRingOfIntegralElements.isIntegrallyClosedIn
  obtain ⟨V, hV, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxS
  have hxB : x ∈ powerBoundedSubring K := by
    rw [← Pair.powerBounded_plus]
    exact hx
  have hb : V.toSubring ≤ powerBoundedSubring K := by
    intro y hy
    rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one]
    by_contra! hlarge
    have hy0 : y ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hlarge)
    have hxy : ‖x / y‖ < 1 := by
      rw [norm_div, div_lt_one (zero_lt_one.trans hlarge)]
      exact (isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp hxB)).trans_lt hlarge
    apply hxV
    apply (V.mem_toSubring x).mp
    simpa only [div_mul_cancel₀ _ hy0] using V.toSubring.mul_mem
      (hV (S.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hxy))) hy
  have : IsFractionRing V.toSubring K := inferInstanceAs (IsFractionRing V K)
  have hI : IsIntegrallyClosedIn V.toSubring K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp (inferInstanceAs (IsIntegrallyClosed V))
  let R : Pair K := ⟨V.toSubring,
    ⟨V.toSubring.toAddSubgroup.isOpen_of_mem_nhds (g := 0)
      (Filter.mem_of_superset (S.isRingOfIntegralElements.isOpen.mem_nhds S.plus.zero_mem) hV),
      hI, hb⟩⟩
  let b := comapOfPair (isSheafyForEveryPresentation_of_isStronglyNoetherian
    S.isRingOfIntegralElements) (isSheafyForEveryPresentation_of_isStronglyNoetherian
      R.isRingOfIntegralElements) (Pair.Hom.ofLE (S := S) (T := R) hV)
  let hK := isSheafyForEveryPresentation_of_isStronglyNoetherian
    (Pair.powerBounded K).isRingOfIntegralElements
  have heq : 𝟙 _ ≫ fieldPairRestriction S = fieldPairRestriction R ≫ b := by
    apply (ofPairHomEquiv _ hK).injective
    apply Pair.Hom.ext
    simp [b, ofPairHomEquiv_comp]
  obtain ⟨c, hc, _⟩ := (isFieldPairPartiallyProper_iff _).mp h K R V.mem_or_inv_mem (𝟙 _) b heq
  have he : (ofPairHomEquiv hK _ c).toRingHom = RingHom.id K := by
    simpa only [ofPairHomEquiv_comp, ofPairHomEquiv_id, Pair.Hom.toRingHom_comp,
      ofPairHomEquiv_fieldPairRestriction, RingHom.id_comp, Pair.Hom.toRingHom_id] using
      congrArg (fun f ↦ (ofPairHomEquiv hK hK f).toRingHom) hc.1
  apply hxV
  apply (V.mem_toSubring x).mp
  simpa only [← Pair.Hom.coe_toRingHom, he, RingHom.id_apply] using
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
