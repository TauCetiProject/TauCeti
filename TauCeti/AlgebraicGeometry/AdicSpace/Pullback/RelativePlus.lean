/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AdicSpace.Pullback.Affinoid
public import TauCeti.RingTheory.Huber.Pair.RelativePlus

/-!
# Relative plus rings and affinoid pullbacks

The comparison between relative and absolute compactifications on affinoids uses a square
of Huber pairs with the least rings of integral elements at the top.

## Main results

* `Pair.leastPlusPair` equips a commutative Huber ring with its least ring of integral
  elements. `Pair.Hom.onLeastPlusPairs` uses the same ring map between these pairs.
* `Pair.Hom.isCompletedPushout_relativePlus` gives the completed pushout for any morphism
  of commutative Huber pairs in one universe.
* `AdicSpace.isPullback_relativePlus` gives the pullback when the rings are complete and
  Hausdorff and all four pairs are sheafy for every presentation.

## References

* Peter Scholze, *Étale cohomology of diamonds*, §18, Propositions 18.6 and 18.7.
* `TauCeti.Huber.Pair.Hom.relativePlus` and `TauCeti.Huber.IsCompletedPushout.of_existsUnique_desc`.
-/

public section

namespace TauCeti.Huber.Pair

variable {A B C : Type*}
  [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
  [CommRing C] [TopologicalSpace C] [IsTopologicalRing C] [IsHuberRing C]
  {S : Pair A} {T : Pair B} {U : Pair C}

/-- The pair with the least ring of integral elements on a commutative Huber ring. -/
noncomputable def leastPlusPair (A : Type*) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] : Pair A where
  plus := plusClosure ∅
  isRingOfIntegralElements := isRingOfIntegralElements_plusClosure (Set.empty_subset _)

/-- The plus ring is the plus closure of the empty set. -/
@[simp]
theorem leastPlusPair_plus (A : Type*) [CommRing A] [TopologicalSpace A]
    [IsTopologicalRing A] [IsHuberRing A] :
    (leastPlusPair A).plus = plusClosure ∅ := (rfl)

/-- Every ring of integral elements contains the least one. -/
theorem leastPlusPair_le (S : Pair A) : (leastPlusPair A).plus ≤ S.plus := by
  rw [leastPlusPair_plus]
  have := S.isRingOfIntegralElements.isIntegrallyClosedIn
  exact plusClosure_le S.isRingOfIntegralElements.isOpen (Set.empty_subset _)

namespace Hom

/-- A morphism of Huber pairs induces a morphism between the pairs with least plus rings. -/
noncomputable def onLeastPlusPairs (f : Hom S T) : Hom (leastPlusPair A) (leastPlusPair B) where
  toRingHom := f.toRingHom
  continuous_toRingHom := f.continuous_toRingHom
  map_mem_plus x hx := by
    rw [leastPlusPair_plus] at hx ⊢
    have h := map_plusClosure_le f.continuous_toRingHom (∅ : Set A)
    rw [Set.image_empty] at h
    exact h ⟨x, hx, rfl⟩

/-- The induced morphism has the original underlying ring map. -/
@[simp]
theorem toRingHom_onLeastPlusPairs (f : Hom S T) :
    f.onLeastPlusPairs.toRingHom = f.toRingHom := (rfl)

/-- Passing to the least plus rings preserves identity maps. -/
@[simp]
theorem onLeastPlusPairs_id (S : Pair A) :
    (Hom.id S).onLeastPlusPairs = Hom.id (leastPlusPair A) := by
  apply Hom.ext
  simp

/-- Passing to the least plus rings preserves composition. -/
@[simp]
theorem onLeastPlusPairs_comp (g : Hom T U) (f : Hom S T) :
    (g.comp f).onLeastPlusPairs = g.onLeastPlusPairs.comp f.onLeastPlusPairs := by
  apply Hom.ext
  simp

/-- The maps from the least plus rings commute with any morphism of Huber pairs. -/
@[simp]
theorem ofLE_comp_onLeastPlusPairs (f : Hom S T) :
    (ofLE (leastPlusPair_le T)).comp f.onLeastPlusPairs =
      f.comp (ofLE (leastPlusPair_le S)) := by
  apply Hom.ext
  simp

universe u

/-- For a morphism of Huber pairs in one universe, the relative plus pair gives the
completed pushout along the inclusion of the least plus ring of the source. -/
theorem isCompletedPushout_relativePlus {A B : Type u}
    [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsHuberRing B]
    {S : Pair A} {T : Pair B} (f : Hom S T) :
    IsCompletedPushout f.onLeastPlusPairs (ofLE (leastPlusPair_le S))
      (ofLE (leastPlusPair_le f.relativePlus)) f.toRelativePlus := by
  apply IsCompletedPushout.of_existsUnique_desc
  · apply Hom.ext
    simp
  intro D _ _ _ _ _ _ _ V a b hab
  have he : a.toRingHom.comp f.toRingHom = b.toRingHom := by
    simpa using congrArg Hom.toRingHom hab
  have hplus : f.relativePlus.plus ≤ V.plus.comap a.toRingHom := by
    rw [relativePlus_plus]
    have := V.isRingOfIntegralElements.isIntegrallyClosedIn
    have h := map_plusClosure_le a.continuous_toRingHom (f.toRingHom '' S.plus)
    rw [← Set.image_comp, ← RingHom.coe_comp, he] at h
    exact Subring.map_le_iff_le_comap.mp (h.trans
      (plusClosure_le V.isRingOfIntegralElements.isOpen (Set.image_subset_iff.mpr b.map_mem_plus)))
  refine ⟨⟨a.toRingHom, a.continuous_toRingHom, fun _ hx ↦ hplus hx⟩, ⟨?_, ?_⟩, ?_⟩
  · apply Hom.ext
    rw [toRingHom_comp, toRingHom_ofLE, RingHom.comp_id]
  · apply Hom.ext
    rw [toRingHom_comp, toRingHom_toRelativePlus]
    exact he
  · intro k hk
    apply Hom.ext
    simpa using congrArg Hom.toRingHom hk.1

end Hom
end TauCeti.Huber.Pair

namespace TauCeti.AdicSpace

open _root_.CategoryTheory Huber Huber.Pair PreAdicSpace ValuationSpectrum

universe u

/-- For complete Hausdorff Huber rings, if the source, both least plus pairs and the
relative plus pair are sheafy for every presentation, the relative square is a pullback. -/
theorem isPullback_relativePlus {A B : Type u}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T0Space A] [IsHuberRing A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [CompleteSpace B] [T0Space B] [IsHuberRing B]
    {S : Pair A} {T : Pair B} (f : Pair.Hom S T)
    (hA : IsSheafyForEveryPresentation (leastPlusPair A).plus)
    (hB : IsSheafyForEveryPresentation (leastPlusPair B).plus)
    (hS : IsSheafyForEveryPresentation S.plus)
    (hR : IsSheafyForEveryPresentation f.relativePlus.plus) :
    IsPullback
      (comapOfPair hB hR (Pair.Hom.ofLE (leastPlusPair_le f.relativePlus)))
      (comapOfPair hS hR f.toRelativePlus)
      (comapOfPair hA hB f.onLeastPlusPairs)
      (comapOfPair hA hS (Pair.Hom.ofLE (leastPlusPair_le S))) :=
  isPullback_ofPair_of_isCompletedPushout hA hB hS hR f.isCompletedPushout_relativePlus

end TauCeti.AdicSpace
