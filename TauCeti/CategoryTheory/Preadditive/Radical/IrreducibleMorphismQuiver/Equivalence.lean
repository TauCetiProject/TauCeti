/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.AlmostSplit.Sequence
public import TauCeti.CategoryTheory.Preadditive.Indecomposable
public import TauCeti.CategoryTheory.Preadditive.Radical.IrreducibleMorphismQuiver.Translation
import TauCeti.CategoryTheory.AlmostSplit.Equivalence
import TauCeti.CategoryTheory.AlmostSplit.Uniqueness
import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# The quiver of irreducible morphisms along an equivalence of categories

Let `E : C ≌ D` be an equivalence of preadditive categories with binary biproducts, and let `P`
and `P'` be properties of the objects of `C` and `D` that `E` identifies: an object `M` of `C`
satisfies `P` exactly when `E M` satisfies `P'`. Then `E` identifies the quivers of irreducible
morphisms `TauCeti.IrreducibleMorphismQuiver k P` and `TauCeti.IrreducibleMorphismQuiver k P'`:

* the vertices correspond, the class of `M` being sent to the class of `E M`;
* if `E` is `k`-linear, corresponding pairs of vertices are joined by the same number of arrows,
  by the equivalence `CategoryTheory.Equivalence.irreducibleMorphismSpaceEquiv` of spaces of
  irreducible morphisms;
* if two Auslander–Reiten translations on `P` and `P'` are both realized by almost-split
  sequences, the vertex correspondence commutes with the partial translations, because `E`
  preserves almost-split sequences (`CategoryTheory.ShortComplex.isAlmostSplit_map_iff`) and the
  left-hand end of an almost-split sequence is determined by its right-hand end
  (`CategoryTheory.ShortComplex.IsAlmostSplit.nonempty_iso_X₁`).

## Main definitions and results

* `CategoryTheory.Equivalence.irreducibleMorphismQuiverEquiv`: the correspondence of vertices.
  It is the object map of Mathlib's `CategoryTheory.Equivalence.congrFullSubcategory`, passed to
  skeletons.
* `CategoryTheory.Equivalence.irreducibleMorphismQuiverEquiv_of`: its value on the class of an
  object.
* `CategoryTheory.Equivalence.card_arrows_irreducibleMorphismQuiverEquiv`: it preserves the
  number of arrows.
* `CategoryTheory.Equivalence.map_irreducibleMorphismQuiverEquiv_translate`: it commutes with
  Auslander–Reiten translations realized by almost-split sequences.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*, Cambridge
  University Press (1995), Sections V.1 and VII.1.
-/

public section

namespace CategoryTheory.Equivalence

open TauCeti Limits IrreducibleMorphismQuiver

universe w v v' u u'

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [HasBinaryBiproducts D]
  {P : ObjectProperty C} {P' : ObjectProperty D} [P'.IsClosedUnderIsomorphisms]
  (E : C ≌ D) (k : Type w) (h : ∀ M : C, P' (E.functor.obj M) ↔ P M)

/-- The equivalence between the indecomposable objects satisfying `P` and those satisfying
`P'`. -/
private noncomputable def indecomposableEquivalence :
    ObjectProperty.FullSubcategory (fun M : C ↦ P M ∧ Indecomposable M) ≌
      ObjectProperty.FullSubcategory (fun N : D ↦ P' N ∧ Indecomposable N) :=
  letI : ObjectProperty.IsClosedUnderIsomorphisms (fun N : D ↦ P' N ∧ Indecomposable N) :=
    ⟨fun i hN ↦ ⟨P'.prop_of_iso i hN.1, hN.2.of_iso i⟩⟩
  E.congrFullSubcategory
    (funext fun M ↦ propext ((h M).and (E.indecomposable_functor_obj_iff M)))

/-- An equivalence of categories that identifies two object properties identifies the vertices
of their quivers of irreducible morphisms: the isomorphism class of an indecomposable object
`M` is sent to the isomorphism class of its image. -/
noncomputable def irreducibleMorphismQuiverEquiv :
    IrreducibleMorphismQuiver k P ≃ IrreducibleMorphismQuiver k P' :=
  equivSkeleton.trans <|
    (indecomposableEquivalence E h).skeletonIsoCat.objEquiv.trans equivSkeleton.symm

/-- The vertex correspondence sends the class of an object to the class of its image. -/
theorem irreducibleMorphismQuiverEquiv_of {M : C} (hM : P M) (hI : Indecomposable M) :
    E.irreducibleMorphismQuiverEquiv k h (of k hM hI) =
      of k ((h M).2 hM) (E.indecomposable_functor_obj hI) := by
  let X : ObjectProperty.FullSubcategory (fun N : C ↦ P N ∧ Indecomposable N) := ⟨M, hM, hI⟩
  let F := indecomposableEquivalence E h
  have hX : F.skeletonIsoCat.objEquiv (toSkeleton X) = toSkeleton (F.functor.obj X) :=
    F.functor.mapSkeleton_obj_toSkeleton X
  simp only [irreducibleMorphismQuiverEquiv, Equiv.trans_apply, equivSkeleton_apply, isoClass_of]
  rw [hX, equivSkeleton_symm_toSkeleton, of_eq_of_iff]
  -- The restricted functor applies the original functor to the underlying object.
  exact ⟨Iso.refl _⟩

/-- The image of a vertex is the class of the image of its chosen representative. -/
theorem irreducibleMorphismQuiverEquiv_eq_of_representative (a : IrreducibleMorphismQuiver k P) :
    E.irreducibleMorphismQuiverEquiv k h a =
      of k ((h _).2 a.representative_property.1)
        (E.indecomposable_functor_obj a.representative_property.2) :=
  (congrArg (E.irreducibleMorphismQuiverEquiv k h) (of_representative a).symm).trans
    (E.irreducibleMorphismQuiverEquiv_of k h a.representative_property.1
      a.representative_property.2)

/-- A linear equivalence preserves the number of arrows between two vertices of the quiver of
irreducible morphisms. -/
theorem card_arrows_irreducibleMorphismQuiverEquiv [DivisionRing k] [Linear k C] [Linear k D]
    [E.functor.Additive] [E.functor.Linear k] (a b : IrreducibleMorphismQuiver k P) :
    Nat.card (E.irreducibleMorphismQuiverEquiv k h a ⟶ E.irreducibleMorphismQuiverEquiv k h b) =
      Nat.card (a ⟶ b) := by
  rw [irreducibleMorphismQuiverEquiv_eq_of_representative,
    irreducibleMorphismQuiverEquiv_eq_of_representative, card_arrows_of, card_arrows]
  exact (E.irreducibleMorphismSpaceEquiv k a.representative b.representative).finrank_eq.symm

section Translation

variable [E.functor.Additive] [Balanced D] (T : ARTranslation P) (T' : ARTranslation P')
  (hT : ∀ (M : C) (hM : P M), Indecomposable M → ¬ Projective M →
    ∃ S : ShortComplex C, S.IsAlmostSplit ∧ Nonempty (S.X₃ ≅ M) ∧
      Nonempty (S.X₁ ≅ T.obj M hM))
  (hT' : ∀ (N : D) (hN : P' N), Indecomposable N → ¬ Projective N →
    ∃ S : ShortComplex D, S.IsAlmostSplit ∧ Nonempty (S.X₃ ≅ N) ∧
      Nonempty (S.X₁ ≅ T'.obj N hN))

include hT hT' in
/-- The vertex correspondence commutes with translation, at the class of a given object. -/
private theorem map_irreducibleMorphismQuiverEquiv_translate_of {M : C} (hM : P M)
    (hI : Indecomposable M) :
    (T.translate (of k hM hI)).map (E.irreducibleMorphismQuiverEquiv k h) =
      T'.translate (E.irreducibleMorphismQuiverEquiv k h (of k hM hI)) := by
  rw [irreducibleMorphismQuiverEquiv_of]
  by_cases hp : Projective M
  · rw [(T.translate_of_eq_none_iff hM hI).mpr hp, Option.map_none]
    exact ((T'.translate_of_eq_none_iff _ _).mpr ((E.map_projective_iff M).mpr hp)).symm
  · have hp' : ¬ Projective (E.functor.obj M) := fun hq ↦ hp ((E.map_projective_iff M).mp hq)
    rw [T.translate_of hM hI hp, Option.map_some, irreducibleMorphismQuiverEquiv_of]
    refine ((T'.translate_of_eq_some_of_iff _ _ _ _).mpr ⟨hp', ?_⟩).symm
    obtain ⟨S, hS, ⟨c⟩, ⟨d⟩⟩ := hT M hM hI hp
    obtain ⟨S', hS', ⟨c'⟩, ⟨d'⟩⟩ :=
      hT' _ ((h M).2 hM) (E.indecomposable_functor_obj hI) hp'
    have := hS.shortExact.exact.hasHomology
    obtain ⟨j⟩ := hS'.nonempty_iso_X₁ ((S.isAlmostSplit_map_iff E.functor).mpr hS)
      (c' ≪≫ E.functor.mapIso c.symm)
    exact ⟨d'.symm ≪≫ j ≪≫ E.functor.mapIso d⟩

include hT hT' in
/-- **An equivalence commutes with Auslander–Reiten translation.** Suppose `E` identifies the
object properties `P` and `P'`, and that translations `T` on `P` and `T'` on `P'` are realized by
almost-split sequences: every non-projective indecomposable object satisfying the property is
the right-hand end of an almost-split sequence whose left-hand end is its translate. Then the
vertex correspondence of `E` carries the partial translation of `T` to that of `T'`. -/
theorem map_irreducibleMorphismQuiverEquiv_translate (a : IrreducibleMorphismQuiver k P) :
    (T.translate a).map (E.irreducibleMorphismQuiverEquiv k h) =
      T'.translate (E.irreducibleMorphismQuiverEquiv k h a) := by
  have ha := map_irreducibleMorphismQuiverEquiv_translate_of E k h T T' hT hT'
    a.representative_property.1 a.representative_property.2
  rwa [of_representative] at ha

end Translation

end CategoryTheory.Equivalence
