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

/-!
# The quiver of irreducible morphisms along an equivalence of categories

Let `E : C ≌ D` be an equivalence of preadditive categories with binary biproducts, and let `P`
and `P'` be properties of the objects of `C` and `D` that `E` identifies: an object `M` of `C`
satisfies `P` exactly when `E M` satisfies `P'`. Then `E` identifies the quivers of irreducible
morphisms `TauCeti.IrreducibleMorphismQuiver k P` and `TauCeti.IrreducibleMorphismQuiver k P'`:

* the vertices correspond, the class of `M` being sent to the class of `E M`;
* if `E` is `k`-linear, the spaces of irreducible morphisms between corresponding pairs of
  objects are linearly equivalent, by `CategoryTheory.Equivalence.irreducibleMorphismSpaceEquiv`.
  The arrows between two vertices index a basis of such a space, so this linear equivalence is
  what makes corresponding pairs of vertices be joined by arrow sets of the same cardinality;
* if two Auslander–Reiten translations on `P` and `P'` are both realized by almost-split
  sequences, the vertex correspondence commutes with the partial translations, because `E`
  preserves almost-split sequences (`CategoryTheory.ShortComplex.isAlmostSplit_map_iff`) and the
  left-hand end of an almost-split sequence is determined by its right-hand end
  (`CategoryTheory.ShortComplex.IsAlmostSplit.nonempty_iso_X₁`).

## Main definitions and results

* `CategoryTheory.Equivalence.irreducibleMorphismQuiverVertexEquiv`: the correspondence of
  vertices. It is the object map of the restricted equivalence
  `CategoryTheory.Equivalence.indecomposableEquivalence`, passed to skeletons.
* `CategoryTheory.Equivalence.irreducibleMorphismQuiverVertexEquiv_of`: its value on the class of an
  object.
* `CategoryTheory.Equivalence.card_arrows_irreducibleMorphismQuiverVertexEquiv`: for a linear
  equivalence it preserves the `Nat.card` of each set of arrows. Since `Nat.card` of an infinite
  set is `0`, this compares numbers of arrows only where the arrow sets are finite.
* `CategoryTheory.Equivalence.map_irreducibleMorphismQuiverVertexEquiv_translate`: it commutes with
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

/-- An equivalence of categories that identifies two object properties identifies the vertices
of their quivers of irreducible morphisms: the isomorphism class of an indecomposable object
`M` is sent to the isomorphism class of its image. -/
noncomputable def irreducibleMorphismQuiverVertexEquiv :
    IrreducibleMorphismQuiver k P ≃ IrreducibleMorphismQuiver k P' :=
  equivSkeleton.trans <|
    (E.indecomposableEquivalence h).skeletonIsoCat.objEquiv.trans equivSkeleton.symm

/-- The vertex correspondence sends the class of an object to the class of its image. -/
@[simp]
theorem irreducibleMorphismQuiverVertexEquiv_of {M : C} (hM : P M) (hI : Indecomposable M) :
    E.irreducibleMorphismQuiverVertexEquiv k h (of k hM hI) =
      of k ((h M).2 hM) (E.indecomposable_functor_obj hI) := by
  let X : ObjectProperty.FullSubcategory (fun N : C ↦ P N ∧ Indecomposable N) := ⟨M, hM, hI⟩
  let F := E.indecomposableEquivalence h
  have hX : F.skeletonIsoCat.objEquiv (toSkeleton X) = toSkeleton (F.functor.obj X) :=
    F.functor.mapSkeleton_obj_toSkeleton X
  simp only [irreducibleMorphismQuiverVertexEquiv, Equiv.trans_apply, equivSkeleton_apply,
    isoClass_of]
  rw [hX, equivSkeleton_symm_toSkeleton, of_eq_of_iff]
  exact ⟨eqToIso (E.indecomposableEquivalence_functor_obj_obj h X)⟩

/-- The image of a vertex is the class of the image of its chosen representative. -/
theorem irreducibleMorphismQuiverVertexEquiv_eq_of_representative
    (a : IrreducibleMorphismQuiver k P) :
    E.irreducibleMorphismQuiverVertexEquiv k h a =
      of k ((h _).2 a.representative_property.1)
        (E.indecomposable_functor_obj a.representative_property.2) :=
  (congrArg (E.irreducibleMorphismQuiverVertexEquiv k h) (of_representative a).symm).trans
    (E.irreducibleMorphismQuiverVertexEquiv_of k h a.representative_property.1
      a.representative_property.2)

/-- A linear equivalence preserves the `Nat.card` of the set of arrows between two vertices of
the quiver of irreducible morphisms. Here `Nat.card` of an infinite set is `0`, so the statement
compares actual numbers of arrows only where the arrow sets are finite, that is, where the spaces
of irreducible morphisms are finite-dimensional. No additivity hypothesis is needed: the functor
of an equivalence between categories with binary biproducts is additive. -/
@[simp]
theorem card_arrows_irreducibleMorphismQuiverVertexEquiv [DivisionRing k] [Linear k C]
    [Linear k D] [E.functor.Linear k] (a b : IrreducibleMorphismQuiver k P) :
    Nat.card (E.irreducibleMorphismQuiverVertexEquiv k h a ⟶
        E.irreducibleMorphismQuiverVertexEquiv k h b) = Nat.card (a ⟶ b) := by
  have : E.functor.Additive := Functor.additive_of_preserves_binary_products _
  rw [irreducibleMorphismQuiverVertexEquiv_eq_of_representative,
    irreducibleMorphismQuiverVertexEquiv_eq_of_representative, card_arrows_of, card_arrows]
  exact (E.irreducibleMorphismSpaceEquiv k a.representative b.representative).finrank_eq.symm

section Translation

variable [Balanced D] (T : ARTranslation P) (T' : ARTranslation P')
  (hT : ∀ (M : C) (hM : P M), Indecomposable M → ¬ Projective M →
    ∃ S : ShortComplex C, S.IsAlmostSplit ∧ Nonempty (S.X₃ ≅ M) ∧
      Nonempty (S.X₁ ≅ T.obj M hM))
  (hT' : ∀ (N : D) (hN : P' N), Indecomposable N → ¬ Projective N →
    ∃ S : ShortComplex D, S.IsAlmostSplit ∧ Nonempty (S.X₃ ≅ N) ∧
      Nonempty (S.X₁ ≅ T'.obj N hN))

include hT hT' in
/-- The vertex correspondence commutes with translation, at the class of a given object. -/
private theorem map_irreducibleMorphismQuiverVertexEquiv_translate_of {M : C} (hM : P M)
    (hI : Indecomposable M) :
    (T.translate (of k hM hI)).map (E.irreducibleMorphismQuiverVertexEquiv k h) =
      T'.translate (E.irreducibleMorphismQuiverVertexEquiv k h (of k hM hI)) := by
  rw [irreducibleMorphismQuiverVertexEquiv_of]
  by_cases hp : Projective M
  · rw [(T.translate_of_eq_none_iff hM hI).mpr hp, Option.map_none]
    exact ((T'.translate_of_eq_none_iff _ _).mpr ((E.map_projective_iff M).mpr hp)).symm
  · have hp' : ¬ Projective (E.functor.obj M) := fun hq ↦ hp ((E.map_projective_iff M).mp hq)
    rw [T.translate_of hM hI hp, Option.map_some, irreducibleMorphismQuiverVertexEquiv_of]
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
theorem map_irreducibleMorphismQuiverVertexEquiv_translate (a : IrreducibleMorphismQuiver k P) :
    (T.translate a).map (E.irreducibleMorphismQuiverVertexEquiv k h) =
      T'.translate (E.irreducibleMorphismQuiverVertexEquiv k h a) := by
  have ha := map_irreducibleMorphismQuiverVertexEquiv_translate_of E k h T T' hT hT'
    a.representative_property.1 a.representative_property.2
  rwa [of_representative] at ha

end Translation

end CategoryTheory.Equivalence
