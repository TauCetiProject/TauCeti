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
# Auslander–Reiten translation along an equivalence of categories

Let `E : C ≌ D` be an equivalence of preadditive categories with binary biproducts, and let `P`
and `P'` be properties of the objects of `C` and `D` that `E` identifies: an object `M` of `C`
satisfies `P` exactly when `E M` satisfies `P'`, and `P'` is closed under isomorphisms. Then `E`
identifies the vertices of the quivers of irreducible morphisms
`TauCeti.IrreducibleMorphismQuiver k P` and `TauCeti.IrreducibleMorphismQuiver k P'`
(`CategoryTheory.Equivalence.irreducibleMorphismQuiverVertexEquiv`), and for a `k`-linear
equivalence over a division ring `k` it preserves the cardinalities of the arrow sets.

This file adds the compatibility with Auslander–Reiten translation. Suppose `D` is balanced and
two translations on `P` and `P'` are both realized by almost-split sequences. Then the vertex
correspondence commutes with the partial translations, because `E` preserves almost-split
sequences (`CategoryTheory.ShortComplex.isAlmostSplit_map_iff`) and the left-hand end of an
almost-split sequence is determined by its right-hand end
(`CategoryTheory.ShortComplex.IsAlmostSplit.nonempty_iso_X₁`).

## Main results

* `CategoryTheory.Equivalence.map_irreducibleMorphismQuiverVertexEquiv_translate`: for a balanced
  target category, the vertex correspondence commutes with Auslander–Reiten translations realized
  by almost-split sequences.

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
/-- **An equivalence commutes with Auslander–Reiten translation.** Suppose `D` is balanced, `P'`
is closed under isomorphisms, `E` identifies the object properties `P` and `P'`, and translations
`T` on `P` and `T'` on `P'` are realized by almost-split sequences: every non-projective
indecomposable object satisfying the property is the right-hand end of an almost-split sequence
whose left-hand end is its translate. Then the vertex correspondence of `E` carries the partial
translation of `T` to that of `T'`. -/
theorem map_irreducibleMorphismQuiverVertexEquiv_translate (a : IrreducibleMorphismQuiver k P) :
    (T.translate a).map (E.irreducibleMorphismQuiverVertexEquiv k h) =
      T'.translate (E.irreducibleMorphismQuiverVertexEquiv k h a) := by
  have ha := map_irreducibleMorphismQuiverVertexEquiv_translate_of E k h T T' hT hT'
    a.representative_property.1 a.representative_property.2
  rwa [of_representative] at ha

end Translation

end CategoryTheory.Equivalence
