/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Representable

/-!
# Relative representability on a class of test objects

For a functor `F : C ⥤ D`, the property `P.relativeOnTests F T` tests a morphism in `D`
along maps from `F.obj a` for objects `a` satisfying `T`. Each test asks for a represented
pullback whose projection in `C` satisfies `P`. This property is stable under base change.

* `relativeOnTests_comp` gives closure under composition if `P` is stable under composition
  and the source of each `P`-morphism into a test object is a test object.
* `relativeOnTests_top` identifies the property for all tests with `P.relative F` when `F`
  is full and faithful and `P` respects isomorphisms.

## References

* Peter Scholze, *Étale cohomology of diamonds*, arXiv:1709.07343v4, §10, for the use of
  strictly totally disconnected test spaces.
* Mathlib's `MorphismProperty.relative`, `relative.of_exists` and
  `Functor.relativelyRepresentable.isStableUnderBaseChange`.
* Drafted with OpenAI Codex.
-/

public section

namespace CategoryTheory.MorphismProperty

variable {C D : Type*} [Category* C] [Category* D]

/-- A map `f : X ⟶ Y` passes the tests if for every `a` satisfying `T` and every
`g : F.obj a ⟶ Y`, there is a pullback of `f` along `g` with vertex `F.obj b` and
projection `F.map u` for some `u : b ⟶ a` satisfying `P`. -/
def relativeOnTests (P : MorphismProperty C) (F : C ⥤ D) (T : ObjectProperty C) :
    MorphismProperty D :=
  fun X Y f ↦ ∀ ⦃a : C⦄, T a → ∀ g : F.obj a ⟶ Y,
    ∃ (b : C) (fst : F.obj b ⟶ X) (u : b ⟶ a), IsPullback fst (F.map u) f g ∧ P u

variable {P : MorphismProperty C} {F : C ⥤ D} {T : ObjectProperty C} {X Y Z : D}

/-- The represented pullback criterion for `relativeOnTests`. -/
lemma relativeOnTests_iff {f : X ⟶ Y} :
    P.relativeOnTests F T f ↔ ∀ ⦃a : C⦄, T a → ∀ g : F.obj a ⟶ Y,
      ∃ (b : C) (fst : F.obj b ⟶ X) (u : b ⟶ a), IsPullback fst (F.map u) f g ∧ P u :=
  Iff.rfl

/-- The selected tests are stable under arbitrary base change in `D`. -/
instance relativeOnTests_isStableUnderBaseChange :
    (P.relativeOnTests F T).IsStableUnderBaseChange where
  of_isPullback {X Y Y' S f g f' g'} sq hf := by
    refine relativeOnTests_iff.mpr fun _ ha g ↦ ?_
    obtain ⟨b, fst, u, pb, hu⟩ := relativeOnTests_iff.mp hf ha (g ≫ f)
    exact ⟨b, _, u, pb.of_right' sq, hu⟩

/-- If `P` is stable under composition and the source of every `P`-morphism into a test
object is a test object, two composable maps passing the tests have a composite passing them. -/
lemma relativeOnTests_comp [P.IsStableUnderComposition]
    (hT : ∀ ⦃a b : C⦄ (u : b ⟶ a), T a → P u → T b)
    {f : X ⟶ Y} {g : Y ⟶ Z} (hf : P.relativeOnTests F T f) (hg : P.relativeOnTests F T g) :
    P.relativeOnTests F T (f ≫ g) := by
  refine relativeOnTests_iff.mpr fun _ ha k ↦ ?_
  obtain ⟨b, fst, u, pb, hu⟩ := relativeOnTests_iff.mp hg ha k
  obtain ⟨c, fst', v, pb', hv⟩ := relativeOnTests_iff.mp hf (hT u ha hu) fst
  refine ⟨c, fst', v ≫ u, ?_, P.comp_mem v u hv hu⟩
  rw [Functor.map_comp]
  exact pb'.paste_vert pb

/-- Testing all objects gives `P.relative F` if `F` is full and faithful and `P` respects
isomorphisms. -/
@[simp]
lemma relativeOnTests_top (P : MorphismProperty C) (F : C ⥤ D)
    [F.Full] [F.Faithful] [P.RespectsIso] : P.relativeOnTests F ⊤ = P.relative F := by
  ext X Y f
  constructor
  · intro hf
    apply relative.of_exists
    intro a g
    obtain ⟨b, fst, u, pb, hu⟩ := (relativeOnTests_iff.mp hf) (a := a) trivial g
    exact ⟨b, fst, u, pb, hu⟩
  · intro hf
    refine relativeOnTests_iff.mpr fun _ _ g ↦ ?_
    exact ⟨hf.rep.pullback g, hf.rep.fst g, hf.rep.snd g, hf.rep.isPullback g, hf.property_snd g⟩

end CategoryTheory.MorphismProperty
