/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.IsSmall
public import Mathlib.CategoryTheory.Presentable.SolutionSetCondition

/-!
# The solution-set condition for a class of morphisms

`SolutionSetConditionAt W I` says that, for each map `i` of `I`, there is a small subset `W₀`
of `W` through which every commutative square from `i` to a map of `W` factors. This is Beke's
solution-set condition for classes of maps, not `CategoryTheory.SolutionSetCondition` for a
functor. It is the set-theoretic hypothesis on the weak equivalences `W` in Smith's recognition
theorem for combinatorial model categories, where `I` is a set of generating cofibrations.

If the arrow category of `C` is accessible, then every accessible, accessibly embedded class `W`
(the full subcategory of arrows in `W` is accessible, with accessible inclusion) satisfies this
condition at every class `I`.

## References

* T. Beke, *Sheafifiable homotopy model categories*, 2000, Definition 1.5, Theorem 1.7 and
  Proposition 1.15.
-/

public section

namespace CategoryTheory.MorphismProperty

universe w v u

variable {C : Type u} [Category.{v} C]

/-- For each map `i` of `I`, there is a small subset `W₀` of `W` through which every commutative
square from `i` to a map of `W` factors. -/
def SolutionSetConditionAt (W I : MorphismProperty C) : Prop :=
  ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → ∃ W₀ : MorphismProperty C, W₀.IsSmall.{w} ∧ W₀ ≤ W ∧
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      ∀ sq : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f,
        ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : W₀ f')
          (a : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f')
          (b : CategoryTheory.Arrow.mk f' ⟶ CategoryTheory.Arrow.mk f), a ≫ b = sq

/-- `W` satisfies the solution-set condition at `I` exactly when, for each map `i` of `I`, there
is a small subset `W₀` of `W` through which every commutative square from `i` to a map of `W`
factors. -/
theorem solutionSetConditionAt_iff {W I : MorphismProperty C} :
    SolutionSetConditionAt.{w} W I ↔
      ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → ∃ W₀ : MorphismProperty C, W₀.IsSmall.{w} ∧ W₀ ≤ W ∧
        ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
          ∀ sq : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f,
            ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : W₀ f')
              (a : CategoryTheory.Arrow.mk i ⟶ CategoryTheory.Arrow.mk f')
              (b : CategoryTheory.Arrow.mk f' ⟶ CategoryTheory.Arrow.mk f), a ≫ b = sq :=
  Iff.rfl

/-- If `W` satisfies the solution-set condition at `I`, then it satisfies it at every class `I'`
contained in `I`. -/
lemma SolutionSetConditionAt.anti {W I I' : MorphismProperty C}
    (h : SolutionSetConditionAt.{w} W I) (hI : I' ≤ I) : SolutionSetConditionAt.{w} W I' :=
  fun _ _ i hi ↦ h i (hI _ hi)

/-- A small class of maps satisfies the solution-set condition at every class `I`. -/
theorem solutionSetConditionAt_of_isSmall (W I : MorphismProperty C) [W.IsSmall.{w}] :
    SolutionSetConditionAt.{w} W I :=
  -- the class itself is a solution set
  fun _ _ _ _ ↦ ⟨W, inferInstance, le_rfl, fun X Y f hf sq ↦
    ⟨X, Y, f, hf, sq, 𝟙 _, Category.comp_id _⟩⟩

/-- Let `W` be a class of maps such that the arrow category of `C` and its full subcategory on the
maps of `W` are accessible, and such that the inclusion of this subcategory is an accessible
functor. Then `W` satisfies the solution-set condition at every class `I`. -/
theorem solutionSetConditionAt_of_isAccessible (W I : MorphismProperty C)
    [IsAccessibleCategory.{w} W.objectPropertyArrow.FullSubcategory]
    [IsAccessibleCategory.{w} (Arrow C)] [W.objectPropertyArrow.ι.IsAccessible.{w}] :
    SolutionSetConditionAt.{w} W I := by
  intro A B i _
  obtain ⟨ι, X, s, hs⟩ := SolutionSetCondition.of_isCardinalAccessible.{w}
    W.objectPropertyArrow.ι (CategoryTheory.Arrow.mk i)
  refine ⟨ofHoms (fun j ↦ (X j).obj.hom), inferInstance,
    (ofHoms_le_iff _ _).2 (fun j ↦ (W.objectPropertyArrow_iff _).1 (X j).property), ?_⟩
  intro X' Y' f hf sq
  let x : W.objectPropertyArrow.FullSubcategory :=
    ⟨CategoryTheory.Arrow.mk f, (W.objectPropertyArrow_iff _).2 hf⟩
  obtain ⟨j, g, h⟩ := hs x sq
  let f' := (X j).obj.hom
  let hX : (X j).obj = CategoryTheory.Arrow.mk f' := (CategoryTheory.Arrow.mk_eq _).symm
  let a := s j ≫ eqToHom hX
  let b := eqToHom hX.symm ≫ g.hom
  refine ⟨_, _, f', .mk j, a, b, ?_⟩
  simp only [ObjectProperty.ι_map, ObjectProperty.ι_obj, x] at g h
  simpa only [a, b, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp] using h

end CategoryTheory.MorphismProperty
