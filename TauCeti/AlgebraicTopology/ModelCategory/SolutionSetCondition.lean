/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.IsSmall
public import Mathlib.CategoryTheory.Presentable.SolutionSetCondition

/-!
# The solution-set condition for a class of morphisms

`SolutionSetConditionAt W I` says that, for each map `i` of `I`, there is a small subset `W₀`
of `W` through which every commutative square from `i` to a map of `W` factors. This is Beke's
solution-set condition for classes of maps, not `CategoryTheory.SolutionSetCondition` for a
functor.

Accessible, accessibly embedded classes satisfy this condition at every class `I`, by applying
Mathlib's solution-set condition for accessible functors to the inclusion of the full
subcategory of arrows whose underlying map belongs to `W`.

## References

* T. Beke, *Sheafifiable homotopy model categories*, 2000, Definition 1.5 and Proposition 1.15.
-/

public section

namespace CategoryTheory.MorphismProperty

universe w v u

variable {C : Type u} [Category.{v} C]

/-- For each map `i` of `I`, there is a small subset `W₀` of `W` through which every commutative
square from `i` to a map of `W` factors. -/
@[expose]
def SolutionSetConditionAt (W I : MorphismProperty C) : Prop :=
  ∀ ⦃A B : C⦄ (i : A ⟶ B), I i → ∃ W₀ : MorphismProperty C, W₀.IsSmall.{w} ∧ W₀ ≤ W ∧
    ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f →
      ∀ sq : Arrow.mk i ⟶ Arrow.mk f,
        ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : W₀ f')
          (a : Arrow.mk i ⟶ Arrow.mk f')
          (b : Arrow.mk f' ⟶ Arrow.mk f), a ≫ b = sq

namespace SolutionSetConditionAt

variable {W I I' : MorphismProperty C}

/-- If `W` satisfies the solution-set condition at `I`, then it satisfies it at every class `I'`
contained in `I`. -/
lemma anti (h : SolutionSetConditionAt.{w} W I) (hI : I' ≤ I) :
    SolutionSetConditionAt.{w} W I' := by
  intro A B i hi
  obtain ⟨W₀, hsmall, hle, hfac⟩ := h i (hI _ hi)
  exact ⟨W₀, hsmall, hle, hfac⟩

end SolutionSetConditionAt

/-- A small class of maps satisfies the solution-set condition at every class `I`, with the class
itself as each solution set. -/
theorem solutionSetConditionAt_of_isSmall (W I : MorphismProperty C) [W.IsSmall.{w}] :
    SolutionSetConditionAt.{w} W I := by
  intro A B i _
  refine ⟨W, inferInstance, le_refl _, ?_⟩
  intro X Y f hf sq
  exact ⟨X, Y, f, hf, sq, 𝟙 _, Category.comp_id _⟩

/-- Let `W` be a class of maps such that the arrow category of `C` and its full subcategory on the
maps of `W` are accessible, and such that the inclusion of this subcategory is an accessible
functor. Then `W` satisfies the solution-set condition at every class `I`. -/
theorem solutionSetConditionAt_of_isAccessible (W I : MorphismProperty C)
    [IsAccessibleCategory.{w}
      (ObjectProperty.FullSubcategory (fun f : Arrow C ↦ W f.hom))]
    [IsAccessibleCategory.{w} (Arrow C)]
    [(ObjectProperty.ι (fun f : Arrow C ↦ W f.hom)).IsAccessible.{w}] :
    SolutionSetConditionAt.{w} W I := by
  intro A B i _
  obtain ⟨ι, X, s, hs⟩ := SolutionSetCondition.of_isCardinalAccessible.{w}
    (ObjectProperty.ι (fun f : Arrow C ↦ W f.hom)) (Arrow.mk i)
  refine ⟨ofHoms (fun j ↦ (X j).obj.hom), inferInstance,
    (ofHoms_le_iff _ _).2 (fun j ↦ (X j).property), ?_⟩
  intro X' Y' f hf sq
  let x : ObjectProperty.FullSubcategory (fun f : Arrow C ↦ W f.hom) := ⟨Arrow.mk f, hf⟩
  obtain ⟨j, g, h⟩ := hs x sq
  let f' := (X j).obj.hom
  let hX : (X j).obj = Arrow.mk f' := (Arrow.mk_eq _).symm
  let a := s j ≫ eqToHom hX
  let b := eqToHom hX.symm ≫ g.hom
  refine ⟨_, _, f', .mk j, a, b, ?_⟩
  simp only [ObjectProperty.ι_map, ObjectProperty.ι_obj, x] at g h
  simpa only [a, b, Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
    Category.id_comp] using h

end CategoryTheory.MorphismProperty
