/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Isometries in dagger categories

An isometry in a dagger category is an arrow `w : Y ⟶ X` with `w ≫ dagger w = 𝟙 Y`. Its range
projection is `dagger w ≫ w`. This file contains the elementary calculus of finite families of
isometries with mutually orthogonal ranges, and compares the endomorphisms of the source and of the
target of an isometry.

## Main results

* `TauCeti.comp_comp_dagger_comp_of_isometry`: composing with an isometry `w` does not change
  `f ≫ dagger g`, so it preserves isometries and orthogonality of ranges.
* `TauCeti.comp_sum_dagger_comp_eq_self`: the sum of the range projections of isometries with
  orthogonal ranges absorbs each of the isometries.
* `TauCeti.injective_leftComp_comp_rightComp_of_isometry`: an isometry `w : Y ⟶ X` embeds the
  endomorphisms of `Y` into those of `X`, by `f ↦ dagger w ≫ f ≫ w`.
* `TauCeti.finrank_hom_self_lt_of_isometry_of_dagger_comp_ne_id`: the endomorphism space
  of the source of an isometry that is not onto has smaller dimension than that of its target.
-/

public section

open CategoryTheory

namespace TauCeti

variable {C : Type*} [Category* C] [DaggerCategory C] {X Y : C}

/-- Composing with an isometry `w` does not change `f ≫ dagger g`. -/
@[reassoc]
theorem comp_comp_dagger_comp_of_isometry {A B : C} {w : Y ⟶ X} (hw : w ≫ dagger w = 𝟙 Y)
    (f : A ⟶ Y) (g : B ⟶ Y) : (f ≫ w) ≫ dagger (g ≫ w) = f ≫ dagger g := by
  rw [dagger_comp, Category.assoc, reassoc_of% hw]

variable [Preadditive C]

/-- The sum of the range projections of finitely many isometries with orthogonal ranges absorbs
each of the isometries. -/
@[reassoc]
theorem comp_sum_dagger_comp_eq_self {ι : Type*} [Fintype ι] {s : ι → C} {v : ∀ i, s i ⟶ X}
    (hv : ∀ i, v i ≫ dagger (v i) = 𝟙 (s i))
    (hvo : Pairwise fun i j ↦ v i ≫ dagger (v j) = 0) (i : ι) :
    v i ≫ ∑ j, dagger (v j) ≫ v j = v i := by
  classical
  rw [Preadditive.comp_sum, Finset.sum_eq_single i, reassoc_of% hv i]
  · intro j _ hj
    rw [reassoc_of% hvo hj.symm, Limits.zero_comp]
  · simp

/-- An isometry `w : Y ⟶ X` embeds the endomorphisms of `Y` into those of `X`, by
`f ↦ dagger w ≫ f ≫ w`. -/
theorem injective_leftComp_comp_rightComp_of_isometry (R : Type*) [CommSemiring R] [Linear R C]
    {w : Y ⟶ X} (hw : w ≫ dagger w = 𝟙 Y) :
    Function.Injective (Linear.leftComp R X (dagger w) ∘ₗ Linear.rightComp R Y w) := fun f g h ↦ by
  simpa [reassoc_of% hw, hw] using congrArg (fun k ↦ w ≫ k ≫ dagger w) h

/-- The endomorphism space of the source of an isometry that is not onto has smaller dimension
than that of its target. -/
theorem finrank_hom_self_lt_of_isometry_of_dagger_comp_ne_id (k : Type*) [Field k] [Linear k C]
    [FiniteDimensional k (X ⟶ X)] {w : Y ⟶ X} (hw : w ≫ dagger w = 𝟙 Y)
    (hne : dagger w ≫ w ≠ 𝟙 X) : Module.finrank k (Y ⟶ Y) < Module.finrank k (X ⟶ X) := by
  rw [← LinearMap.finrank_range_of_inj (injective_leftComp_comp_rightComp_of_isometry k hw)]
  refine Submodule.finrank_lt fun htop ↦ hne ?_
  obtain ⟨f, hf⟩ : 𝟙 X ∈ (Linear.leftComp k X (dagger w) ∘ₗ Linear.rightComp k Y w).range :=
    htop ▸ Submodule.mem_top
  simp only [LinearMap.comp_apply, Linear.rightComp_apply, Linear.leftComp_apply] at hf
  -- The range projection acts as the identity on `dagger w ≫ f ≫ w`, which is the identity.
  calc dagger w ≫ w = (dagger w ≫ f ≫ w) ≫ dagger w ≫ w := by rw [hf, Category.id_comp]
    _ = 𝟙 X := by rw [Category.assoc, Category.assoc, reassoc_of% hw, hf]

end TauCeti
