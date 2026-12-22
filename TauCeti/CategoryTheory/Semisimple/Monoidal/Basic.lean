/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Semisimple.Basic

/-!
# Simple constituents of tensor products

A simple constituent of a semisimple object `Y` is a simple object with a nonzero morphism to `Y`.
In a monoidal category, this file relates the simple constituents of a tensor product `X ⊗ Y` to
those of a semisimple factor.

## Main results

* `TauCeti.comp_whiskerRight_ne_zero` and `TauCeti.comp_whiskerLeft_ne_zero`: a nonzero morphism
  into `X ⊗ Y` stays nonzero after whiskering a nonzero morphism from a simple factor to a
  semisimple object onto it.
* `TauCeti.exists_simple_of_nonzero_to_tensor_left` and
  `TauCeti.exists_simple_of_nonzero_to_tensor_right`: a nonzero morphism into `X ⊗ Y` gives a
  nonzero morphism into `W ⊗ Y` (resp. `X ⊗ W`) for a simple constituent `W` of the semisimple
  factor `X` (resp. `Y`).
-/

public section

noncomputable section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

section Kernels

variable [HasKernels C]

/-- A nonzero morphism into `X ⊗ Y`, with `X` simple, stays nonzero after whiskering a nonzero
morphism from `X` to a semisimple object onto it. -/
theorem comp_whiskerRight_ne_zero {U X X' Y : C} [Simple X] (hX' : IsSemisimpleObject X')
    {f : U ⟶ X ⊗ Y} (hf : f ≠ 0) {g : X ⟶ X'} (hg : g ≠ 0) : f ≫ g ▷ Y ≠ 0 := fun h ↦ by
  have := isSplitMono_of_nonzero_from_simple hX' hg
  exact hf (by simpa [← comp_whiskerRight] using h =≫ retraction g ▷ Y)

/-- A nonzero morphism into `X ⊗ Y`, with `Y` simple, stays nonzero after whiskering a nonzero
morphism from `Y` to a semisimple object onto it. -/
theorem comp_whiskerLeft_ne_zero {U X Y Y' : C} [Simple Y] (hY' : IsSemisimpleObject Y')
    {f : U ⟶ X ⊗ Y} (hf : f ≠ 0) {g : Y ⟶ Y'} (hg : g ≠ 0) : f ≫ X ◁ g ≠ 0 := fun h ↦ by
  have := isSplitMono_of_nonzero_from_simple hY' hg
  exact hf (by simpa [← whiskerLeft_comp] using h =≫ X ◁ retraction g)

end Kernels

variable [MonoidalPreadditive C]

/-- A nonzero morphism into `X ⊗ Y`, with `X` semisimple, gives a nonzero morphism into `W ⊗ Y`
for some simple constituent `W` of `X`: a summand of a decomposition of `X` into simple objects. -/
theorem exists_simple_of_nonzero_to_tensor_left {U X Y : C} (hX : IsSemisimpleObject X)
    {f : U ⟶ X ⊗ Y} (hf : f ≠ 0) :
    ∃ (W : C) (_ : Simple W) (g : U ⟶ W ⊗ Y) (j : W ⟶ X), g ≠ 0 ∧ j ≠ 0 := by
  obtain ⟨ι, _, a, ha, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp hX
  obtain ⟨i, hi⟩ : ∃ i, f ≫ (e.hom ≫ biproduct.π a i) ▷ Y ≠ 0 := by
    by_contra! h
    -- `f` is the sum of its composites through the objects `a i ⊗ Y`.
    refine hf ?_
    rw [← Category.comp_id f, ← id_whiskerRight, ← sum_comp_eq_id_of_iso_biproduct e,
      sum_whiskerRight, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [comp_whiskerRight, reassoc_of% h i, zero_comp]
  exact ⟨a i, ha i, _, biproduct.ι a i ≫ e.inv, hi,
    fun h ↦ Simple.not_isZero (a i) (.of_mono_eq_zero _ h)⟩

/-- A nonzero morphism into `X ⊗ Y`, with `Y` semisimple, gives a nonzero morphism into `X ⊗ W`
for some simple constituent `W` of `Y`: a summand of a decomposition of `Y` into simple objects. -/
theorem exists_simple_of_nonzero_to_tensor_right {U X Y : C} (hY : IsSemisimpleObject Y)
    {f : U ⟶ X ⊗ Y} (hf : f ≠ 0) :
    ∃ (W : C) (_ : Simple W) (g : U ⟶ X ⊗ W) (j : W ⟶ Y), g ≠ 0 ∧ j ≠ 0 := by
  obtain ⟨ι, _, a, ha, _, ⟨e⟩⟩ := IsSemisimpleObject.iff_exists_biproduct_simples.mp hY
  obtain ⟨i, hi⟩ : ∃ i, f ≫ X ◁ (e.hom ≫ biproduct.π a i) ≠ 0 := by
    by_contra! h
    -- `f` is the sum of its composites through the objects `X ⊗ a i`.
    refine hf ?_
    rw [← Category.comp_id f, ← whiskerLeft_id, ← sum_comp_eq_id_of_iso_biproduct e,
      whiskerLeft_sum, Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [whiskerLeft_comp, reassoc_of% h i, zero_comp]
  exact ⟨a i, ha i, _, biproduct.ι a i ≫ e.inv, hi,
    fun h ↦ Simple.not_isZero (a i) (.of_mono_eq_zero _ h)⟩

end TauCeti
