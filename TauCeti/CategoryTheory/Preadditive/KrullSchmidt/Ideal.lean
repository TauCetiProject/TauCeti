/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.KrullSchmidt.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Basic

/-!
# Ideals of a Krull-Schmidt category

In a Krull-Schmidt category every object `X` is isomorphic to a finite biproduct `⨁ P` of objects
with local endomorphism rings, so every morphism `f : X ⟶ Y` is the sum over the summands of the
composites `(e.hom ≫ π_i) ≫ (ι_i ≫ e.inv ≫ f)`, where `e : X ≅ ⨁ P`. A two-sided ideal contains
`f` as soon as it contains each `ι_i ≫ e.inv ≫ f`, a morphism out of an object with a local
endomorphism ring. Consequently an ideal of a Krull-Schmidt category is determined by its
morphisms out of such objects.

## Main results

* `TauCeti.MorphismIdeal.le_of_isKrullSchmidt`: in a Krull-Schmidt category, an ideal is contained
  in another as soon as this holds for the morphisms out of objects with local endomorphism rings.
* `TauCeti.MorphismIdeal.ext_of_isKrullSchmidt`: two ideals of a Krull-Schmidt category with the
  same morphisms out of objects with local endomorphism rings are equal.
-/

public section

universe v u

namespace TauCeti.MorphismIdeal

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [IsKrullSchmidt C]

/-- In a Krull-Schmidt category, an ideal `I` is contained in an ideal `J` as soon as every
morphism of `I` out of an object with a local endomorphism ring lies in `J`. -/
theorem le_of_isKrullSchmidt {I J : MorphismIdeal C}
    (h : ∀ ⦃X Y : C⦄, IsLocalRing (End X) → ∀ f : X ⟶ Y, f ∈ I.hom X Y → f ∈ J.hom X Y) :
    I ≤ J := by
  refine le_def.mpr fun X Y f hf ↦ ?_
  obtain ⟨n, P, hP, ⟨e⟩⟩ := IsKrullSchmidt.exists_iso_biproduct X
  have hf' : f = ∑ i, (e.hom ≫ biproduct.π P i) ≫ biproduct.ι P i ≫ e.inv ≫ f :=
    calc f = e.hom ≫ (∑ i, biproduct.π P i ≫ biproduct.ι P i) ≫ e.inv ≫ f := by simp
      _ = _ := by simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
  rw [hf']
  exact AddSubgroup.sum_mem _ fun i _ ↦
    J.comp_mem_left _ (h (hP i) _ (I.comp_mem_left _ (I.comp_mem_left _ hf)))

/-- Two ideals of a Krull-Schmidt category with the same morphisms out of objects with local
endomorphism rings are equal. -/
theorem ext_of_isKrullSchmidt {I J : MorphismIdeal C}
    (h : ∀ ⦃X Y : C⦄, IsLocalRing (End X) → ∀ f : X ⟶ Y, f ∈ I.hom X Y ↔ f ∈ J.hom X Y) :
    I = J :=
  le_antisymm (le_of_isKrullSchmidt fun _ _ hX f ↦ (h hX f).mp)
    (le_of_isKrullSchmidt fun _ _ hX f ↦ (h hX f).mpr)

end TauCeti.MorphismIdeal
