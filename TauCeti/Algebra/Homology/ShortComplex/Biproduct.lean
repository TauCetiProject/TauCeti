/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.Basic
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Basic

/-!
# Biproducts of short complexes

In a category with zero morphisms, a family of short complexes has a componentwise
biproduct `ShortComplex.biproduct` whenever the three relevant biproducts exist.
The differentials are induced by `Limits.biproduct.map`.

## Main declarations

* `CategoryTheory.ShortComplex.biprod`: the componentwise binary direct sum of two short
  complexes.
* `CategoryTheory.ShortComplex.biproduct`: the componentwise biproduct of a family of short
  complexes.
* `biproductIsoOfIsEmpty`, `biproductIsoWhiskerEquiv`, and `biproductOptionIso`
  compare these biproducts for empty, reindexed, and `Option`-indexed families, respectively,
  using the corresponding biproduct isomorphisms in the underlying category.

## Implementation notes

`ShortComplex.biprod` is `@[expose]`d so that its objects are definitionally the corresponding
biproducts outside this file. Without that, the type of `(S₁.biprod S₂).f` could not be seen to be
`S₁.X₁ ⊞ S₂.X₁ ⟶ S₁.X₂ ⊞ S₂.X₂`, and the projection lemmas for the two maps would have to be stated
with a heterogeneous equality.
-/

public section

namespace CategoryTheory.ShortComplex

open Limits ZeroObject TauCeti

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The componentwise binary direct sum of two short complexes. -/
@[expose, simps] noncomputable def biprod (S₁ S₂ : ShortComplex C)
    [HasBinaryBiproduct S₁.X₁ S₂.X₁] [HasBinaryBiproduct S₁.X₂ S₂.X₂]
    [HasBinaryBiproduct S₁.X₃ S₂.X₃] : ShortComplex C where
  f := biprod.map S₁.f S₂.f
  g := biprod.map S₁.g S₂.g
  zero := by ext <;> simp [reassoc_of% S₁.zero, reassoc_of% S₂.zero]

section Family

variable {ι κ : Type*} (S : ι → ShortComplex C)
  [HasBiproduct (fun i ↦ (S i).X₁)] [HasBiproduct (fun i ↦ (S i).X₂)]
  [HasBiproduct (fun i ↦ (S i).X₃)]

/-- The componentwise biproduct of a family of short complexes, with differentials
given by `biproduct.map`. -/
@[simps]
noncomputable abbrev biproduct : ShortComplex C where
  X₁ := ⨁ fun i ↦ (S i).X₁
  X₂ := ⨁ fun i ↦ (S i).X₂
  X₃ := ⨁ fun i ↦ (S i).X₃
  f := biproduct.map fun i ↦ (S i).f
  g := biproduct.map fun i ↦ (S i).g
  zero := by
    apply biproduct.hom_ext
    intro i
    simp only [Category.assoc, biproduct.map_π, biproduct.map_π_assoc, ShortComplex.zero,
      comp_zero, zero_comp]

/-- For an empty index type, `biproduct` is isomorphic to the zero short complex,
presented with the identity as its second differential. -/
@[simps! hom]
noncomputable abbrev biproductIsoOfIsEmpty [IsEmpty ι] [HasZeroObject C] :
    biproduct S ≅ mk (0 : (0 : C) ⟶ (0 : C)) (𝟙 (0 : C)) (by simp) := by
  have h₁ : IsZero (⨁ fun i ↦ (S i).X₁) := isZero_biproduct_of_isEmpty _
  have h₂ : IsZero (⨁ fun i ↦ (S i).X₂) := isZero_biproduct_of_isEmpty _
  have h₃ : IsZero (⨁ fun i ↦ (S i).X₃) := isZero_biproduct_of_isEmpty _
  exact isoMk (h₁.iso (isZero_zero C)) (h₂.iso (isZero_zero C)) (h₃.iso (isZero_zero C))
    (h₁.eq_of_src _ _) (h₂.eq_of_src _ _)

/-- Reindexing a family by an equivalence gives an isomorphism of its `biproduct`s. -/
@[simps! hom]
noncomputable abbrev biproductIsoWhiskerEquiv (e : κ ≃ ι)
    [HasBiproduct (fun i ↦ (S (e i)).X₁)] [HasBiproduct (fun i ↦ (S (e i)).X₂)]
    [HasBiproduct (fun i ↦ (S (e i)).X₃)] :
    biproduct (fun i ↦ S (e i)) ≅ biproduct S := by
  refine isoMk (biproduct.whiskerEquiv (g := fun i ↦ (S i).X₁) e fun _ ↦ Iso.refl _)
    (biproduct.whiskerEquiv (g := fun i ↦ (S i).X₂) e fun _ ↦ Iso.refl _)
    (biproduct.whiskerEquiv (g := fun i ↦ (S i).X₃) e fun _ ↦ Iso.refl _) ?_ ?_
  all_goals
    apply biproduct.hom_ext'
    intro i
    simp only [biproduct.whiskerEquiv_hom,
      biproduct.ι_desc_assoc, biproduct.ι_desc, Iso.refl_inv, Category.id_comp,
      biproduct.ι_map, biproduct.ι_map_assoc]

end Family

/-- The `biproduct` over `Option ι` splits as a binary `biprod` separating the
`none` summand. -/
@[simps! hom]
noncomputable abbrev biproductOptionIso {ι : Type*} (S : Option ι → ShortComplex C)
    [HasBiproduct (fun i ↦ (S i).X₁)] [HasBiproduct (fun i ↦ (S i).X₂)]
    [HasBiproduct (fun i ↦ (S i).X₃)]
    [HasBiproduct (fun i ↦ (S (some i)).X₁)] [HasBiproduct (fun i ↦ (S (some i)).X₂)]
    [HasBiproduct (fun i ↦ (S (some i)).X₃)]
    [HasBinaryBiproduct (S none).X₁ (⨁ fun i ↦ (S (some i)).X₁)]
    [HasBinaryBiproduct (S none).X₂ (⨁ fun i ↦ (S (some i)).X₂)]
    [HasBinaryBiproduct (S none).X₃ (⨁ fun i ↦ (S (some i)).X₃)] :
    biproduct S ≅ (S none).biprod (biproduct fun i ↦ S (some i)) := by
  exact isoMk (TauCeti.biproductOptionIso fun i ↦ (S i).X₁)
    (TauCeti.biproductOptionIso fun i ↦ (S i).X₂)
    (TauCeti.biproductOptionIso fun i ↦ (S i).X₃)
    (biproductOptionIso_hom_naturality _ (fun i ↦ (S i).f)).symm
    (biproductOptionIso_hom_naturality _ (fun i ↦ (S i).g)).symm

end CategoryTheory.ShortComplex
