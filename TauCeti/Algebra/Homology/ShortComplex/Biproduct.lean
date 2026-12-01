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
* `CategoryTheory.ShortComplex.biproductIsoOfIsEmpty`,
  `CategoryTheory.ShortComplex.biproductIsoWhiskerEquiv`, and
  `CategoryTheory.ShortComplex.biproductOptionIso`
  compare these biproducts for empty, reindexed, and `Option`-indexed families, respectively,
  using the corresponding biproduct isomorphisms in the underlying category.

## Implementation notes

`ShortComplex.biprod` and `ShortComplex.biproduct` are exposed so their components are
definitionally the corresponding biproduct objects outside this module. This lets the
differential projection lemmas state ordinary equalities, and the comparison isomorphisms
use isomorphisms of the underlying biproduct objects directly.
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

variable {ι : Type*} (S : ι → ShortComplex C)
  [HasBiproduct (fun i ↦ (S i).X₁)] [HasBiproduct (fun i ↦ (S i).X₂)]
  [HasBiproduct (fun i ↦ (S i).X₃)]

-- Callers of `biproduct_f` and `biproduct_g` need the component objects to be definitionally equal
-- to the underlying biproducts to compose these differentials with `Limits.biproduct.π`.
/-- The componentwise biproduct of a family of short complexes, with differentials
given by `Limits.biproduct.map`. -/
@[expose, simps] noncomputable def biproduct : ShortComplex C where
  X₁ := ⨁ fun i ↦ (S i).X₁
  X₂ := ⨁ fun i ↦ (S i).X₂
  X₃ := ⨁ fun i ↦ (S i).X₃
  f := biproduct.map fun i ↦ (S i).f
  g := biproduct.map fun i ↦ (S i).g
  zero := by
    apply biproduct.hom_ext
    intro i
    simp only [Category.assoc, Limits.biproduct.map_π, Limits.biproduct.map_π_assoc,
      ShortComplex.zero, comp_zero, zero_comp]

/-- For an empty index type, `biproduct` is isomorphic to the zero short complex,
presented with the identity as its second differential. -/
noncomputable def biproductIsoOfIsEmpty [IsEmpty ι] [HasZeroObject C] :
    biproduct S ≅ mk (0 : (0 : C) ⟶ (0 : C)) (𝟙 (0 : C)) (by simp) :=
  let h₁ : IsZero (⨁ fun i ↦ (S i).X₁) := isZero_biproduct_of_isEmpty _
  let h₂ : IsZero (⨁ fun i ↦ (S i).X₂) := isZero_biproduct_of_isEmpty _
  let h₃ : IsZero (⨁ fun i ↦ (S i).X₃) := isZero_biproduct_of_isEmpty _
  isoMk (h₁.iso (isZero_zero C)) (h₂.iso (isZero_zero C)) (h₃.iso (isZero_zero C))
    (h₁.eq_of_src _ _) (h₂.eq_of_src _ _)

/-- The forward map of the empty-biproduct comparison is zero. -/
@[simp] theorem biproductIsoOfIsEmpty_hom [IsEmpty ι] [HasZeroObject C] :
    (biproductIsoOfIsEmpty S).hom = 0 := by ext

/-- The inverse map of the empty-biproduct comparison is zero. -/
@[simp] theorem biproductIsoOfIsEmpty_inv [IsEmpty ι] [HasZeroObject C] :
    (biproductIsoOfIsEmpty S).inv = 0 := by ext

variable {κ : Type*} (e : κ ≃ ι)
  [HasBiproduct (fun i ↦ (S (e i)).X₁)] [HasBiproduct (fun i ↦ (S (e i)).X₂)]
  [HasBiproduct (fun i ↦ (S (e i)).X₃)]

/-- Reindexing a family by an equivalence gives an isomorphism of its `biproduct`s. -/
noncomputable def biproductIsoWhiskerEquiv : biproduct (fun i ↦ S (e i)) ≅ biproduct S :=
  let naturality {X Y : ι → C} [HasBiproduct X] [HasBiproduct Y]
      [HasBiproduct (fun i ↦ X (e i))] [HasBiproduct (fun i ↦ Y (e i))]
      (p : ∀ i, X i ⟶ Y i) :
      (biproduct.whiskerEquiv e fun _ ↦ Iso.refl _).hom ≫ biproduct.map p =
        biproduct.map (fun i ↦ p (e i)) ≫ (biproduct.whiskerEquiv e fun _ ↦ Iso.refl _).hom := by
    apply biproduct.hom_ext'
    intro i
    simp only [Limits.biproduct.whiskerEquiv_hom, Limits.biproduct.ι_desc_assoc,
      Limits.biproduct.ι_desc, Iso.refl_inv, Category.id_comp, Limits.biproduct.ι_map,
      Limits.biproduct.ι_map_assoc]
  isoMk (biproduct.whiskerEquiv (g := fun i ↦ (S i).X₁) e fun _ ↦ Iso.refl _)
    (biproduct.whiskerEquiv (g := fun i ↦ (S i).X₂) e fun _ ↦ Iso.refl _)
    (biproduct.whiskerEquiv (g := fun i ↦ (S i).X₃) e fun _ ↦ Iso.refl _)
    (naturality fun i ↦ (S i).f) (naturality fun i ↦ (S i).g)


/-- The forward components of the reindexing comparison. -/
@[simp] theorem biproductIsoWhiskerEquiv_hom_components :
    (biproductIsoWhiskerEquiv S e).hom.τ₁ =
      (Limits.biproduct.whiskerEquiv (g := fun j ↦ (S j).X₁) e fun _ ↦ Iso.refl _).hom ∧
    (biproductIsoWhiskerEquiv S e).hom.τ₂ =
      (Limits.biproduct.whiskerEquiv (g := fun j ↦ (S j).X₂) e fun _ ↦ Iso.refl _).hom ∧
    (biproductIsoWhiskerEquiv S e).hom.τ₃ =
      (Limits.biproduct.whiskerEquiv (g := fun j ↦ (S j).X₃) e fun _ ↦ Iso.refl _).hom := by
  rw [biproductIsoWhiskerEquiv]
  exact ⟨rfl, rfl, rfl⟩

/-- The inverse components of the reindexing comparison. -/
@[simp] theorem biproductIsoWhiskerEquiv_inv_components :
    (biproductIsoWhiskerEquiv S e).inv.τ₁ =
      (Limits.biproduct.whiskerEquiv (g := fun j ↦ (S j).X₁) e fun _ ↦ Iso.refl _).inv ∧
    (biproductIsoWhiskerEquiv S e).inv.τ₂ =
      (Limits.biproduct.whiskerEquiv (g := fun j ↦ (S j).X₂) e fun _ ↦ Iso.refl _).inv ∧
    (biproductIsoWhiskerEquiv S e).inv.τ₃ =
      (Limits.biproduct.whiskerEquiv (g := fun j ↦ (S j).X₃) e fun _ ↦ Iso.refl _).inv := by
  rw [biproductIsoWhiskerEquiv]
  exact ⟨rfl, rfl, rfl⟩

end Family

section Option

variable {ι : Type*} (S : Option ι → ShortComplex C)
    [HasBiproduct (fun i ↦ (S i).X₁)] [HasBiproduct (fun i ↦ (S i).X₂)]
    [HasBiproduct (fun i ↦ (S i).X₃)]
    [HasBiproduct (fun i ↦ (S (some i)).X₁)] [HasBiproduct (fun i ↦ (S (some i)).X₂)]
    [HasBiproduct (fun i ↦ (S (some i)).X₃)]
    [b₁ : HasBinaryBiproduct (S none).X₁ (⨁ fun i ↦ (S (some i)).X₁)]
    [b₂ : HasBinaryBiproduct (S none).X₂ (⨁ fun i ↦ (S (some i)).X₂)]
    [b₃ : HasBinaryBiproduct (S none).X₃ (⨁ fun i ↦ (S (some i)).X₃)]

/-- The `biproduct` over `Option ι` splits as a binary `biprod` separating the
`none` summand. -/
noncomputable def biproductOptionIso :
    biproduct S ≅ @biprod _ _ _ (S none) (biproduct fun i ↦ S (some i)) b₁ b₂ b₃ :=
  isoMk (TauCeti.biproductOptionIso fun i ↦ (S i).X₁)
    (TauCeti.biproductOptionIso fun i ↦ (S i).X₂)
    (TauCeti.biproductOptionIso fun i ↦ (S i).X₃)
    (biproductOptionIso_hom_naturality _ (fun i ↦ (S i).f)).symm
    (biproductOptionIso_hom_naturality _ (fun i ↦ (S i).g)).symm

/-- The forward components of the `Option` splitting comparison. -/
@[simp] theorem biproductOptionIso_hom_components :
    (biproductOptionIso S).hom.τ₁ = (TauCeti.biproductOptionIso fun j ↦ (S j).X₁).hom ∧
    (biproductOptionIso S).hom.τ₂ = (TauCeti.biproductOptionIso fun j ↦ (S j).X₂).hom ∧
    (biproductOptionIso S).hom.τ₃ = (TauCeti.biproductOptionIso fun j ↦ (S j).X₃).hom := by
  rw [biproductOptionIso]
  exact ⟨rfl, rfl, rfl⟩

/-- The inverse components of the `Option` splitting comparison. -/
@[simp] theorem biproductOptionIso_inv_components :
    (biproductOptionIso S).inv.τ₁ = (TauCeti.biproductOptionIso fun j ↦ (S j).X₁).inv ∧
    (biproductOptionIso S).inv.τ₂ = (TauCeti.biproductOptionIso fun j ↦ (S j).X₂).inv ∧
    (biproductOptionIso S).inv.τ₃ = (TauCeti.biproductOptionIso fun j ↦ (S j).X₃).inv := by
  rw [biproductOptionIso]
  exact ⟨rfl, rfl, rfl⟩

end Option

end CategoryTheory.ShortComplex
