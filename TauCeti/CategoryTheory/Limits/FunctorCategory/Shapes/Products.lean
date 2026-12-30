/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Finite.Basic

/-!
# Naturality of the evaluation of products and coproducts of functors

Mathlib's `CategoryTheory.Limits.piObjIso F d` identifies the value at `d` of a product of
functors `F j : D ⥤ C` with the product of their values at `d`. This file records that the
isomorphism is natural in `d`: under it, the value of the product on a morphism `g : d ⟶ d'` is the
product of the morphisms `(F j).map g` (`CategoryTheory.Limits.piObjIso_hom_naturality`). For
presheaves this says that the restriction maps of a product are the products of the restriction
maps.

For functors `F i : D ⥤ C` indexed by `I`, with `I`-indexed products in `C`,
`TauCeti.diagonalPiIso` identifies the restriction of the exterior product
`Functor.pi F ⋙ Limits.Pi.functor I` to the diagonal with the product of the functors.
`TauCeti.map_comp_piObjIso_inv_comp_π` computes the projection to one factor after
a morphism of tuples with constant target.

Dually, `CategoryTheory.Limits.sigmaObjIso_hom_naturality` says that under `sigmaObjIso F d` the
value of a coproduct of functors on `g` is the coproduct of the morphisms `(F j).map g`. For
persistence modules this says that the structure maps of a direct sum are the direct sums of the
structure maps.

In a preadditive target category, `Sigma.exists_lift_of_finite_support` constructs a map to a
coproduct of functors from a family of maps with pointwise finite support.
-/

public section

universe w

namespace CategoryTheory.Limits

/-- Under `piObjIso`, the value of a product of functors on a morphism is the product of their
values on it. -/
@[reassoc]
theorem piObjIso_hom_naturality {C D : Type*} [Category* C] [Category* D] {J : Type w}
    [HasLimitsOfShape (Discrete J) C] (F : J → D ⥤ C) {d d' : D} (g : d ⟶ d') :
    (∏ᶜ F).map g ≫ (piObjIso F d').hom =
      (piObjIso F d).hom ≫ Limits.Pi.map fun j ↦ (F j).map g := by
  ext j
  simp [piObjIso_hom_comp_π]

/-- Under `sigmaObjIso`, the value of a coproduct of functors on a morphism is the coproduct of
their values on it. -/
@[reassoc]
theorem sigmaObjIso_hom_naturality {C D : Type*} [Category* C] [Category* D] {J : Type w}
    [HasColimitsOfShape (Discrete J) C] (F : J → D ⥤ C) {d d' : D} (g : d ⟶ d') :
    (∐ F).map g ≫ (sigmaObjIso F d').hom =
      (sigmaObjIso F d).hom ≫ Limits.Sigma.map fun j ↦ (F j).map g := by
  rw [← Iso.inv_comp_eq]
  ext j
  simp [← NatTrans.naturality_assoc]

/-- A family of natural transformations with pointwise finite support lifts to a map into
the coproduct. The finite set of contributing indices may vary with the object. -/
theorem Sigma.exists_lift_of_finite_support {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] {ι : Type*} [DecidableEq ι] (F : ι → D ⥤ C) [HasCoproduct F]
    {X : D ⥤ C} (p : ∀ i, X ⟶ F i) (hp : ∀ c, {i | (p i).app c ≠ 0}.Finite) :
    ∃ q : X ⟶ ∐ F, ∀ i, q ≫ Sigma.π F i = p i := by
  classical
  let s (c : D) := (hp c).toFinset
  let q (t : Finset ι) := ∑ i ∈ t, p i ≫ Sigma.ι F i
  have stable (c : D) (t : Finset ι) (ht : s c ⊆ t) : (q (s c)).app c = (q t).app c := by
    simp only [q, NatTrans.app_sum]
    refine Finset.sum_subset ht fun i _ hi ↦ ?_
    have hz : (p i).app c = 0 := by simpa [s] using hi
    simp [hz]
  refine ⟨{ app c := (q (s c)).app c, naturality := ?_ }, ?_⟩
  · intro a b f
    rw [stable a _ (Finset.subset_union_left (s₂ := s b)),
      stable b _ (Finset.subset_union_right (s₁ := s a))]
    exact (q _).naturality f
  intro i
  apply NatTrans.ext
  funext c
  rw [NatTrans.comp_app]
  dsimp only
  rw [stable c _ (Finset.subset_insert i _), ← NatTrans.comp_app]
  simp only [q, Preadditive.sum_comp, Category.assoc]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_insert_self _ _)]
  · simp
  · intro j _ hj
    simp [Sigma.ι_π_of_ne F hj]

end CategoryTheory.Limits

open CategoryTheory Limits

namespace TauCeti

variable {I : Type w} {C : Type*} {D : Type*} [Category* C] [Category* D] [HasProductsOfShape I C]

/-- For a family of functors with common source and target, restriction of their exterior
product to the diagonal gives their product when the target has products of this shape. -/
noncomputable def diagonalPiIso (F : I → D ⥤ C) :
    Functor.pi' (fun _ : I ↦ 𝟭 D) ⋙ Functor.pi F ⋙ Limits.Pi.functor I ≅ ∏ᶜ F := by
  refine Iso.symm (NatIso.ofComponents (piObjIso F) ?_)
  intro d d' g
  -- The diagonal repeats g in every coordinate, so its image is the product of the maps.
  exact piObjIso_hom_naturality F g

/-- At `d` the comparison assembles the values of the functors into the product value. -/
@[simp]
lemma diagonalPiIso_hom_app (F : I → D ⥤ C) (d : D) :
    (diagonalPiIso F).hom.app d = (piObjIso F d).inv := by
  rw [diagonalPiIso, Iso.symm_hom, ← Iso.app_inv]
  -- The diagonal at d unfolds to the pointwise product only at higher transparency.
  erw [NatIso.ofComponents.app]

/-- At `d` the inverse comparison evaluates the product in each factor. -/
@[simp]
lemma diagonalPiIso_inv_app (F : I → D ⥤ C) (d : D) :
    (diagonalPiIso F).inv.app d = (piObjIso F d).hom := by
  rw [diagonalPiIso, Iso.symm_inv, ← Iso.app_hom]
  -- The diagonal at d unfolds to the pointwise product only at higher transparency.
  erw [NatIso.ofComponents.app]

/-- Projection after the comparison recovers the corresponding pointwise projection. -/
@[reassoc (attr := simp↓)]
lemma diagonalPiIso_hom_app_comp_π (F : I → D ⥤ C) (d : D) (j : I) :
    (diagonalPiIso F).hom.app d ≫ (Limits.Pi.π F j).app d =
      Limits.Pi.π (fun k ↦ (F k).obj d) j := by
  rw [diagonalPiIso_hom_app]
  exact piObjIso_inv_comp_π F d j

/-- The pointwise projection after the inverse comparison evaluates the product projection. -/
@[reassoc (attr := simp↓)]
lemma diagonalPiIso_inv_app_comp_π (F : I → D ⥤ C) (d : D) (j : I) :
    (diagonalPiIso F).inv.app d ≫ Limits.Pi.π (fun k ↦ (F k).obj d) j =
      (Limits.Pi.π F j).app d := by
  rw [diagonalPiIso_inv_app]
  exact piObjIso_hom_comp_π F d j

/-- For any map to a constant tuple, projection after the diagonal comparison
applies the corresponding component map in the selected factor. -/
-- Use this for explicit rewrites. Specialized simp lemmas can simplify the map further.
@[reassoc]
lemma map_comp_piObjIso_inv_comp_π (F : I → D ⥤ C)
    {a : I → D} {d : D} (φ : a ⟶ fun _ ↦ d) (j : I) :
    (Functor.pi F ⋙ Limits.Pi.functor I).map φ ≫
        (piObjIso F d).inv ≫ (Limits.Pi.π F j).app d =
      Limits.Pi.π (fun k ↦ (F k).obj (a k)) j ≫ (F j).map (φ j) := by
  rw [piObjIso_inv_comp_π]
  -- The exterior product acts by the product of the component maps.
  exact Limits.Pi.map_π (fun k ↦ (F k).map (φ k)) j

end TauCeti
