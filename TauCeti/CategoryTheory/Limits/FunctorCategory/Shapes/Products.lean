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
