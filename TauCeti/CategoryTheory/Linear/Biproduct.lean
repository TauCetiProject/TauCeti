/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# Hom to and from a biproduct in a linear category

The universal property of a biproduct identifies morphisms out of it with families of
morphisms out of its summands. In a linear category this is a linear equivalence, so finiteness
and rank of the Hom module can be read summand by summand. Dually, morphisms into a biproduct
are families of morphisms into its summands.

Scalars also pull out of the morphism `biproduct.matrix m` between biproducts assembled from a
matrix `m` of morphisms between the summands (`CategoryTheory.Limits.biproduct.matrix_smul`).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits

universe u v w t

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (k : Type t) [Semiring k] [Linear k C]
  {J : Type w} (X : J → C) [HasBiproduct X] (Y : C)

/-- Morphisms from a biproduct form the product of the Hom spaces from its summands. -/
noncomputable def homBiproductLinearEquiv :
    (⨁ X ⟶ Y) ≃ₗ[k] (∀ j, X j ⟶ Y) where
  toFun f j := biproduct.ι X j ≫ f
  invFun f := biproduct.desc f
  left_inv f := biproduct.hom_ext' _ _ fun j ↦ by simp
  right_inv f := funext fun j ↦ by simp
  map_add' f g := by
    ext j
    simp
  map_smul' r f := by
    ext j
    simp

/-- The equivalence reads off a morphism's component at a summand. -/
@[simp]
theorem homBiproductLinearEquiv_apply (f : ⨁ X ⟶ Y) (j : J) :
    homBiproductLinearEquiv k X Y f j = biproduct.ι X j ≫ f :=
  (rfl)

/-- The inverse assembles a family of morphisms by the biproduct desc map. -/
@[simp]
theorem homBiproductLinearEquiv_symm_apply (f : ∀ j, X j ⟶ Y) :
    (homBiproductLinearEquiv k X Y).symm f = biproduct.desc f :=
  (rfl)

/-- Morphisms into a biproduct form the product of the Hom spaces into its summands. -/
noncomputable def homToBiproductLinearEquiv :
    (Y ⟶ ⨁ X) ≃ₗ[k] (∀ j, Y ⟶ X j) where
  toFun f j := f ≫ biproduct.π X j
  invFun f := biproduct.lift f
  left_inv f := biproduct.hom_ext _ _ fun j ↦ by simp
  right_inv f := funext fun j ↦ by simp
  map_add' f g := by
    ext j
    simp
  map_smul' r f := by
    ext j
    simp

/-- The equivalence reads off a morphism's component at a summand. -/
@[simp]
theorem homToBiproductLinearEquiv_apply (f : Y ⟶ ⨁ X) (j : J) :
    homToBiproductLinearEquiv k X Y f j = f ≫ biproduct.π X j :=
  (rfl)

/-- The inverse assembles a family of morphisms by the biproduct lift map. -/
@[simp]
theorem homToBiproductLinearEquiv_symm_apply (f : ∀ j, Y ⟶ X j) :
    (homToBiproductLinearEquiv k X Y).symm f = biproduct.lift f :=
  (rfl)

/-- Finite Hom modules out of each summand give a finite Hom module out of a finite
biproduct. -/
instance moduleFinite_hom_biproduct [Finite J] [∀ j, Module.Finite k (X j ⟶ Y)] :
    Module.Finite k (⨁ X ⟶ Y) :=
  .equiv (homBiproductLinearEquiv k X Y).symm

/-- Finite Hom modules into each summand give a finite Hom module into a finite
biproduct. -/
instance moduleFinite_homTo_biproduct [Finite J] [∀ j, Module.Finite k (Y ⟶ X j)] :
    Module.Finite k (Y ⟶ ⨁ X) :=
  .equiv (homToBiproductLinearEquiv k X Y).symm

/-- Morphisms out of a finite biproduct form a free module when the morphisms out of each summand
do. -/
instance moduleFree_hom_biproduct [Finite J] [∀ j, Module.Free k (X j ⟶ Y)] :
    Module.Free k (⨁ X ⟶ Y) :=
  .of_equiv (homBiproductLinearEquiv k X Y).symm

/-- Morphisms into a finite biproduct form a free module when the morphisms into each summand
do. -/
instance moduleFree_homTo_biproduct [Finite J] [∀ j, Module.Free k (Y ⟶ X j)] :
    Module.Free k (Y ⟶ ⨁ X) :=
  .of_equiv (homToBiproductLinearEquiv k X Y).symm

/-- The rank of Hom out of a finite biproduct is the sum of the ranks from its summands, when
these are finite free modules. -/
theorem finrank_hom_biproduct [Fintype J] [StrongRankCondition k]
    [∀ j, Module.Free k (X j ⟶ Y)] [∀ j, Module.Finite k (X j ⟶ Y)] :
    Module.finrank k (⨁ X ⟶ Y) = ∑ j, Module.finrank k (X j ⟶ Y) := by
  rw [(homBiproductLinearEquiv k X Y).finrank_eq, Module.finrank_pi_fintype]

/-- The rank of Hom into a finite biproduct is the sum of the ranks into its summands, when
these are finite free modules. -/
theorem finrank_homTo_biproduct [Fintype J] [StrongRankCondition k]
    [∀ j, Module.Free k (Y ⟶ X j)] [∀ j, Module.Finite k (Y ⟶ X j)] :
    Module.finrank k (Y ⟶ ⨁ X) = ∑ j, Module.finrank k (Y ⟶ X j) := by
  rw [(homToBiproductLinearEquiv k X Y).finrank_eq, Module.finrank_pi_fintype]

section Binary

variable {k} (Z A B : C) [HasBinaryBiproduct A B]

variable (k) in
/-- Morphisms from a binary biproduct are pairs of morphisms from its summands. -/
noncomputable def homBiprodLinearEquiv : (A ⊞ B ⟶ Z) ≃ₗ[k] (A ⟶ Z) × (B ⟶ Z) where
  toFun f := (biprod.inl ≫ f, biprod.inr ≫ f)
  invFun f := biprod.desc f.1 f.2
  left_inv f := biprod.hom_ext' _ _ (by simp) (by simp)
  right_inv f := by simp
  map_add' f g := by simp
  map_smul' r f := by simp

/-- The equivalence reads off the restrictions of a morphism to the two summands. -/
@[simp]
theorem homBiprodLinearEquiv_apply (f : A ⊞ B ⟶ Z) :
    homBiprodLinearEquiv k Z A B f = (biprod.inl ≫ f, biprod.inr ≫ f) :=
  (rfl)

/-- The inverse assembles a pair of morphisms by the biproduct desc map. -/
@[simp]
theorem homBiprodLinearEquiv_symm_apply (f : (A ⟶ Z) × (B ⟶ Z)) :
    (homBiprodLinearEquiv k Z A B).symm f = biprod.desc f.1 f.2 :=
  (rfl)

variable (k) in
/-- Morphisms into a binary biproduct are pairs of morphisms into its summands. -/
noncomputable def homToBiprodLinearEquiv : (Z ⟶ A ⊞ B) ≃ₗ[k] (Z ⟶ A) × (Z ⟶ B) where
  toFun f := (f ≫ biprod.fst, f ≫ biprod.snd)
  invFun f := biprod.lift f.1 f.2
  left_inv f := biprod.hom_ext _ _ (by simp) (by simp)
  right_inv f := by simp
  map_add' f g := by simp
  map_smul' r f := by simp

/-- The equivalence reads off the two components of a morphism. -/
@[simp]
theorem homToBiprodLinearEquiv_apply (f : Z ⟶ A ⊞ B) :
    homToBiprodLinearEquiv k Z A B f = (f ≫ biprod.fst, f ≫ biprod.snd) :=
  (rfl)

/-- The inverse assembles a pair of morphisms by the biproduct lift map. -/
@[simp]
theorem homToBiprodLinearEquiv_symm_apply (f : (Z ⟶ A) × (Z ⟶ B)) :
    (homToBiprodLinearEquiv k Z A B).symm f = biprod.lift f.1 f.2 :=
  (rfl)

/-- Finite Hom modules out of both summands give a finite Hom module out of a binary
biproduct. -/
instance moduleFinite_hom_biprod [Module.Finite k (A ⟶ Z)] [Module.Finite k (B ⟶ Z)] :
    Module.Finite k (A ⊞ B ⟶ Z) :=
  .equiv (homBiprodLinearEquiv k Z A B).symm

/-- Finite Hom modules into both summands give a finite Hom module into a binary biproduct. -/
instance moduleFinite_homTo_biprod [Module.Finite k (Z ⟶ A)] [Module.Finite k (Z ⟶ B)] :
    Module.Finite k (Z ⟶ A ⊞ B) :=
  .equiv (homToBiprodLinearEquiv k Z A B).symm

/-- Free Hom modules out of both summands give a free Hom module out of a binary biproduct. -/
instance moduleFree_hom_biprod [Module.Free k (A ⟶ Z)] [Module.Free k (B ⟶ Z)] :
    Module.Free k (A ⊞ B ⟶ Z) :=
  .of_equiv (homBiprodLinearEquiv k Z A B).symm

/-- Free Hom modules into both summands give a free Hom module into a binary biproduct. -/
instance moduleFree_homTo_biprod [Module.Free k (Z ⟶ A)] [Module.Free k (Z ⟶ B)] :
    Module.Free k (Z ⟶ A ⊞ B) :=
  .of_equiv (homToBiprodLinearEquiv k Z A B).symm

variable (k) in
/-- The rank of Hom out of a binary biproduct is the sum of the ranks from its summands, when
these are finite free modules. -/
theorem finrank_hom_biprod [StrongRankCondition k] [Module.Free k (A ⟶ Z)]
    [Module.Finite k (A ⟶ Z)] [Module.Free k (B ⟶ Z)] [Module.Finite k (B ⟶ Z)] :
    Module.finrank k (A ⊞ B ⟶ Z) = Module.finrank k (A ⟶ Z) + Module.finrank k (B ⟶ Z) := by
  rw [(homBiprodLinearEquiv k Z A B).finrank_eq, Module.finrank_prod]

variable (k) in
/-- The rank of Hom into a binary biproduct is the sum of the ranks into its summands, when
these are finite free modules. -/
theorem finrank_homTo_biprod [StrongRankCondition k] [Module.Free k (Z ⟶ A)]
    [Module.Finite k (Z ⟶ A)] [Module.Free k (Z ⟶ B)] [Module.Finite k (Z ⟶ B)] :
    Module.finrank k (Z ⟶ A ⊞ B) = Module.finrank k (Z ⟶ A) + Module.finrank k (Z ⟶ B) := by
  rw [(homToBiprodLinearEquiv k Z A B).finrank_eq, Module.finrank_prod]

end Binary

end TauCeti

namespace CategoryTheory.Limits

variable {C : Type*} [Category* C] [Preadditive C] [HasFiniteBiproducts C]
  {R : Type*} [Semiring R] [Linear R C] {J : Type*} [Finite J] {K : Type} [Finite K]
  {f : J → C} {g : K → C}

/-- Scalars pull out of the morphism of biproducts assembled from a matrix of morphisms. -/
@[simp]
theorem biproduct.matrix_smul (r : R) (m : ∀ j k, f j ⟶ g k) :
    biproduct.matrix (fun j k ↦ r • m j k) = r • biproduct.matrix m := by
  ext
  simp

end CategoryTheory.Limits
