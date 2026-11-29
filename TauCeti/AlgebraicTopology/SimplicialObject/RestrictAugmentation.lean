/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.ExtraDegeneracy
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex

/-!
# Restriction of augmented simplicial sets

An augmented simplicial set can be restricted over a subset of the augmentation target,
by taking its preimage in each degree. Any extra degeneracy restricts as well.
-/

public section

open Opposite AlgebraicTopology
open scoped Simplicial

universe u

namespace CategoryTheory.SimplicialObject.Augmented

variable (A : SimplicialObject.Augmented (Type u)) (P : Set A.right)

/-- Restrict every degree of an augmented simplicial set to the preimage of a subset of its
augmentation target. -/
@[expose]
def restrictPoint : SimplicialObject.Augmented (Type u) where
  left :=
    { obj := fun n ↦ {x : A.left.obj n // A.hom.app n x ∈ P}
      map := fun {n m} f ↦ ↾fun x ↦ ⟨A.left.map f x, by
        have h := congrArg (fun k ↦ k x.val) (A.hom.naturality f)
        exact h.symm ▸ x.property⟩
      map_id := by
        intro n
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext (congrArg (fun k ↦ k x.val) (A.left.map_id n))
      map_comp := by
        intro n m k f g
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext (congrArg (fun k ↦ k x.val) (A.left.map_comp f g)) }
  right := P
  hom :=
    { app := fun n ↦ ↾fun x ↦ ⟨A.hom.app n x.val, x.property⟩
      naturality := by
        intro n m f
        apply ConcreteCategory.hom_ext
        intro x
        exact Subtype.ext (congrArg (fun k ↦ k x.val) (A.hom.naturality f)) }

/-- A restriction over a subset of the augmentation point forgets to the original augmentation. -/
def restrictPointι : A.restrictPoint P ⟶ A where
  left := { app := fun _ ↦ ↾Subtype.val, naturality := by intros; rfl }
  right := ↾Subtype.val
  w := by ext; rfl

variable {A} in
/-- An extra degeneracy preserves the value of the augmentation. -/
lemma ExtraDegeneracy.s_comp_hom_app (ed : A.ExtraDegeneracy) (n : ℕ) :
    ed.s n ≫ A.hom.app (op ⦋n + 1⦌) = A.hom.app (op ⦋n⦌) := by
  have hδ : A.left.δ (0 : Fin (n + 2)) ≫ A.hom.app (op ⦋n⦌) =
      A.hom.app (op ⦋n + 1⦌) := by
    simp [SimplicialObject.δ]
  rw [← hδ, ← Category.assoc, ed.s_comp_δ₀, Category.id_comp]

variable {A} in
/-- An extra degeneracy restricts to any subset of the augmentation point. -/
def ExtraDegeneracy.restrictPoint (ed : A.ExtraDegeneracy) :
    (A.restrictPoint P).ExtraDegeneracy where
  s' := ↾fun x ↦ ⟨ed.s' x.val, by
    have h := congrArg (fun k ↦ k x.val) ed.s'_comp_ε
    simp only [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h
    rw [h]
    exact x.property⟩
  s n := ↾fun x ↦ ⟨ed.s n x.val, by
    have h := congrArg (fun k ↦ k x.val) (ed.s_comp_hom_app n)
    simp only [CategoryTheory.comp_apply] at h
    rw [h]
    exact x.property⟩
  s'_comp_ε := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (congrArg (fun k ↦ k x.val) ed.s'_comp_ε)
  s₀_comp_δ₁ := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (congrArg (fun k ↦ k x.val) ed.s₀_comp_δ₁)
  s_comp_δ₀ n := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (congrArg (fun k ↦ k x.val) (ed.s_comp_δ₀ n))
  s_comp_δ n i := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (congrArg (fun k ↦ k x.val) (ed.s_comp_δ n i))
  s_comp_σ n i := by
    apply ConcreteCategory.hom_ext
    intro x
    exact Subtype.ext (congrArg (fun k ↦ k x.val) (ed.s_comp_σ n i))

section Subcomplex

variable (B : SimplicialObject.Augmented SSet.{u}) (S : B.right.Subcomplex)

/-- Restrict a simplicial object of simplicial sets over a subcomplex of the augmentation. -/
@[expose]
def restrictSubcomplex : SimplicialObject.Augmented SSet.{u} where
  left :=
    { obj := fun n ↦ (S.preimage (B.hom.app n)).toSSet
      map := fun {n m} f ↦ SSet.Subcomplex.lift
        ((S.preimage (B.hom.app n)).ι ≫ B.left.map f) (by
          rintro q _ ⟨x, rfl⟩
          have h := congrArg (fun k ↦ k.app q x.val) (B.hom.naturality f)
          -- Evaluate the naturality square on the underlying simplex, so the two
          -- sides are exactly the augmentation values used by the preimages.
          change (B.hom.app m).app q ((B.left.map f).app q x.val) =
            (B.hom.app n).app q x.val at h
          change (B.hom.app m).app q ((B.left.map f).app q x.val) ∈ S.obj q
          rw [h]
          exact x.property)
      map_id := by
        intro n
        ext q x
        exact Subtype.ext (congrArg (fun k ↦ k.app q x.val) (B.left.map_id n))
      map_comp := by
        intro n m k f g
        ext q x
        exact Subtype.ext (congrArg (fun k ↦ k.app q x.val) (B.left.map_comp f g)) }
  right := S.toSSet
  hom :=
    { app := fun n ↦ S.fromPreimage (B.hom.app n)
      naturality := by
        intro n m f
        ext q x
        exact Subtype.ext (congrArg (fun k ↦ k.app q x.val) (B.hom.naturality f)) }

/-- The augmentation restricted over a subcomplex maps to the original augmentation. -/
def restrictSubcomplexι : B.restrictSubcomplex S ⟶ B where
  left := { app := fun n ↦ (S.preimage (B.hom.app n)).ι, naturality := by intros; rfl }
  right := S.ι
  w := by ext; rfl

/-- The point component of the forgetful map is subcomplex inclusion. -/
@[simp]
theorem restrictSubcomplexι_right : (B.restrictSubcomplexι S).right = S.ι := by
  rw [restrictSubcomplexι]

/-- Evaluation in a simplicial degree commutes with restriction of the augmentation. -/
def restrictSubcomplexEvaluationIso (q : SimplexCategoryᵒᵖ) :
    ((SimplicialObject.Augmented.whiskering SSet.{u} (Type u)).obj
      ((evaluation _ _).obj q)).obj (B.restrictSubcomplex S) ≅
    (((SimplicialObject.Augmented.whiskering SSet.{u} (Type u)).obj
      ((evaluation _ _).obj q)).obj B).restrictPoint (S.obj q) :=
  Comma.isoMk (NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)) (Iso.refl _)
    (by ext; rfl)

end Subcomplex

end CategoryTheory.SimplicialObject.Augmented
