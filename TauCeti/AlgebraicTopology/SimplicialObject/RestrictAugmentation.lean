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

/-- The constant simplicial subcomplex carrying a subset in every degree. -/
@[expose]
def pointSubcomplex : SSet.Subcomplex ((SimplicialObject.const (Type u)).obj A.right) where
  obj _ := P
  map _ := fun _ hx ↦ hx

-- The coordinate formulas below use the literal preimage subtypes as their domains.
-- Expose the object reduction so applications require no transports.
/-- Restrict every degree of an augmented simplicial set to the preimage of a subset of its
augmentation target. -/
@[expose]
def restrictPoint : SimplicialObject.Augmented (Type u) where
  left := ((A.pointSubcomplex P).preimage A.hom).toSSet
  right := P
  hom := (A.pointSubcomplex P).fromPreimage A.hom

/-- A restriction over a subset of the augmentation point forgets to the original augmentation. -/
def restrictPointι : A.restrictPoint P ⟶ A where
  left := ((A.pointSubcomplex P).preimage A.hom).ι
  right := ↾Subtype.val
  w := by ext; rfl

/-- The simplices of the restriction are the corresponding preimage subtypes. -/
theorem restrictPoint_left_obj (n : SimplexCategoryᵒᵖ) :
    (A.restrictPoint P).left.obj n = {x : A.left.obj n // A.hom.app n x ∈ P} := rfl

/-- The augmentation point of the restriction is the chosen subtype. -/
theorem restrictPoint_right : (A.restrictPoint P).right = P := rfl

/-- A restricted simplicial operator has the same underlying value as the original. -/
@[simp]
theorem restrictPoint_left_map_val {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (x : (A.restrictPoint P).left.obj n) :
    ((A.restrictPoint P).left.map f x).val = A.left.map f x.val := rfl

/-- Restriction applies the same augmentation to the underlying simplex. -/
@[simp]
theorem restrictPoint_hom_app_val (n : SimplexCategoryᵒᵖ)
    (x : (A.restrictPoint P).left.obj n) :
    (dsimp% only [Functor.id_obj, Functor.const_obj_obj]
      (((A.restrictPoint P).hom.app n x).val)) = A.hom.app n x.val := rfl

/-- The inclusion in any simplicial degree forgets the subtype condition. -/
@[simp]
theorem restrictPointι_left_app_apply (n : SimplexCategoryᵒᵖ)
    (x : (A.restrictPoint P).left.obj n) :
    (A.restrictPointι P).left.app n x = x.val := by
  rw [restrictPointι]
  rfl

/-- The inclusion of augmentation points forgets the subtype condition. -/
@[simp]
theorem restrictPointι_right_apply (x : (A.restrictPoint P).right) :
    (A.restrictPointι P).right x = x.val := by
  rw [restrictPointι]
  rfl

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
    -- Membership in degree zero is membership in the preimage of the constant subcomplex.
    -- Reveal the augmentation value inside that preimage so the equation for `ed.s'` can rewrite.
    change A.hom.app (op ⦋0⦌) (ed.s' x.val) ∈ P
    rw [h]
    exact x.property⟩
  s n := ↾fun x ↦ ⟨ed.s n x.val, by
    have h := congrArg (fun k ↦ k x.val) (ed.s_comp_hom_app n)
    simp only [CategoryTheory.comp_apply] at h
    -- The higher-degree subtype also has preimage membership. The compatibility equation
    -- rewrites the underlying augmentation value once that membership has been reduced.
    change A.hom.app (op ⦋n + 1⦌) (ed.s n x.val) ∈ P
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

-- The component formulas use native simplicial preimages with their original domain types.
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

/-- The simplices in each Čech degree form the indicated preimage subcomplex. -/
theorem restrictSubcomplex_left_obj (n : SimplexCategoryᵒᵖ) :
    (B.restrictSubcomplex S).left.obj n = (S.preimage (B.hom.app n)).toSSet := rfl

/-- The augmentation target of the restriction is the given subcomplex. -/
theorem restrictSubcomplex_right : (B.restrictSubcomplex S).right = S.toSSet := rfl

/-- A simplicial operator acts on the underlying simplex as the original operator. -/
@[simp]
theorem restrictSubcomplex_left_map_app_val {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m)
    (q : SimplexCategoryᵒᵖ) (x : ((B.restrictSubcomplex S).left.obj n).obj q) :
    (((B.restrictSubcomplex S).left.map f).app q x).val = (B.left.map f).app q x.val := rfl

/-- The augmentation is the canonical map from the preimage subcomplex. -/
@[simp]
theorem restrictSubcomplex_hom_app (n : SimplexCategoryᵒᵖ) :
    (B.restrictSubcomplex S).hom.app n = S.fromPreimage (B.hom.app n) := rfl

/-- The inclusion in each Čech degree is the preimage subcomplex inclusion. -/
@[simp]
theorem restrictSubcomplexι_left_app (n : SimplexCategoryᵒᵖ) :
    (B.restrictSubcomplexι S).left.app n = (S.preimage (B.hom.app n)).ι := by
  rw [restrictSubcomplexι]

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
