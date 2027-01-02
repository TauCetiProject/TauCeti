/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Evaluation

/-!
# The preadditive category of strong transformations into preadditive categories

Let `F` and `G` be pseudofunctors from a bicategory `B` to `Cat`, such that the categories `G(a)`
are preadditive and the functors `G(f)` are additive. Then the modifications between two strong
transformations `F ⟶ G` can be added componentwise, and the category of strong transformations
`F ⟶ G` is preadditive. Evaluation at an object of `F(a)` and precomposition with a strong
transformation `E ⟶ F` are additive.

Additivity of the functors `G(f)` is needed because the components of a modification `m : η ⟶ θ`
at `x` and at `f x` are related by the naturality square
`m_{f x} ≫ (θ_{f x} ≅ f θ_x) = (η_{f x} ≅ f η_x) ≫ G(f)(m_x)`.

## Main declarations

In the namespace `CategoryTheory.Pseudofunctor.StrongTrans`:

* `instPreadditive`: the preadditive structure on strong transformations `F ⟶ G`.
* `additive_evaluation` and `additive_precomp`: evaluation and precomposition are additive.
-/

public section

universe w v w₁ v₁ u₁

namespace CategoryTheory.Pseudofunctor.StrongTrans

open Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {E F G : B ⥤ᵖ Cat.{v, w}}
  [∀ a, Preadditive (G.obj a)]

section Hom

variable [∀ {a b : B} (f : a ⟶ b), (G.map f).toFunctor.Additive] {η θ : F ⟶ G}

/-- The zero modification between strong transformations into preadditive categories. -/
instance instZeroHom : Zero (η ⟶ θ) :=
  ⟨homOfNatTrans (fun _ ↦ 0) fun _ _ f x ↦ by simp⟩

/-- Modifications between strong transformations into preadditive categories are added
componentwise. -/
instance instAddHom : Add (η ⟶ θ) :=
  ⟨fun m n ↦ homOfNatTrans (fun a ↦ (m.as.app a).toNatTrans + (n.as.app a).toNatTrans)
    fun _ _ f x ↦ by
      rw [NatTrans.app_add, NatTrans.app_add, Preadditive.add_comp, Functor.map_add,
        Preadditive.comp_add, app_comp_naturalityObjIso_hom, app_comp_naturalityObjIso_hom]⟩

/-- The negative of a modification between strong transformations into preadditive categories is
taken componentwise. -/
instance instNegHom : Neg (η ⟶ θ) :=
  ⟨fun m ↦ homOfNatTrans (fun a ↦ -(m.as.app a).toNatTrans) fun _ _ f x ↦ by
      rw [NatTrans.app_neg, NatTrans.app_neg, Preadditive.neg_comp, Functor.map_neg,
        Preadditive.comp_neg, app_comp_naturalityObjIso_hom]⟩

/-- The components of the zero modification are zero. -/
@[simp]
lemma zero_as_app_toNatTrans (a : B) : ((0 : η ⟶ θ).as.app a).toNatTrans = 0 :=
  homOfNatTrans_as_app _ _ a

/-- The components of a sum of modifications are the sums of the components. -/
@[simp]
lemma add_as_app_toNatTrans (m n : η ⟶ θ) (a : B) :
    ((m + n).as.app a).toNatTrans = (m.as.app a).toNatTrans + (n.as.app a).toNatTrans :=
  homOfNatTrans_as_app _ _ a

/-- The components of the negative of a modification are the negatives of the components. -/
@[simp]
lemma neg_as_app_toNatTrans (m : η ⟶ θ) (a : B) :
    ((-m).as.app a).toNatTrans = -(m.as.app a).toNatTrans :=
  homOfNatTrans_as_app _ _ a

/-- Modifications between two strong transformations into preadditive categories form an additive
commutative group, with componentwise operations. -/
instance instAddCommGroupHom : AddCommGroup (η ⟶ θ) where
  add_assoc m n p := by ext a x; simp [add_assoc]
  zero_add m := by ext a x; simp
  add_zero m := by ext a x; simp
  add_comm m n := by ext a x; simp [add_comm]
  neg_add_cancel m := by ext a x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

end Hom

section Preadditive

variable [∀ {a b : B} (f : a ⟶ b), (G.map f).toFunctor.Additive]

/-- **Strong transformations into preadditive categories form a preadditive category**: for a
pseudofunctor `G` whose values are preadditive categories and whose functors `G(f)` are additive,
the modifications between two strong transformations `F ⟶ G` are added componentwise. -/
instance instPreadditive : Preadditive (F ⟶ G) where
  add_comp _ _ _ m n p := by ext a x; simp
  comp_add _ _ _ m n p := by ext a x; simp

/-- Evaluation at an object is additive. -/
instance additive_evaluation {a : B} (x : F.obj a) : (evaluation G x).Additive where
  map_add {_ _ m n} := by
    rw [evaluation_map, add_as_app_toNatTrans, NatTrans.app_add, evaluation_map, evaluation_map]
    -- defeq: the two sums are formed between `η_x` and `(evaluation G x).obj η`, which agree.
    rfl

/-- Precomposition with a strong transformation is additive. -/
instance additive_precomp (θ : E ⟶ F) : (precomp G θ).Additive where
  map_add {_ _ m n} := by
    ext a x
    have h₁ := (congrArg (fun t ↦ t.app ((θ.app a).toFunctor.obj x))
      (add_as_app_toNatTrans m n a)).trans (NatTrans.app_add _ _ _)
    have h₂ := (congrArg (fun t ↦ t.app x)
      (add_as_app_toNatTrans (θ ◁ m) (θ ◁ n) a)).trans (NatTrans.app_add _ _ _)
    -- The components of `θ ◁ m` are those of `m` at the images under `θ` by definition.
    exact h₁.trans h₂.symm

variable {η θ : F ⟶ G}

/-- The components of a difference of modifications are the differences of the components. -/
@[simp]
lemma sub_as_app_toNatTrans (m n : η ⟶ θ) (a : B) :
    ((m - n).as.app a).toNatTrans = (m.as.app a).toNatTrans - (n.as.app a).toNatTrans := by
  rw [sub_eq_add_neg, sub_eq_add_neg, add_as_app_toNatTrans, neg_as_app_toNatTrans]

end Preadditive

end CategoryTheory.Pseudofunctor.StrongTrans
