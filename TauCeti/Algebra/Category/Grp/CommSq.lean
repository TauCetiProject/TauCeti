/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Exact sequences of commutative squares of abelian groups

A commutative square `X₁ ⟶ X₂ ⟶ X₄`, `X₁ ⟶ X₃ ⟶ X₄` of abelian groups gives a sequence
`X₁ ⟶ X₂ ⊞ X₃ ⟶ X₄`, `CategoryTheory.CommSq.shortComplex'`. If it is exact, two elements of `X₂` and
`X₃` with the same image in `X₄` come from one element of `X₁`
(`CategoryTheory.CommSq.exists_eq_of_exact_shortComplex'`). This is how Mayer–Vietoris sequences are
used to glue classes.
-/

public section

universe w

namespace CategoryTheory

open Limits

/-- If `X₁ ⟶ X₂ ⊞ X₃ ⟶ X₄` is an exact sequence of abelian groups, then elements of `X₂` and `X₃`
with the same image in `X₄` come from an element of `X₁`. -/
theorem CommSq.exists_eq_of_exact_shortComplex' {X₁ X₂ X₃ X₄ : AddCommGrpCat.{w}} {f₁ : X₁ ⟶ X₂}
    {f₂ : X₁ ⟶ X₃} {g₁ : X₂ ⟶ X₄} {g₂ : X₃ ⟶ X₄} {sq : CommSq f₁ f₂ g₁ g₂}
    (hsq : sq.shortComplex'.Exact) (a : X₂) (b : X₃) (h : g₁ a = g₂ b) :
    ∃ x, f₁ x = a ∧ f₂ x = b := by
  let i₁ : X₂ ⟶ X₂ ⊞ X₃ := biprod.inl
  let i₂ : X₃ ⟶ X₂ ⊞ X₃ := biprod.inr
  obtain ⟨x, hx : biprod.lift f₁ f₂ x = i₁ a + i₂ b⟩ :=
    (ShortComplex.ab_exact_iff _).1 hsq (i₁ a + i₂ b) <| by
      have h₁ : biprod.desc g₁ (-g₂) (i₁ a) = g₁ a := ConcreteCategory.congr_hom
        (biprod.inl_desc _ _) a
      have h₂ : biprod.desc g₁ (-g₂) (i₂ b) = -g₂ b := ConcreteCategory.congr_hom
        (biprod.inr_desc _ _) b
      exact (map_add (ConcreteCategory.hom (biprod.desc g₁ (-g₂))) _ _).trans <| by
        rw [h₁, h₂, h, add_neg_cancel]
  have h₁ : (biprod.fst : X₂ ⊞ X₃ ⟶ X₂) (biprod.lift f₁ f₂ x) = f₁ x :=
    ConcreteCategory.congr_hom (biprod.lift_fst _ _) x
  have h₂ : (biprod.snd : X₂ ⊞ X₃ ⟶ X₃) (biprod.lift f₁ f₂ x) = f₂ x :=
    ConcreteCategory.congr_hom (biprod.lift_snd _ _) x
  refine ⟨x, h₁.symm.trans ?_, h₂.symm.trans ?_⟩ <;> rw [hx, map_add]
  · have h₃ : (biprod.fst : X₂ ⊞ X₃ ⟶ X₂) (i₁ a) = a := ConcreteCategory.congr_hom biprod.inl_fst a
    have h₄ : (biprod.fst : X₂ ⊞ X₃ ⟶ X₂) (i₂ b) = 0 := ConcreteCategory.congr_hom biprod.inr_fst b
    rw [h₃, h₄, add_zero]
  · have h₃ : (biprod.snd : X₂ ⊞ X₃ ⟶ X₃) (i₁ a) = 0 := ConcreteCategory.congr_hom biprod.inl_snd a
    have h₄ : (biprod.snd : X₂ ⊞ X₃ ⟶ X₃) (i₂ b) = b := ConcreteCategory.congr_hom biprod.inr_snd b
    rw [h₃, h₄, zero_add]

end CategoryTheory
