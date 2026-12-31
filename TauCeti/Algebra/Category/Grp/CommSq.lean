/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.CommSq
public import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Category.Grp.Biproducts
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
  have hab : biprod.desc g₁ (-g₂) ((AddCommGrpCat.biprodIsoProd X₂ X₃).inv (a, b)) = 0 := by
    rw [AddCommGrpCat.biprodIsoProd_inv_comp_desc_apply]
    simp [h]
  obtain ⟨(x : X₁), hx : biprod.lift f₁ f₂ x = _⟩ := (ShortComplex.ab_exact_iff _).1 hsq _ hab
  have h₁ := congrArg (biprod.fst : X₂ ⊞ X₃ ⟶ X₂) hx
  have h₂ := congrArg (biprod.snd : X₂ ⊞ X₃ ⟶ X₃) hx
  rw [← ConcreteCategory.comp_apply, biprod.lift_fst,
    AddCommGrpCat.biprodIsoProd_inv_comp_fst_apply] at h₁
  rw [← ConcreteCategory.comp_apply, biprod.lift_snd,
    AddCommGrpCat.biprodIsoProd_inv_comp_snd_apply] at h₂
  exact ⟨x, h₁, h₂⟩

end CategoryTheory
