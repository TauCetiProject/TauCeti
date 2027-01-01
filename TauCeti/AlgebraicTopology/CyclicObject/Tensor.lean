/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.FunctorCategory
public import TauCeti.AlgebraicTopology.CyclicObject.Connes
public import TauCeti.AlgebraicTopology.CyclicObject.Precyclic

/-!
# Degreewise tensor products of cyclic objects

Let `X` and `Y` be cyclic objects, in the operator presentation, of a monoidal category. Their
degreewise tensor product has the terms `Xₙ ⊗ Yₙ`, and all of its faces, degeneracies and cyclic
operators are tensor products of those of `X` and `Y`. For functors `Λᵒᵖ ⥤ C` on Connes' category it
is the tensor product of the monoidal structure of Mathlib on functor categories.

## Main definitions and results

* `TauCeti.CyclicObject.tensorObj`: the degreewise tensor product.
* `TauCeti.CyclicObject.toCyclicObject_tensorObj`: the operator presentation of the tensor product
  of functors on Connes' category is the degreewise tensor product.
* `TauCeti.CyclicObject.tensorObj_extraDegeneracy`: the extra degeneracy of the degreewise tensor
  product.

## References

* J.-L. Loday, *Cyclic Homology*, 2nd ed., Springer, 1998, §4.3.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory Simplicial

namespace TauCeti.CyclicObject

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : CyclicObject C)

private lemma of_tensorHom_pow_asHom {A B : C} (f : End A) (g : End B) (j : ℕ) :
    (End.of (f.asHom ⊗ₘ g.asHom) ^ j).asHom = (f ^ j).asHom ⊗ₘ (g ^ j).asHom := by
  induction j with
  | zero => simp
  | succ j ih => simp [pow_succ, ih]

/-- The degreewise tensor product of two cyclic objects. -/
@[expose]
def tensorObj : CyclicObject C where
  toSimplicial := X.toSimplicial ⊗ Y.toSimplicial
  t n := .of ((X.t n).asHom ⊗ₘ (Y.t n).asHom)
  t_pow n := by
    have h := of_tensorHom_pow_asHom (X.t n) (Y.t n) (n + 1)
    rw [X.t_pow, Y.t_pow, End.one_asHom, End.one_asHom, id_tensorHom_id] at h
    exact End.ext h
  -- The faces and degeneracies of a tensor product of functors are tensor products by definition.
  t_comp_δ_zero n := by
    change (_ ⊗ₘ _) ≫ (X.toSimplicial.δ 0 ⊗ₘ Y.toSimplicial.δ 0) =
      X.toSimplicial.δ _ ⊗ₘ Y.toSimplicial.δ _
    rw [tensorHom_comp_tensorHom, X.t_comp_δ_zero, Y.t_comp_δ_zero]
  t_comp_δ_succ i := by
    change (_ ⊗ₘ _) ≫ (X.toSimplicial.δ i.succ ⊗ₘ Y.toSimplicial.δ i.succ) =
      (X.toSimplicial.δ i.castSucc ⊗ₘ Y.toSimplicial.δ i.castSucc) ≫ (_ ⊗ₘ _)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, X.t_comp_δ_succ, Y.t_comp_δ_succ]
  t_comp_σ_zero n := by
    rw [of_tensorHom_pow_asHom]
    change (_ ⊗ₘ _) ≫ (X.toSimplicial.σ 0 ⊗ₘ Y.toSimplicial.σ 0) =
      (X.toSimplicial.σ _ ⊗ₘ Y.toSimplicial.σ _) ≫ (_ ⊗ₘ _)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, X.t_comp_σ_zero, Y.t_comp_σ_zero]
  t_comp_σ_succ i := by
    change (_ ⊗ₘ _) ≫ (X.toSimplicial.σ i.succ ⊗ₘ Y.toSimplicial.σ i.succ) =
      (X.toSimplicial.σ i.castSucc ⊗ₘ Y.toSimplicial.σ i.castSucc) ≫ (_ ⊗ₘ _)
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, X.t_comp_σ_succ, Y.t_comp_σ_succ]

/-- The simplicial object underlying the degreewise tensor product is that of the underlying
simplicial objects. -/
lemma tensorObj_toSimplicial :
    (X.tensorObj Y).toSimplicial = X.toSimplicial ⊗ Y.toSimplicial :=
  rfl

/-- The powers of the cyclic operator of the degreewise tensor product. -/
lemma tensorObj_t_pow_asHom (n j : ℕ) :
    ((X.tensorObj Y).t n ^ j).asHom = (X.t n ^ j).asHom ⊗ₘ (Y.t n ^ j).asHom :=
  of_tensorHom_pow_asHom (X.t n) (Y.t n) j

/-- The extra degeneracy of the degreewise tensor product. -/
lemma tensorObj_extraDegeneracy (n : ℕ) :
    (X.tensorObj Y).extraDegeneracy n = X.extraDegeneracy n ⊗ₘ Y.extraDegeneracy n := by
  rw [extraDegeneracy_def, extraDegeneracy_def, extraDegeneracy_def]
  exact tensorHom_comp_tensorHom (X.toSimplicial.σ (Fin.last n)) (Y.toSimplicial.σ (Fin.last n))
    (X.t (n + 1)).asHom (Y.t (n + 1)).asHom

/-- The operator presentation of the tensor product of functors `Λᵒᵖ ⥤ C` on Connes' category is the
degreewise tensor product of the operator presentations. -/
lemma toCyclicObject_tensorObj (X Y : ConnesCyclicObject C) :
    (ConnesCyclicObject.toCyclicObject C).obj (X ⊗ Y) =
      tensorObj ((ConnesCyclicObject.toCyclicObject C).obj X)
        ((ConnesCyclicObject.toCyclicObject C).obj Y) :=
  rfl

end TauCeti.CyclicObject
