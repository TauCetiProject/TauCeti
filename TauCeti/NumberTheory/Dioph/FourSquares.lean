/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.NumberTheory.Dioph
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.NumberTheory.Dioph.NormalForm

/-!
# Replacing natural Diophantine witnesses by sums of four integer squares

By Lagrange's four-squares theorem (`Nat.sum_four_squares`), a natural number is precisely an
integer expressible as a sum of four integer squares. Substituting a sum of four fresh squared
variables for each witness variable `inr j` of a polynomial on `α ⊕ β`, while leaving all free
variables `inl a` unchanged, converts existential solvability over `ℕ` into existential
solvability over `ℤ` without affecting the free parameters.

Combined with the finite Diophantine normal form (`Dioph.exists_fin_mvPolynomial`), this shows
that every Diophantine set is cut out by an integer polynomial with finitely many integer witness
variables.

## Main results

* `MvPolynomial.fourSquaresSubst`: the algebra homomorphism replacing each witness variable
  `inr j` by a sum of four squared variables indexed by `Fin 4 × β`, fixing all free variables
  `inl a`.
* `MvPolynomial.eval_fourSquaresSubst`: evaluation formula for `fourSquaresSubst`.
* `MvPolynomial.exists_eval_fourSquaresSubst_eq_zero_iff`: existential integer solvability of
  `fourSquaresSubst p` is equivalent to existential natural solvability of `p`.
* `Dioph.exists_fin_mvPolynomial_int`: every Diophantine set is cut out by an integer polynomial
  with finitely many integer witness variables.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §§7–8,
  Theorems 7.2–7.4 and 8.1.
* B. Poonen, *Undecidability in number theory*, Notices Amer. Math. Soc. 55 (2008), author-copy
  p. 3.
-/

public section

namespace MvPolynomial

/-- Replaces each witness variable `inr j` of a polynomial `p` on `α ⊕ β` by a sum of four
squared variables indexed by `Fin 4 × β`, leaving all free variables `inl a` unchanged. -/
noncomputable def fourSquaresSubst {α β R : Type*} [CommSemiring R] :
    MvPolynomial (α ⊕ β) R →ₐ[R] MvPolynomial (α ⊕ (Fin 4 × β)) R :=
  aeval (Sum.elim (fun a => X (.inl a)) fun j => ∑ k : Fin 4, X (.inr (k, j)) ^ 2)

theorem fourSquaresSubst_C {α β R : Type*} [CommSemiring R] (c : R) :
    fourSquaresSubst (α := α) (β := β) (C c) = C c := by
  simp [fourSquaresSubst]

@[simp]
theorem fourSquaresSubst_X_inl {α β R : Type*} [CommSemiring R] (a : α) :
    fourSquaresSubst (β := β) (R := R) (X (.inl a)) = X (.inl a) := by
  simp [fourSquaresSubst]

@[simp]
theorem fourSquaresSubst_X_inr {α β R : Type*} [CommSemiring R] (j : β) :
    fourSquaresSubst (α := α) (R := R) (X (.inr j)) = ∑ k : Fin 4, X (.inr (k, j)) ^ 2 := by
  simp [fourSquaresSubst]

/-- Evaluating `fourSquaresSubst p` at `(x, z)` evaluates `p` at `x` and the sums of four
squares of `z`. -/
@[simp]
theorem eval_fourSquaresSubst {α β R : Type*} [CommSemiring R]
    (p : MvPolynomial (α ⊕ β) R) (x : α → R) (z : Fin 4 × β → R) :
    eval (Sum.elim x z) (fourSquaresSubst p) =
      eval (Sum.elim x fun j => ∑ k : Fin 4, z (k, j) ^ 2) p := by
  rw [fourSquaresSubst, ← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
  exact congrArg (fun f => eval f p) (by ext (a | j) <;> simp)

/-- An integer polynomial after `fourSquaresSubst` has an integer witness tuple `z` if and only if
the original polynomial has a natural-number witness tuple `y`. -/
theorem exists_eval_fourSquaresSubst_eq_zero_iff {α β : Type*}
    (p : MvPolynomial (α ⊕ β) ℤ) (x : α → ℤ) :
    (∃ z : Fin 4 × β → ℤ, eval (Sum.elim x z) (fourSquaresSubst p) = 0) ↔
      ∃ y : β → ℕ, eval (Sum.elim x (Nat.cast ∘ y)) p = 0 := by
  constructor
  · rintro ⟨z, hz⟩
    let y : β → ℕ := fun j => (∑ k : Fin 4, z (k, j) ^ 2).toNat
    refine ⟨y, ?_⟩
    rw [eval_fourSquaresSubst] at hz
    rw [← hz]
    exact congrArg (fun f => eval f p) (by
      ext (a | j)
      · rfl
      · simp only [Sum.elim_inr, Function.comp_apply, y]
        exact Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  · rintro ⟨y, hy⟩
    choose a b c d habcd using fun j : β => Nat.sum_four_squares (y j)
    let f : β → Fin 4 → ℤ := fun j => ![a j, b j, c j, d j]
    let z : Fin 4 × β → ℤ := fun ⟨k, j⟩ => f j k
    refine ⟨z, ?_⟩
    rw [eval_fourSquaresSubst, ← hy]
    exact congrArg (fun g => eval g p) (by
      ext (u | j)
      · rfl
      · simp only [Sum.elim_inr, Function.comp_apply, z, Fin.sum_univ_four, f,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        exact_mod_cast habcd j)

end MvPolynomial

namespace Dioph

/-- Every Diophantine set is cut out by an integer polynomial with finitely many integer witness
variables (using Lagrange's four-squares theorem to convert natural witnesses to integers). -/
theorem exists_fin_mvPolynomial_int.{u} {α : Type u} {S : Set (α → ℕ)} (d : Dioph S) :
    ∃ (m : ℕ) (p : MvPolynomial (α ⊕ Fin m) ℤ),
      ∀ x, x ∈ S ↔ ∃ z : Fin m → ℤ, MvPolynomial.eval (Sum.elim (Nat.cast ∘ x) z) p = 0 := by
  obtain ⟨m, q, hq⟩ := d.exists_fin_mvPolynomial
  refine ⟨4 * m, MvPolynomial.rename (Sum.map id finProdFinEquiv)
    (MvPolynomial.fourSquaresSubst q), fun x => ?_⟩
  rw [hq x]
  simp only [Sum.comp_elim]
  rw [← MvPolynomial.exists_eval_fourSquaresSubst_eq_zero_iff]
  exact (MvPolynomial.exists_eval_rename_sumMap_eq_zero_iff id (Nat.cast ∘ x)
    finProdFinEquiv.injective (MvPolynomial.fourSquaresSubst q)).symm

end Dioph
