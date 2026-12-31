/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.Sum
public import TauCeti.NumberTheory.Dioph.MvPolynomial
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.Algebra.MvPolynomial.Eval

/-!
# The finite normal form of Diophantine sets

Mathlib's `Dioph S`, for `S ⊆ ℕ^α`, asks for a witness type `β` in the universe of `α` and a
native polynomial function `p : Poly (α ⊕ β)` such that `x ∈ S` exactly when `p (x, y) = 0` for
some `y : β → ℕ`. The witness type may be infinite. This file shows that `S` is Diophantine
exactly when it is cut out by an integer polynomial `p : MvPolynomial (α ⊕ Fin m) ℤ` with
finitely many witnesses:

  `x ∈ S ↔ ∃ y : Fin m → ℕ, p (x, y) = 0`,

the evaluation taking place at the integer casts of `x` and `y`. The input type `α` is
arbitrary, possibly infinite, and the input variables are never renamed. Effective coding of
such polynomials, which the theorem of Matiyasevich, Robinson, Davis and Putnam needs, works with
this finite syntax.

The proof passes from `Poly` to `MvPolynomial` by `MvPolynomial.polyEquiv`, keeps only the
finitely many witness variables the polynomial involves (Mathlib's
`MvPolynomial.exists_fin_right_rename`) and transports roots along the injective renaming of
witnesses (`MvPolynomial.exists_eval_rename_sumMap_eq_zero_iff`). The normal form is an existence
statement; it gives no procedure recovering `m` or `p` from a proof of `Dioph S`.

By Lagrange's four squares theorem (`Nat.sum_four_squares`) the natural numbers are exactly the
sums of four integer squares, so each natural witness may be replaced by four integer ones
(`MvPolynomial.exists_eval_aeval_sum_sq_eq_zero_iff`). This gives the integer-witness normal form
`Dioph.exists_fin_mvPolynomial_int`, the form in which Hilbert's tenth problem over `ℤ` is posed.

## Main results

* `Dioph.exists_fin_mvPolynomial`: a Diophantine set has a finite integer polynomial normal
  form.
* `Dioph.of_mvPolynomial`: conversely, a set cut out by an integer polynomial with witnesses of
  any type, in any universe, is Diophantine.
* `TauCeti.dioph_iff_exists_fin_mvPolynomial`: the finite normal form characterizes `Dioph`.
* `MvPolynomial.exists_eval_aeval_sum_sq_eq_zero_iff`: substituting a sum of four squares of new
  integer variables for each witness variable turns natural witnesses into integer ones.
* `Dioph.exists_fin_mvPolynomial_int`: a Diophantine set of natural tuples is cut out by an
  integer polynomial with finitely many integer witnesses.

## References

* B. Poonen, *Undecidability in number theory*, Notices Amer. Math. Soc. 55 (2008),
  Definition 1 and footnote 4.
* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §8,
  Theorem 8.1 (natural witnesses as sums of four squares).
* The statement follows C. Freer's Lean development *hilbert10*, file `NormalForm.lean`
  (`dioph_iff_exists_fin_mvPolynomial`).
-/

public section

open MvPolynomial

universe u

variable {α : Type u} {S : Set (α → ℕ)}

namespace Dioph

/-- A Diophantine set is cut out by an integer polynomial with finitely many witness
variables. -/
theorem exists_fin_mvPolynomial (d : Dioph S) :
    ∃ (m : ℕ) (p : MvPolynomial (α ⊕ Fin m) ℤ),
      ∀ x, x ∈ S ↔ ∃ y : Fin m → ℕ, eval (Nat.cast ∘ Sum.elim x y) p = 0 := by
  obtain ⟨β, p, hp⟩ := d
  obtain ⟨m, f, hf, q, hq⟩ := exists_fin_right_rename ((polyEquiv _).symm p)
  refine ⟨m, q, fun x ↦ (hp x).trans ?_⟩
  simp only [Sum.comp_elim]
  rw [← exists_eval_rename_sumMap_eq_zero_iff Nat.cast _ hf, ← hq]
  simp only [← Sum.comp_elim, eval_polyEquiv_symm]

/-- A set cut out by an integer polynomial, with natural witnesses indexed by any type `β` in
any universe, is Diophantine. -/
theorem of_mvPolynomial {β : Type*} (p : MvPolynomial (α ⊕ β) ℤ)
    (hp : ∀ x, x ∈ S ↔ ∃ y : β → ℕ, eval (Nat.cast ∘ Sum.elim x y) p = 0) : Dioph S := by
  obtain ⟨m, f, hf, q, rfl⟩ := exists_fin_right_rename p
  refine ⟨ULift.{u} (Fin m), toPoly (rename (Sum.map id ULift.up) q), fun x ↦ (hp x).trans ?_⟩
  simp only [toPoly_apply, Sum.comp_elim]
  rw [exists_eval_rename_sumMap_eq_zero_iff Nat.cast _ hf,
    exists_eval_rename_sumMap_eq_zero_iff Nat.cast _ ULift.up_injective]

end Dioph

namespace MvPolynomial

variable {σ τ : Type*}

/-- Evaluating after substituting the sum of four squares `∑ k, X (j, k) ^ 2` for each witness
variable `j` is evaluating at the sums of squares of the new witness values. -/
private theorem eval_aeval_sum_sq (x : σ → ℤ) (z : τ × Fin 4 → ℤ)
    (p : MvPolynomial (σ ⊕ τ) ℤ) :
    eval (Sum.elim x z)
        (aeval (Sum.elim (X ∘ Sum.inl) fun j ↦ ∑ k, X (Sum.inr (j, k)) ^ 2) p) =
      eval (Sum.elim x fun j ↦ ∑ k, z (j, k) ^ 2) p := by
  refine (comp_aeval_apply_int (eval (Sum.elim x z)) _ p).trans ?_
  rw [Sum.comp_elim]
  simp [Function.comp_def]

/-- **Natural witnesses as sums of four integer squares.** An integer polynomial `p(x, y)` has a
root with natural witnesses `y` exactly when the polynomial obtained by substituting
`∑ k, z (j, k) ^ 2` for each witness `y j` has a root with integer witnesses `z`. The parameters
`x` are arbitrary integers. -/
theorem exists_eval_aeval_sum_sq_eq_zero_iff (x : σ → ℤ) (p : MvPolynomial (σ ⊕ τ) ℤ) :
    (∃ z : τ × Fin 4 → ℤ, eval (Sum.elim x z)
        (aeval (Sum.elim (X ∘ Sum.inl) fun j ↦ ∑ k, X (Sum.inr (j, k)) ^ 2) p) = 0) ↔
      ∃ y : τ → ℕ, eval (Sum.elim x (Nat.cast ∘ y)) p = 0 := by
  simp only [eval_aeval_sum_sq]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨fun j ↦ (∑ k, z (j, k) ^ 2).toNat, ?_⟩
    convert hz using 3
    ext (i | j)
    · rfl
    · exact Int.toNat_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  · rintro ⟨y, hy⟩
    have (n : ℕ) : ∃ w : Fin 4 → ℤ, ∑ k, w k ^ 2 = n := by
      obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
      exact ⟨![a, b, c, d], by simp [Fin.sum_univ_four, ← h]⟩
    choose w hw using this
    refine ⟨fun jk ↦ w (y jk.1) jk.2, ?_⟩
    simpa [hw, Function.comp_def] using hy

end MvPolynomial

namespace Dioph

/-- **Integer-witness normal form.** A Diophantine set `S ⊆ ℕ^α` is cut out by an integer
polynomial with finitely many *integer* witnesses: `x ∈ S` exactly when `p (x, y) = 0` for some
`y : Fin m → ℤ`. -/
theorem exists_fin_mvPolynomial_int (d : Dioph S) :
    ∃ (m : ℕ) (p : MvPolynomial (α ⊕ Fin m) ℤ),
      ∀ x, x ∈ S ↔ ∃ y : Fin m → ℤ, eval (Sum.elim (Nat.cast ∘ x) y) p = 0 := by
  obtain ⟨m, p, hp⟩ := d.exists_fin_mvPolynomial
  obtain ⟨k, f, hf, q, hq⟩ := exists_fin_right_rename
    (aeval (R := ℤ) (S₁ := MvPolynomial (α ⊕ Fin m × Fin 4) ℤ)
      (Sum.elim (X ∘ Sum.inl) fun j ↦ ∑ i, X (Sum.inr (j, i)) ^ 2) p)
  refine ⟨k, q, fun x ↦ ?_⟩
  simp only [hp, Sum.comp_elim]
  rw [← exists_eval_aeval_sum_sq_eq_zero_iff, hq]
  exact exists_eval_rename_sumMap_eq_zero_iff id _ hf q

end Dioph

namespace TauCeti

/-- **Finite Diophantine normal form.** A set `S ⊆ ℕ^α` is Diophantine exactly when it is cut
out by an integer polynomial with finitely many natural witnesses. -/
theorem dioph_iff_exists_fin_mvPolynomial :
    Dioph S ↔ ∃ (m : ℕ) (p : MvPolynomial (α ⊕ Fin m) ℤ),
      ∀ x, x ∈ S ↔ ∃ y : Fin m → ℕ, eval (Nat.cast ∘ Sum.elim x y) p = 0 :=
  ⟨Dioph.exists_fin_mvPolynomial, fun ⟨_, p, hp⟩ ↦ Dioph.of_mvPolynomial p hp⟩

end TauCeti
