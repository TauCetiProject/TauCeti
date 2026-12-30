/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.Halting
public import Mathlib.NumberTheory.Dioph
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Computability.Reduce
import Mathlib.NumberTheory.SumFourSquares
import TauCeti.NumberTheory.Dioph.NormalForm
import TauCeti.NumberTheory.Dioph.Partrec

/-!
# Hilbert's tenth problem over the integers is undecidable

There is a single integer polynomial `p(t, x₁, …, xₙ)` such that no algorithm decides, given an
integer `a`, whether `p(a, x) = 0` has a solution `x ∈ ℤⁿ` (`TauCeti.hilbert_tenth_integers`).
The polynomial can be chosen so that the question stays undecidable for natural numbers `a`
(`TauCeti.hilbert_tenth_natCast`).

The argument combines three facts. By the `REPred → Dioph` direction of the theorem of
Matiyasevich, Robinson, Davis and Putnam (`REPred.dioph_nat`), the halting set is cut out by an
integer polynomial with natural witnesses. By Lagrange's four squares theorem
(`Nat.sum_four_squares`) the natural numbers are exactly the sums of four integer squares, so
each natural witness may be replaced by four integer ones
(`MvPolynomial.exists_eval_aeval_sum_sq_eq_zero_iff`); this yields the integer-witness normal
form `Dioph.exists_fin_mvPolynomial_int` and its one-parameter form
`REPred.exists_mvPolynomial_int`. Finally the halting problem is undecidable
(`ComputablePred.halting_problem`), and a decision procedure for the polynomial family would
decide it.

## Main results

* `MvPolynomial.exists_eval_aeval_sum_sq_eq_zero_iff`: substituting a sum of four squares of new
  integer variables for each witness variable turns natural witnesses into integer ones.
* `Dioph.exists_fin_mvPolynomial_int`: a Diophantine set of natural tuples is cut out by an
  integer polynomial with finitely many integer witnesses.
* `REPred.exists_mvPolynomial_int`: a recursively enumerable predicate on `ℕ` is the solvability
  in integers of a one-parameter integer polynomial family.
* `TauCeti.hilbert_tenth_natCast`, `TauCeti.hilbert_tenth_integers`: integer solvability of a
  fixed one-parameter integer polynomial family is not computable, as a predicate of a natural
  or of an integer parameter.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §7,
  Theorems 7.2–7.4, and §8, Theorem 8.1.
* B. Poonen, *Undecidability in number theory*, Notices Amer. Math. Soc. 55 (2008), section
  *Negative answer to H10*.
-/

public section

open MvPolynomial

namespace MvPolynomial

variable {σ τ : Type*}

/-- Evaluating after substituting the sum of four squares `∑ k, X (j, k) ^ 2` for each witness
variable `j` is evaluating at the sums of squares of the new witness values. -/
private theorem eval_aeval_sum_sq (x : σ → ℤ) (z : τ × Fin 4 → ℤ)
    (p : MvPolynomial (σ ⊕ τ) ℤ) :
    eval (Sum.elim x z)
        (aeval (Sum.elim (X ∘ Sum.inl) fun j ↦ ∑ k, X (Sum.inr (j, k)) ^ 2) p) =
      eval (Sum.elim x fun j ↦ ∑ k, z (j, k) ^ 2) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp]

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

universe u

variable {α : Type u} {S : Set (α → ℕ)}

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

namespace REPred

/-- **One-parameter integer Diophantine form.** A recursively enumerable predicate `P` on `ℕ`
is the solvability in integers of a one-parameter integer polynomial family: there is
`q ∈ ℤ[t, x₁, …, xₙ]` with `P a ↔ ∃ x ∈ ℤⁿ, q(a, x) = 0` for every `a : ℕ`. -/
theorem exists_mvPolynomial_int {P : ℕ → Prop} (hP : REPred P) :
    ∃ (n : ℕ) (q : MvPolynomial (Fin (n + 1)) ℤ),
      ∀ a : ℕ, P a ↔ ∃ x : Fin n → ℤ, eval (Fin.cons (a : ℤ) x) q = 0 := by
  obtain ⟨n, q, hq⟩ := (dioph_nat (S := Set.ofPred P) hP).exists_fin_mvPolynomial_int
  refine ⟨n, rename (Sum.elim (fun _ ↦ 0) Fin.succ) q, fun a ↦ (hq ![a]).trans ?_⟩
  have (x : Fin n → ℤ) : (Fin.cons (a : ℤ) x : Fin (n + 1) → ℤ) ∘
      Sum.elim (fun _ ↦ 0) Fin.succ = Sum.elim (Nat.cast ∘ ![a]) x := by
    ext (i | j)
    · simp [Fin.fin_one_eq_zero i]
    · simp
  simp [eval_rename, this]

end REPred

namespace TauCeti

/-- **Hilbert's tenth problem over `ℤ` is undecidable, natural parameters.** There is one integer
polynomial family `p(a, x₁, …, xₙ)` whose integer solvability is not a computable predicate of
the natural parameter `a`. -/
theorem hilbert_tenth_natCast :
    ∃ (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℤ),
      ¬ ComputablePred fun a : ℕ ↦ ∃ x : Fin n → ℤ, eval (Fin.cons (a : ℤ) x) p = 0 := by
  open Nat.Partrec in
  obtain ⟨n, p, hp⟩ := (Code.eval_part.comp (Computable.ofNat Code)
    (Computable.const 0)).dom_re.exists_mvPolynomial_int
  refine ⟨n, p, fun h ↦ ComputablePred.halting_problem 0 ?_⟩
  refine ComputablePred.computable_of_manyOneReducible
    ⟨Encodable.encode, Computable.encode, fun c ↦ ?_⟩ h
  rw [← hp, Denumerable.ofNat_encode]

/-- **Hilbert's tenth problem over `ℤ` is undecidable.** There is one integer polynomial family
`p(a, x₁, …, xₙ)` whose integer solvability is not a computable predicate of the integer
parameter `a`. -/
theorem hilbert_tenth_integers :
    ∃ (n : ℕ) (p : MvPolynomial (Fin (n + 1)) ℤ),
      ¬ ComputablePred fun a : ℤ ↦ ∃ x : Fin n → ℤ, eval (Fin.cons a x) p = 0 := by
  obtain ⟨n, p, hp⟩ := hilbert_tenth_natCast
  refine ⟨n, p, fun h ↦ hp (ComputablePred.computable_of_manyOneReducible
    ⟨((↑) : ℕ → ℤ), ?_, fun _ ↦ Iff.rfl⟩ h)⟩
  -- Mathlib encodes `ℤ` through `Equiv.intEquivNat`, which sends `(m : ℤ)` to `2 * m` by
  -- definition, so the cast is computable.
  exact (Primrec.encode_iff.1
    ((Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun _ ↦ rfl)).to_comp

end TauCeti
