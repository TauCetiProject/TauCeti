/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Computability.Halting
import Mathlib.Computability.Reduce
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
form `Dioph.exists_fin_mvPolynomial_int` (in `TauCeti.NumberTheory.Dioph.NormalForm`) and its
one-parameter form `REPred.exists_mvPolynomial_int` (in `TauCeti.NumberTheory.Dioph.Partrec`).
Finally the halting problem is undecidable (`ComputablePred.halting_problem`), and a decision
procedure for the polynomial family would decide it.

## Main results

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
