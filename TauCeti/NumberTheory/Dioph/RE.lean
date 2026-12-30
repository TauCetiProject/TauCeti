/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.RE
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.NumberTheory.Dioph
import Mathlib.Computability.Primrec.List
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import TauCeti.Computability.Primrec.Int
import TauCeti.Computability.Primrec.MvPolynomial
import TauCeti.Computability.RE
import TauCeti.NumberTheory.Dioph.NormalForm

/-!
# Diophantine sets are recursively enumerable

A set `S ⊆ ℕⁿ` is Diophantine when there is an integer polynomial `p` in `n + m` variables with

  `x ∈ S ↔ ∃ y ∈ ℕᵐ, p (x, y) = 0`.

For fixed `p`, whether `p (x, y) = 0` is decidable, by evaluating the polynomial, so `S` is the
projection of a computable relation: a machine searching through all `y` halts exactly on the
members of `S`. This is the easy half of the theorem of Matiyasevich, Robinson, Davis and Putnam.
The same search applies to systems of integer polynomial equations with integer witnesses;
by Hilbert's basis theorem an infinite system has the solutions of a finite one.

Evaluation of the polynomial is primitive recursive by `Primrec.mvPolynomial_eval`, and the
search over witnesses is `REPred.exists`. The finite witness block comes from the normal form
`Dioph.exists_fin_mvPolynomial`. The results are existence statements in the sense of Mathlib's
`REPred`, for one fixed set at a time; they do not assert that a program for `S` can be computed
from a description of `p`.

## Main results

* `Dioph.rePred`: a Diophantine subset of `ℕⁿ` is recursively enumerable.
* `TauCeti.rePred_exists_forall_eval_eq_zero`: the set of integer parameters for which a system
  of integer polynomial equations has an integer solution is recursively enumerable.

## References

* M. Davis, *Hilbert's tenth problem is unsolvable*, Amer. Math. Monthly 80 (1973), §8,
  Theorem 8.1 (the direction from Diophantine to recursively enumerable).
-/

public section

open MvPolynomial

/-- Evaluating a fixed integer polynomial at a point of `ℤ^(Fin n ⊕ Fin m)` is primitive
recursive in the two blocks of coordinates. -/
private theorem primrec_eval_sumElim {n m : ℕ} {R : Type*} [Primcodable R] {c : R → ℤ}
    (hc : Primrec c) (p : MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    Primrec fun xy : (Fin n → R) × (Fin m → R) => eval (c ∘ Sum.elim xy.1 xy.2) p :=
  Primrec.mvPolynomial_eval Primrec.int_add Primrec.int_mul p fun i => by
    rcases i with i | i
    · exact hc.comp (Primrec.fin_app.comp Primrec.fst (Primrec.const i))
    · exact hc.comp (Primrec.fin_app.comp Primrec.snd (Primrec.const i))

namespace Dioph

/-- **Diophantine sets are recursively enumerable.** Membership in a Diophantine subset of `ℕⁿ`
is a recursively enumerable predicate. -/
theorem rePred {n : ℕ} {S : Set (Fin n → ℕ)} (d : Dioph S) : REPred (· ∈ S) := by
  obtain ⟨m, p, hp⟩ := d.exists_fin_mvPolynomial
  have h : PrimrecPred fun xy : (Fin n → ℕ) × (Fin m → ℕ) =>
      eval (Nat.cast ∘ Sum.elim xy.1 xy.2) p = 0 :=
    Primrec.eq.comp (primrec_eval_sumElim Primrec.int_natCast p) (Primrec.const 0)
  exact (REPred.exists h.computablePred.to_re).of_eq fun x => (hp x).symm

end Dioph

namespace TauCeti

/-- **Integer Diophantine sets are recursively enumerable.** For a system of integer polynomial
equations in parameters `a ∈ ℤⁿ` and unknowns `x ∈ ℤᵐ`, the set of parameters for which the
system has an integer solution is recursively enumerable. The system may be infinite. -/
theorem rePred_exists_forall_eval_eq_zero {ι : Type*} {n m : ℕ}
    (p : ι → MvPolynomial (Fin n ⊕ Fin m) ℤ) :
    REPred fun a : Fin n → ℤ => ∃ x : Fin m → ℤ, ∀ i, eval (Sum.elim a x) (p i) = 0 := by
  -- By Hilbert's basis theorem the equations generate a finitely generated ideal, and the system
  -- has the same solutions as the finite system of its generators.
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (Ideal.span (Set.range p))
  have h : REPred fun ax : (Fin n → ℤ) × (Fin m → ℤ) =>
      ∀ q ∈ s, eval (id ∘ Sum.elim ax.1 ax.2) q = 0 :=
    REPred.forall_mem_finset fun q _ =>
      (Primrec.eq.comp (primrec_eval_sumElim Primrec.id q) (Primrec.const 0) :
        PrimrecPred _).computablePred.to_re
  have key (f : MvPolynomial (Fin n ⊕ Fin m) ℤ →+* ℤ) :
      (∀ q ∈ s, f q = 0) ↔ ∀ i, f (p i) = 0 := by
    have : ↑s ⊆ SetLike.coe (RingHom.ker f) ↔ Set.range p ⊆ SetLike.coe (RingHom.ker f) := by
      rw [← Ideal.span_le, ← Ideal.span_le, Ideal.span, hs]
    simpa [Set.subset_def] using this
  exact (REPred.exists h).of_eq fun a => exists_congr fun x => by simpa using key _

end TauCeti
