/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.Polynomial.Opposites

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.NoncommRing

/-!
# Right Euclidean division by a monic polynomial

Over an arbitrary (possibly noncommutative) ring `R`, Mathlib's `Polynomial.divByMonic` and
`Polynomial.modByMonic` perform left division `p = r + q * Q`. Transporting them along the
opposite-ring isomorphism `Polynomial.opRingEquiv : R[X]ᵐᵒᵖ ≃+* Rᵐᵒᵖ[X]` yields right Euclidean
division `p = r + Q * q` by any monic polynomial `q`, with `r.degree < q.degree`.

Specializing to `q = X - C b` gives the noncommutative right remainder theorem
`Polynomial.modByMonicRight_X_sub_C_eq_C_eval`: `p.modByMonicRight (X - C b) = C (p.eval b)` for
every `b : R`, with no centrality assumption on `b`. Thus `p = Q * (X - C b)` for some `Q` if and
only if `p.eval b = 0`.

## Main definitions

* `Polynomial.divByMonicRight`: the quotient `Q` in `p = r + Q * q` for a monic `q`.
* `Polynomial.modByMonicRight`: the remainder `r` in `p = r + Q * q` for a monic `q`.

## Main results

* `Polynomial.modByMonicRight_add_div`: `p.modByMonicRight q + p.divByMonicRight q * q = p`.
* `Polynomial.degree_modByMonicRight_lt`: for monic `q`, `(p.modByMonicRight q).degree < q.degree`.
* `Polynomial.div_modByMonicRight_unique`: uniqueness of the quotient and remainder.
* `Polynomial.coeff_divByMonicRight_X_sub_C`: explicit formula for the coefficients of
  `p.divByMonicRight (X - C b)`.
* `Polynomial.modByMonicRight_X_sub_C_eq_C_eval`: the right remainder of `p` modulo `X - C b` is
  `C (p.eval b)`.
* `Polynomial.exists_mul_X_sub_C_iff_eval_eq_zero`: `p` has `X - C b` as a right factor if and
  only if `p.eval b = 0`.
-/

public section

open MulOpposite

namespace Polynomial

variable {R : Type*} [Ring R]

section Opposites

private theorem degree_opRingEquiv (p : R[X]ᵐᵒᵖ) :
    (opRingEquiv R p).degree = (unop p).degree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have h1 : opRingEquiv R p ≠ 0 := by simpa using hp
    have h2 : unop p ≠ 0 := by simpa [unop_eq_zero_iff] using hp
    rw [degree_eq_natDegree h1, degree_eq_natDegree h2, natDegree_opRingEquiv]

private theorem monic_opRingEquiv_iff {p : R[X]ᵐᵒᵖ} :
    (opRingEquiv R p).Monic ↔ (unop p).Monic := by
  simp [Monic, leadingCoeff_opRingEquiv]

end Opposites

/-- The right quotient of `p` by a monic polynomial `q`, satisfying
`p.modByMonicRight q + p.divByMonicRight q * q = p`. -/
noncomputable def divByMonicRight (p q : R[X]) : R[X] :=
  unop ((opRingEquiv R).symm (opRingEquiv R (op p) /ₘ opRingEquiv R (op q)))

/-- The right remainder of `p` by a monic polynomial `q`, satisfying
`p.modByMonicRight q + p.divByMonicRight q * q = p`. -/
noncomputable def modByMonicRight (p q : R[X]) : R[X] :=
  unop ((opRingEquiv R).symm (opRingEquiv R (op p) %ₘ opRingEquiv R (op q)))

/-- Right Euclidean division identity for a monic divisor `q`:
`p.modByMonicRight q + p.divByMonicRight q * q = p`. -/
theorem modByMonicRight_add_div (p q : R[X]) :
    p.modByMonicRight q + p.divByMonicRight q * q = p := by
  have h := congrArg (fun x => unop ((opRingEquiv R).symm x))
    (modByMonic_add_div (opRingEquiv R (op p)) (opRingEquiv R (op q)))
  rw [map_add, map_mul, unop_add, unop_mul] at h
  simpa [modByMonicRight, divByMonicRight] using h

/-- The right remainder equals `p - p.divByMonicRight q * q`. -/
theorem modByMonicRight_eq_sub_div_mul (p q : R[X]) :
    p.modByMonicRight q = p - p.divByMonicRight q * q :=
  eq_sub_of_add_eq (modByMonicRight_add_div p q)

/-- The right remainder modulo a monic polynomial `q` has degree strictly less than `q.degree`. -/
theorem degree_modByMonicRight_lt [Nontrivial R] (p : R[X]) {q : R[X]} (hq : q.Monic) :
    (p.modByMonicRight q).degree < q.degree := by
  have hq' : (opRingEquiv R (op q)).Monic := monic_opRingEquiv_iff.mpr hq
  have hlt := degree_modByMonic_lt (opRingEquiv R (op p)) hq'
  rw [degree_opRingEquiv] at hlt
  have hmod : (p.modByMonicRight q).degree =
      (opRingEquiv R (op p) %ₘ opRingEquiv R (op q)).degree := by
    calc
      (p.modByMonicRight q).degree = (unop (op (p.modByMonicRight q))).degree := rfl
      _ = (opRingEquiv R (op (p.modByMonicRight q))).degree := (degree_opRingEquiv _).symm
      _ = (opRingEquiv R (op p) %ₘ opRingEquiv R (op q)).degree := by
        simp [modByMonicRight]
  rwa [hmod]

/-- Uniqueness of right Euclidean division by a monic polynomial. -/
theorem div_modByMonicRight_unique {p q : R[X]} (Q r : R[X]) (hq : q.Monic)
    (h : r + Q * q = p ∧ r.degree < q.degree) :
    Q = p.divByMonicRight q ∧ r = p.modByMonicRight q := by
  have hq' : (opRingEquiv R (op q)).Monic := monic_opRingEquiv_iff.mpr hq
  have h' : opRingEquiv R (op r) + opRingEquiv R (op q) * opRingEquiv R (op Q) =
      opRingEquiv R (op p) ∧
      (opRingEquiv R (op r)).degree < (opRingEquiv R (op q)).degree := by
    refine ⟨?_, ?_⟩
    · rw [← map_mul, ← op_mul, ← map_add, ← op_add, h.1]
    · simpa [degree_opRingEquiv] using h.2
  have hu := div_modByMonic_unique (opRingEquiv R (op Q)) (opRingEquiv R (op r)) hq' h'
  refine ⟨?_, ?_⟩
  · have h1 := congrArg (fun x => unop ((opRingEquiv R).symm x)) hu.1
    simpa [divByMonicRight] using h1.symm
  · have h2 := congrArg (fun x => unop ((opRingEquiv R).symm x)) hu.2
    simpa [modByMonicRight] using h2.symm

/-- Right multiplication by a monic polynomial `q` cancels with `divByMonicRight · q`. -/
@[simp]
theorem mul_divByMonicRight_cancel_right (p : R[X]) {q : R[X]} (hq : q.Monic) :
    (p * q).divByMonicRight q = p := by
  nontriviality R
  exact (div_modByMonicRight_unique p 0 hq ⟨by rw [zero_add], by
    rw [degree_zero]
    exact Ne.bot_lt fun h => hq.ne_zero (degree_eq_bot.1 h)⟩).1.symm

/-- A right multiple of a monic polynomial `q` has zero right remainder modulo `q`. -/
@[simp]
theorem mul_modByMonicRight (p : R[X]) {q : R[X]} (hq : q.Monic) :
    (p * q).modByMonicRight q = 0 := by
  rw [modByMonicRight_eq_sub_div_mul, mul_divByMonicRight_cancel_right p hq, sub_self]

/-- A monic polynomial is right-regular in `R[X]`. -/
theorem eq_of_mul_eq_mul_of_monic {p₁ p₂ q : R[X]} (hq : q.Monic) (h : p₁ * q = p₂ * q) :
    p₁ = p₂ := by
  have := congrArg (fun x => x.divByMonicRight q) h
  simpa [mul_divByMonicRight_cancel_right _ hq] using this

/-- Explicit coefficient formula for right division by `X - C b`. -/
theorem coeff_divByMonicRight_X_sub_C (p : R[X]) (b : R) (n : ℕ) :
    (p.divByMonicRight (X - C b)).coeff n =
      ∑ i ∈ Finset.Icc (n + 1) p.natDegree, p.coeff i * b ^ (i - (n + 1)) := by
  have h := coeff_divByMonic_X_sub_C (opRingEquiv R (op p)) (op b) n
  have hdeg : (opRingEquiv R (op p)).natDegree = p.natDegree := by simp [natDegree_opRingEquiv]
  have hL : (opRingEquiv R (op p) /ₘ (X - C (op b))).coeff n =
      op ((p.divByMonicRight (X - C b)).coeff n) := by
    have := coeff_opRingEquiv ((opRingEquiv R).symm (opRingEquiv R (op p) /ₘ (X - C (op b)))) n
    simpa [divByMonicRight] using this
  rw [hL, hdeg] at h
  apply op_injective
  rw [h]
  simp [← op_pow, ← op_mul]

/-- Evaluating `p * (X - C b)` on the right at `b` gives `0` over any ring `R`. -/
theorem eval_mul_X_sub_C_self (p : R[X]) (b : R) : (p * (X - C b)).eval b = 0 := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ hp₁ hp₂ => rw [add_mul, eval_add, hp₁, hp₂, add_zero]
  | monomial k a =>
    have hmul : monomial k a * (X - C b) = monomial (k + 1) a - monomial k (a * b) := by
      rw [mul_sub, monomial_mul_X, ← monomial_zero_left, monomial_mul_monomial, add_zero]
    rw [hmul, eval_sub, eval_monomial, eval_monomial, pow_succ', ← mul_assoc, sub_self]

/-- **Right remainder theorem over an arbitrary ring.** The right remainder of `p` modulo
`X - C b` is `C (p.eval b)`. -/
@[simp]
theorem modByMonicRight_X_sub_C_eq_C_eval (p : R[X]) (b : R) :
    p.modByMonicRight (X - C b) = C (p.eval b) := by
  nontriviality R
  have hd : (p.modByMonicRight (X - C b)).degree ≤ 0 :=
    Nat.WithBot.lt_one_iff_le_zero.mp <|
      (degree_modByMonicRight_lt p (monic_X_sub_C b)).trans_eq (degree_X_sub_C b)
  have he : (p.modByMonicRight (X - C b) + p.divByMonicRight (X - C b) * (X - C b)).eval b =
      p.eval b := congrArg (eval b) (modByMonicRight_add_div p (X - C b))
  rw [eq_C_of_degree_le_zero hd] at he ⊢
  rw [eval_add, eval_C, eval_mul_X_sub_C_self, add_zero] at he
  rw [he]

/-- A polynomial `p` over an arbitrary ring `R` has `X - C b` as a right factor if and only if
`p.eval b = 0`. -/
theorem exists_mul_X_sub_C_iff_eval_eq_zero (p : R[X]) (b : R) :
    (∃ Q, p = Q * (X - C b)) ↔ p.eval b = 0 := by
  refine ⟨?_, fun h => ⟨p.divByMonicRight (X - C b), ?_⟩⟩
  · rintro ⟨Q, rfl⟩
    exact eval_mul_X_sub_C_self Q b
  · have hdiv := modByMonicRight_add_div p (X - C b)
    rw [modByMonicRight_X_sub_C_eq_C_eval, h, C_0, zero_add] at hdiv
    exact hdiv.symm

/-- If `p.eval b = 0`, then `p.divByMonicRight (X - C b) * (X - C b) = p`. -/
theorem divByMonicRight_mul_X_sub_C_eq {p : R[X]} {b : R} (h : p.eval b = 0) :
    p.divByMonicRight (X - C b) * (X - C b) = p := by
  have hdiv := modByMonicRight_add_div p (X - C b)
  rwa [modByMonicRight_X_sub_C_eq_C_eval, h, C_0, zero_add] at hdiv

/-- Mapping coefficients along a ring homomorphism commutes with `divByMonicRight`. -/
theorem map_divByMonicRight {S : Type*} [Ring S] (f : R →+* S) (p : R[X]) {q : R[X]}
    (hq : q.Monic) :
    (p.divByMonicRight q).map f = (p.map f).divByMonicRight (q.map f) := by
  nontriviality S
  have hqf : (q.map f).Monic := hq.map f
  have : Nontrivial R := f.domain_nontrivial
  refine (div_modByMonicRight_unique ((p.divByMonicRight q).map f)
    ((p.modByMonicRight q).map f) hqf ⟨?_, ?_⟩).1
  · rw [← Polynomial.map_mul, ← Polynomial.map_add, modByMonicRight_add_div]
  · refine (degree_map_le).trans_lt ?_
    rw [hq.degree_map f]
    exact degree_modByMonicRight_lt p hq

end Polynomial
