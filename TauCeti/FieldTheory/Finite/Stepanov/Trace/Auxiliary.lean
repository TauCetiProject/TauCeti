/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.FieldTheory.Finite.Trace
import Mathlib.Data.Nat.ModEq

/-!
# Nonvanishing of the relative trace auxiliary polynomial

In an extension of order `Q = q k` over a field of order `q`, the trace polynomial of a
degree-`m` polynomial has degree `m k`. If `m` is coprime to `q`, its first `q` powers
have distinct leading degrees modulo `Q`. Multiplying by polynomials of degree below `k`
and powers of `X^Q` preserves this separation. This gives the nonvanishing step of
Stepanov interpolation for Artin–Schreier curves.
-/

public section

open Finset
open scoped Polynomial

namespace Polynomial

/-- The polynomial whose values are the relative traces of the values of `f`. -/
noncomputable def frobeniusTracePoly {R : Type*} [Semiring R] (q n : ℕ) (f : R[X]) : R[X] :=
  ∑ i ∈ range n, f ^ (q ^ i)

/-- Write the trace polynomial as the sum of the Frobenius powers. -/
theorem frobeniusTracePoly_eq_sum {R : Type*} [Semiring R] (q n : ℕ) (f : R[X]) :
    frobeniusTracePoly q n f = ∑ i ∈ range n, f ^ (q ^ i) := by
  simp [frobeniusTracePoly]

/-- Evaluation of the Frobenius sum gives the relative field trace. -/
theorem eval_frobeniusTracePoly {F E : Type*} [Field F] [Field E] [Finite E] [Algebra F E]
    (f : E[X]) (x : E) :
    (frobeniusTracePoly (Nat.card F) (Module.finrank F E) f).eval x =
      algebraMap F E (Algebra.trace F E (f.eval x)) := by
  simp only [frobeniusTracePoly, eval_finsetSum, eval_pow, FiniteField.algebraMap_trace_eq_sum_pow]

/-- The last summand has strictly largest degree. -/
theorem natDegree_frobeniusTracePoly_succ {R : Type*} [CommRing R] [IsDomain R] {q : ℕ}
    (hq : 1 < q) (n : ℕ) {f : R[X]} (hf : 0 < f.natDegree) :
    (frobeniusTracePoly q (n + 1) f).natDegree = q ^ n * f.natDegree := by
  induction n with
  | zero => simp [frobeniusTracePoly]
  | succ n ih =>
    rw [frobeniusTracePoly, sum_range_succ, ← frobeniusTracePoly]
    rw [natDegree_add_eq_right_of_natDegree_lt, natDegree_pow]
    rw [ih, natDegree_pow]
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right hq (Nat.lt_succ_self n)) hf

/-- The quotient by `k` records the leading block, then reduction modulo `q` recovers
the index of the trace power. -/
private theorem trace_block_injective {q k m i i' j j' r r' : ℕ}
    (hk : 0 < k) (hm : q.Coprime m) (hi : i < q) (hi' : i' < q)
    (hr : r < k) (hr' : r' < k)
    (he : r + (i * m + j * q) * k = r' + (i' * m + j' * q) * k) :
    i = i' ∧ j = j' := by
  have h := congrArg (fun z ↦ z / k) he
  simp only [Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr',
    zero_add] at h
  have hd : i * m ≡ i' * m [MOD q] := by
    simpa [Nat.ModEq] using congrArg (fun z ↦ z % q) h
  have heq := (Nat.ModEq.cancel_right_of_coprime hm hd).eq_of_lt_of_lt hi hi'
  subst i'
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h)⟩

/-- Under the degree budget, the terms of the auxiliary polynomial cannot cancel.
The coefficient ring only needs to be a domain. -/
theorem sum_mul_pow_trace_mul_X_pow_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    {q k m J : ℕ} (hk : 0 < k) (hm : q.Coprime m) {T : R[X]} (hT : T ≠ 0)
    (hd : T.natDegree = m * k) (B : Fin q × Fin J → R[X])
    (hB : ∀ u, (B u).natDegree < k) :
    (∑ u : Fin q × Fin J, B u * T ^ (u.1 : ℕ) * X ^ ((u.2 : ℕ) * (q * k))) = 0 ↔
      ∀ u, B u = 0 := by
  classical
  let P (u : Fin q × Fin J) := B u * T ^ (u.1 : ℕ) * X ^ ((u.2 : ℕ) * (q * k))
  have hP (u) : P u ≠ 0 ↔ B u ≠ 0 := by simp [P, hT]
  have hdeg (u) (hu : P u ≠ 0) :
      (P u).natDegree = (B u).natDegree + ((u.1 : ℕ) * m + (u.2 : ℕ) * q) * k := by
    dsimp only [P]
    rw [natDegree_mul (mul_ne_zero ((hP u).mp hu) (pow_ne_zero _ hT)) (pow_ne_zero _ X_ne_zero),
      natDegree_mul ((hP u).mp hu) (pow_ne_zero _ hT), natDegree_pow, natDegree_X_pow, hd]
    ring
  constructor
  · intro hz u
    by_contra hu
    have hsum := degree_sum_eq_of_disjoint P univ (by
      intro a ha b hb hab heq
      have h := congrArg (WithBot.unbotD 0) heq
      simp only [Function.comp_apply, degree_eq_natDegree ha.2, degree_eq_natDegree hb.2] at h
      rw [hdeg a ha.2, hdeg b hb.2] at h
      obtain ⟨h₁, h₂⟩ := trace_block_injective hk hm a.1.isLt b.1.isLt (hB a) (hB b) h
      exact hab (Prod.ext (Fin.ext h₁) (Fin.ext h₂)))
    have hle := Finset.le_sup (s := (univ : Finset (Fin q × Fin J))) (f := fun v ↦ (P v).degree)
      (mem_univ u)
    have hz' : ∑ v, P v = 0 := hz
    rw [← hsum, hz', degree_zero, le_bot_iff, degree_eq_bot] at hle
    exact (hP u).mpr hu hle
  · intro hz
    simp [hz]

end Polynomial
