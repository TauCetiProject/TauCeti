/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Pi

/-!
# Polynomials in the shift of sequences

The shift of sequences `f : ℕ → R` is `LinearMap.funLeft R R Nat.succ`, which sends `f` to
`n ↦ f (n + 1)`. This file evaluates polynomials at the shift, and shows that a polynomial whose
constant coefficient is a unit is injective on the sequences that vanish for all large `n`.

## Main results

* `TauCeti.aeval_funLeft_succ_apply`: `(p(E) f) n = ∑ pᵢ f (n + i)` for the shift `E`.
* `TauCeti.eq_zero_of_aeval_funLeft_succ_eq_zero`: if `p(E) f = 0`, the constant coefficient of `p`
  is a unit, and `f n = 0` for all large `n`, then `f = 0`.
-/

public section

namespace TauCeti

open Finset Polynomial

/-- A polynomial `p` in the shift of sequences sends `f` to `n ↦ ∑ pᵢ f (n + i)`. -/
theorem aeval_funLeft_succ_apply {R : Type*} [CommSemiring R] (p : R[X]) (f : ℕ → R) (n : ℕ) :
    aeval (LinearMap.funLeft R R Nat.succ) p f n =
      ∑ i ∈ range (p.natDegree + 1), p.coeff i * f (n + i) := by
  have hpow (i n : ℕ) : (LinearMap.funLeft R R Nat.succ ^ i) f n = f (n + i) := by
    induction i generalizing n with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', mul_apply_eq_comp, LinearMap.funLeft_apply, ih]
      congr 1
      omega
  simp [aeval_eq_sum_range, hpow]

/-- The factor `X - a` acts on sequences through the shift by `f ↦ (n ↦ f (n + 1) - a f n)`. -/
theorem aeval_funLeft_succ_X_sub_C {R : Type*} [CommRing R] (a : R) (f : ℕ → R) (n : ℕ) :
    aeval (LinearMap.funLeft R R Nat.succ) (X - C a) f n = f (n + 1) - a * f n := by
  simp [LinearMap.funLeft_apply, Module.algebraMap_end_apply]

/-- Let `p` be a polynomial whose constant coefficient is a unit. If `p`, evaluated at the shift of
sequences, kills a sequence that is zero for all large `n`, then the sequence is zero. The unit is
needed: `X` kills the sequence `1, 0, 0, …`. -/
theorem eq_zero_of_aeval_funLeft_succ_eq_zero {R : Type*} [CommSemiring R] {p : R[X]}
    (hp : IsUnit (p.coeff 0)) {f : ℕ → R} {n₀ : ℕ} (hf : ∀ n, n₀ ≤ n → f n = 0)
    (h : aeval (LinearMap.funLeft R R Nat.succ) p f = 0) : f = 0 := by
  have hall : ∀ n, 0 ≤ n → f n = 0 := by
    refine Nat.decreasingInduction (motive := fun k _ => ∀ n, k ≤ n → f n = 0)
      (fun k _ ih n hn => ?_) hf (Nat.zero_le n₀)
    obtain rfl | hn := hn.eq_or_lt
    · have hk := congrFun h k
      rw [aeval_funLeft_succ_apply, sum_range_succ', sum_eq_zero fun i _ => ?_] at hk
      · exact hp.mul_right_eq_zero.1 (by simpa using hk)
      · rw [ih _ (by omega), mul_zero]
    · exact ih n hn
  exact funext fun n => hall n n.zero_le

end TauCeti
