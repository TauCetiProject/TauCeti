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

The shift of sequences `f : ℕ → M` in an `R`-module `M` is `LinearMap.funLeft R M Nat.succ`, which
sends `f` to `n ↦ f (n + 1)`. This file evaluates polynomials at the shift, and shows that a
polynomial whose constant coefficient kills no nonzero element of `M` kills no nonzero sequence that
vanishes for all large `n`.

## Main results

* `TauCeti.funLeft_succ_pow_apply`: `(E ^ i f) n = f (n + i)` for the shift `E`.
* `Polynomial.aeval_funLeft_succ_apply`: `(p(E) f) n = ∑ pᵢ • f (n + i)` for the shift `E`.
* `TauCeti.eq_zero_of_aeval_funLeft_succ_eq_zero`: if `p(E) f = 0`, the constant coefficient `p₀`
  satisfies `p₀ • x = 0 → x = 0` for `x : M`, and `f n = 0` for all large `n`, then `f = 0`.
-/

public section

open Finset Polynomial

namespace TauCeti

/-- The `i`-th power of the shift of sequences sends `f` to `n ↦ f (n + i)`. -/
theorem funLeft_succ_pow_apply {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    (i : ℕ) (f : ℕ → M) (n : ℕ) : (LinearMap.funLeft R M Nat.succ ^ i) f n = f (n + i) := by
  induction i generalizing n with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.funLeft_apply, ih]
    congr 1
    omega

end TauCeti

/-- A polynomial `p` in the shift of sequences sends `f` to `n ↦ ∑ pᵢ • f (n + i)`. -/
theorem Polynomial.aeval_funLeft_succ_apply {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (p : R[X]) (f : ℕ → M) (n : ℕ) : aeval (LinearMap.funLeft R M Nat.succ) p f n =
      ∑ i ∈ range (p.natDegree + 1), p.coeff i • f (n + i) := by
  simp [aeval_eq_sum_range, TauCeti.funLeft_succ_pow_apply]

namespace TauCeti

/-- The factor `X - a` acts on sequences through the shift by `f ↦ (n ↦ f (n + 1) - a • f n)`. -/
theorem aeval_funLeft_succ_X_sub_C_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (a : R) (f : ℕ → M) (n : ℕ) :
    aeval (LinearMap.funLeft R M Nat.succ) (X - C a) f n = f (n + 1) - a • f n := by
  simp [LinearMap.funLeft_apply, Module.algebraMap_end_apply]

/-- Let `p` be a polynomial over `R` whose constant coefficient `p₀` kills no nonzero element of the
`R`-module `M`: `p₀ • x = 0` implies `x = 0`. If `p`, evaluated at the shift of sequences in `M`,
kills a sequence that is zero for all large `n`, then the sequence is zero. The condition is needed:
if `p₀ • x = 0`, then `p` kills the sequence `x, 0, 0, …`. -/
theorem eq_zero_of_aeval_funLeft_succ_eq_zero {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] {p : R[X]} (hp : ∀ x : M, p.coeff 0 • x = 0 → x = 0) {f : ℕ → M} {n₀ : ℕ}
    (hf : ∀ n, n₀ ≤ n → f n = 0) (h : aeval (LinearMap.funLeft R M Nat.succ) p f = 0) : f = 0 := by
  have hall : ∀ n, 0 ≤ n → f n = 0 := by
    refine Nat.decreasingInduction (motive := fun k _ => ∀ n, k ≤ n → f n = 0)
      (fun k _ ih n hn => ?_) hf (Nat.zero_le n₀)
    obtain rfl | hn := hn.eq_or_lt
    · have hk := congrFun h k
      rw [aeval_funLeft_succ_apply, sum_range_succ', sum_eq_zero fun i _ => ?_] at hk
      · exact hp _ (by simpa using hk)
      · rw [ih _ (by omega), smul_zero]
    · exact ih n hn
  exact funext fun n => hall n n.zero_le

end TauCeti
