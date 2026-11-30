/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Finset.Range

import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Lower-triangular linear recurrences on `ℕ`

This file defines `TauCeti.triangularSolve`, the canonical solution to a lower-triangular linear
recurrence over a division ring `𝕜`:

`q s * x s + ∑ k ∈ Finset.range s, K s k * x k + e s = 0`

outside a decidable boundary predicate `p : ℕ → Prop`, with prescribed values `x s = v s` whenever
`p s` holds. At any index `s` with `¬ p s`, `triangularSolve` sets
`x s = -(q s)⁻¹ * ((∑ k ∈ Finset.range s, K s k * x k) + e s)` (evaluating to `0` via Lean's
totalized inverse when `q s = 0`).

## Main results

* `TauCeti.triangularSolve`: recursive solver for a lower-triangular linear recurrence with
  prescribed boundary values on `p`.
* `TauCeti.triangularSolve_of_mem`, `TauCeti.triangularSolve_of_notMem`: equational unfolding on
  and off `p`.
* `TauCeti.triangularSolve_spec`: `triangularSolve` satisfies
  `q s * x s = -∑ k ∈ range s, K s k * x k - e s` whenever `¬ p s` and `q s ≠ 0`.
* `TauCeti.triangularSolve_congr_lt`: agreement below a bound `M` when the recurrence data agree
  below `M`.
* `TauCeti.eq_of_triangular_lt`, `TauCeti.eq_of_triangular`: bounded and global uniqueness of
  solutions to the recurrence when `q s ≠ 0` off `p`.
-/

public section

open Finset

namespace TauCeti

section DivisionRing

variable {𝕜 : Type*} [DivisionRing 𝕜]

/-- Canonical solution `x : ℕ → 𝕜` to the lower-triangular linear recurrence
`q s * x s + ∑ k ∈ range s, K s k * x k + e s = 0` for `¬ p s`, with boundary values `x s = v s`
when `p s` holds. -/
def triangularSolve (q : ℕ → 𝕜) (K : ℕ → ℕ → 𝕜) (e : ℕ → 𝕜)
    (p : ℕ → Prop) [DecidablePred p] (v : ℕ → 𝕜) (s : ℕ) : 𝕜 :=
  if p s then v s
  else -(q s)⁻¹ *
    ((∑ k ∈ (range s).attach, K s k.val * triangularSolve q K e p v k.val) + e s)
termination_by s
decreasing_by exact mem_range.mp k.property

/-- Boundary evaluation of `triangularSolve` at indices satisfying `p`. -/
theorem triangularSolve_of_mem {q : ℕ → 𝕜} {K : ℕ → ℕ → 𝕜} {e : ℕ → 𝕜}
    {p : ℕ → Prop} [DecidablePred p] {v : ℕ → 𝕜} {s : ℕ} (hs : p s) :
    triangularSolve q K e p v s = v s := by
  rw [triangularSolve]; simp [hs]

/-- Recursive unfolding of `triangularSolve` at indices not satisfying `p`. -/
theorem triangularSolve_of_notMem {q : ℕ → 𝕜} {K : ℕ → ℕ → 𝕜} {e : ℕ → 𝕜}
    {p : ℕ → Prop} [DecidablePred p] {v : ℕ → 𝕜} {s : ℕ} (hs : ¬ p s) :
    triangularSolve q K e p v s =
      -(q s)⁻¹ * ((∑ k ∈ range s, K s k * triangularSolve q K e p v k) + e s) := by
  conv_lhs => rw [triangularSolve]
  simp only [hs, ↓reduceIte]
  rw [Finset.sum_attach (range s) fun k => K s k * triangularSolve q K e p v k]

/-- Whenever `¬ p s` and `q s ≠ 0`, `triangularSolve` satisfies the cleared-denominator recurrence
`q s * x s = -∑ k ∈ range s, K s k * x k - e s`. -/
theorem triangularSolve_spec {q : ℕ → 𝕜} {K : ℕ → ℕ → 𝕜} {e : ℕ → 𝕜}
    {p : ℕ → Prop} [DecidablePred p] {v : ℕ → 𝕜} {s : ℕ} (hs : ¬ p s) (hq : q s ≠ 0) :
    q s * triangularSolve q K e p v s =
      -(∑ k ∈ range s, K s k * triangularSolve q K e p v k) - e s := by
  rw [triangularSolve_of_notMem hs, neg_mul, mul_neg, ← mul_assoc, mul_inv_cancel₀ hq, one_mul,
    neg_add, sub_eq_add_neg]

/-- Two instances of `triangularSolve` agree at every `s < M` if their predicates, boundary values,
diagonal coefficients, off-diagonal kernels, and forcing terms agree below `M`. -/
theorem triangularSolve_congr_lt {q₁ q₂ : ℕ → 𝕜} {K₁ K₂ : ℕ → ℕ → 𝕜}
    {e₁ e₂ : ℕ → 𝕜} {p₁ p₂ : ℕ → Prop} [DecidablePred p₁] [DecidablePred p₂]
    {v₁ v₂ : ℕ → 𝕜} {M : ℕ}
    (hq : ∀ s < M, ¬ p₁ s → q₁ s = q₂ s)
    (hK : ∀ s < M, ¬ p₁ s → ∀ k < s, K₁ s k = K₂ s k)
    (hp : ∀ s < M, p₁ s ↔ p₂ s)
    (hv : ∀ s < M, p₁ s → v₁ s = v₂ s)
    (he : ∀ s < M, ¬ p₁ s → e₁ s = e₂ s)
    {s : ℕ} (hs : s < M) :
    triangularSolve q₁ K₁ e₁ p₁ v₁ s = triangularSolve q₂ K₂ e₂ p₂ v₂ s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hs1 : p₁ s
    · have hs2 : p₂ s := (hp s hs).mp hs1
      rw [triangularSolve_of_mem hs1, triangularSolve_of_mem hs2, hv s hs hs1]
    · have hs2 : ¬ p₂ s := fun h => hs1 ((hp s hs).mpr h)
      rw [triangularSolve_of_notMem hs1, triangularSolve_of_notMem hs2,
        hq s hs hs1, he s hs hs1]
      congr 2
      exact sum_congr rfl fun k hk => by
        have hk' : k < s := mem_range.mp hk
        rw [hK s hs hs1 k hk', ih k hk' (hk'.trans hs)]

/-- Bounded uniqueness: any sequence `a` agreeing with `v` on `p` below `M` and solving
`q s * a s + ∑ k ∈ range s, K s k * a k + e s = 0` with `q s ≠ 0` off `p` below `M` agrees with
`triangularSolve q K e p v` below `M`. -/
theorem eq_of_triangular_lt {q : ℕ → 𝕜} {K : ℕ → ℕ → 𝕜} {e : ℕ → 𝕜}
    {p : ℕ → Prop} [DecidablePred p] {v a : ℕ → 𝕜} {M : ℕ}
    (hq : ∀ s < M, ¬ p s → q s ≠ 0)
    (ha_mem : ∀ s < M, p s → a s = v s)
    (ha_notMem : ∀ s < M, ¬ p s → q s * a s + ∑ k ∈ range s, K s k * a k + e s = 0)
    {s : ℕ} (hs : s < M) :
    a s = triangularSolve q K e p v s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    by_cases hps : p s
    · rw [ha_mem s hs hps, triangularSolve_of_mem hps]
    · have hqs : q s ≠ 0 := hq s hs hps
      refine mul_left_cancel₀ hqs ?_
      rw [triangularSolve_spec hps hqs]
      have hsum : (∑ k ∈ range s, K s k * a k) =
          ∑ k ∈ range s, K s k * triangularSolve q K e p v k :=
        sum_congr rfl fun k hk => by rw [ih k (mem_range.mp hk) ((mem_range.mp hk).trans hs)]
      have heq := ha_notMem s hs hps
      rw [hsum, add_assoc] at heq
      rw [eq_neg_of_add_eq_zero_left heq, neg_add, sub_eq_add_neg]

/-- Global uniqueness: any sequence `a` agreeing with `v` on `p` and solving
`q s * a s + ∑ k ∈ range s, K s k * a k + e s = 0` with `q s ≠ 0` off `p` equals
`triangularSolve q K e p v`. -/
theorem eq_of_triangular {q : ℕ → 𝕜} {K : ℕ → ℕ → 𝕜} {e : ℕ → 𝕜}
    {p : ℕ → Prop} [DecidablePred p] {v a : ℕ → 𝕜}
    (hq : ∀ s, ¬ p s → q s ≠ 0)
    (ha_mem : ∀ s, p s → a s = v s)
    (ha_notMem : ∀ s, ¬ p s → q s * a s + ∑ k ∈ range s, K s k * a k + e s = 0) :
    a = triangularSolve q K e p v :=
  funext fun s => eq_of_triangular_lt (M := s + 1)
    (fun t _ => hq t) (fun t _ => ha_mem t) (fun t _ => ha_notMem t) (Nat.lt_succ_self s)

end DivisionRing

end TauCeti
