/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Inversion of lower-triangular transforms of sequences

Let `v` be a lower-triangular array indexed by `ℕ × ℕ` and `u` an array with `u v = 1` on and
below the diagonal, as infinite matrices. If a sequence `b` is the transform
`bₙ = ∑_{k ≤ n} v(n, k) aₖ` of a sequence `a`, then `a` is recovered as
`aₙ = ∑_{k ≤ n} u(n, k) bₖ`. Stirling inversion, `TauCeti.forall_eq_sum_stirlingSecond_iff`, is an
instance.

A lower-triangular system `qₛ bₛ + ∑_{k < s} K(s, k) bₖ + eₛ = 0` over a field is solved by forward
substitution at the indices with `qₛ ≠ 0`; at the indices with `qₛ = 0` the value of `bₛ` is free
and is prescribed instead. Frobenius recursions for linear differential equations are of this
form, with `qₛ` the indicial value at the shifted exponent.

## Main results

* `Finset.eq_sum_of_eq_sum_of_lowerTriangular`: the inversion formula.
* `TauCeti.triangularSolve`: the forward-substitution solution with prescribed values `vₛ` at the
  indices with `qₛ = 0`, characterized by `TauCeti.triangularSolve_spec` and
  `TauCeti.triangularSolve_of_eq_zero`, with defining recursion `TauCeti.triangularSolve_eq`.
* `TauCeti.eq_triangularSolve`: every solution of the system taking the prescribed values is
  `TauCeti.triangularSolve`.
* `TauCeti.eq_of_triangular`: two solutions with the same forcing terms below an index agree below
  it once they agree at the indices with `qⱼ = 0`.
-/

public section

namespace Finset

/-- **Inversion for a pair of lower-triangular arrays**: if `∑_{k ≤ n} u(n, k) v(k, m) = δₙₘ` for
`m ≤ n` and `v(k, j) = 0` for `k < j`, then `bₙ = ∑_{k ≤ n} v(n, k) aₖ` for all `n` gives
`aₙ = ∑_{k ≤ n} u(n, k) bₖ` for all `n`. -/
theorem eq_sum_of_eq_sum_of_lowerTriangular {R : Type*} [Semiring R] {u v : ℕ → ℕ → R}
    (hv : ∀ k j, k < j → v k j = 0)
    (huv : ∀ n m, m ≤ n → ∑ k ∈ range (n + 1), u n k * v k m = if n = m then 1 else 0)
    {a b : ℕ → R} (h : ∀ n, b n = ∑ k ∈ range (n + 1), v n k * a k) (n : ℕ) :
    a n = ∑ k ∈ range (n + 1), u n k * b k := by
  -- Extend each inner sum to `range (n + 1)`, interchange the sums and apply `huv`.
  have hext (k : ℕ) (hk : k ∈ range (n + 1)) :
      ∑ j ∈ range (k + 1), v k j * a j = ∑ j ∈ range (n + 1), v k j * a j := by
    refine sum_subset (range_subset_range.mpr (mem_range.mp hk)) fun j _ hj ↦ ?_
    rw [hv k j (Nat.add_one_le_iff.mp (not_lt.mp fun h ↦ hj (mem_range.mpr h))), zero_mul]
  simp_rw [h]
  rw [sum_congr rfl fun k hk ↦ by rw [hext k hk]]
  simp_rw [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul]
  rw [sum_congr rfl fun j hj ↦ by rw [huv n j (Nat.lt_succ_iff.mp (mem_range.mp hj))]]
  simp

end Finset

namespace TauCeti

open Finset

/-- Two solutions of a lower-triangular system, with forcing terms that agree below `n`, agree
below `n` as soon as they agree at the indices `j < n` with `qⱼ = 0`. -/
theorem eq_of_triangular {R : Type*} [CommRing R] [NoZeroDivisors R] {q : ℕ → R}
    {K : ℕ → ℕ → R} {e e' x y : ℕ → R} {n : ℕ}
    (hx : ∀ j < n, q j ≠ 0 → q j * x j + ∑ k ∈ range j, K j k * x k + e j = 0)
    (hy : ∀ j < n, q j ≠ 0 → q j * y j + ∑ k ∈ range j, K j k * y k + e' j = 0)
    (he : ∀ j < n, e j = e' j) (hxy : ∀ j < n, q j = 0 → x j = y j) :
    ∀ j < n, x j = y j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    by_cases hq : q j = 0
    · exact hxy j hj hq
    · have hs : ∑ k ∈ range j, K j k * x k = ∑ k ∈ range j, K j k * y k :=
        sum_congr rfl fun k hk ↦ by rw [ih k (mem_range.1 hk) ((mem_range.1 hk).trans hj)]
      apply mul_left_cancel₀ hq
      linear_combination hx j hj hq - hy j hj hq - hs - he j hj

variable {𝕜 : Type*} [Field 𝕜] [DecidableEq 𝕜]

/-- The solution of the lower-triangular system `qₛ bₛ + ∑_{k < s} K s k bₖ + eₛ = 0` at the
indices with `qₛ ≠ 0`, by forward substitution, taking the prescribed value `vₛ` at the indices
with `qₛ = 0`. -/
def triangularSolve (q : ℕ → 𝕜) (K : ℕ → ℕ → 𝕜) (e v : ℕ → 𝕜) (s : ℕ) : 𝕜 :=
  if q s = 0 then v s else -(∑ k : Fin s, K s k * triangularSolve q K e v k + e s) / q s
termination_by s
decreasing_by exact k.isLt

/-- The defining recursion of `TauCeti.triangularSolve`. -/
theorem triangularSolve_eq (q : ℕ → 𝕜) (K : ℕ → ℕ → 𝕜) (e v : ℕ → 𝕜) (s : ℕ) :
    triangularSolve q K e v s = if q s = 0 then v s else
      -(∑ k ∈ range s, K s k * triangularSolve q K e v k + e s) / q s := by
  rw [triangularSolve, Fin.sum_univ_eq_sum_range (fun k ↦ K s k * triangularSolve q K e v k)]

/-- At an index with `qₛ = 0`, `TauCeti.triangularSolve` takes the prescribed value `vₛ`. -/
theorem triangularSolve_of_eq_zero {q : ℕ → 𝕜} (K : ℕ → ℕ → 𝕜) (e v : ℕ → 𝕜) {s : ℕ}
    (hq : q s = 0) : triangularSolve q K e v s = v s := by
  rw [triangularSolve_eq]
  simp [hq]

/-- At an index with `qₛ ≠ 0`, `TauCeti.triangularSolve` satisfies the triangular equation
`qₛ bₛ + ∑_{k < s} K s k bₖ + eₛ = 0`. -/
theorem triangularSolve_spec {q : ℕ → 𝕜} (K : ℕ → ℕ → 𝕜) (e v : ℕ → 𝕜) {s : ℕ}
    (hq : q s ≠ 0) : q s * triangularSolve q K e v s +
      ∑ k ∈ range s, K s k * triangularSolve q K e v k + e s = 0 := by
  rw [triangularSolve_eq q K e v s]
  simp only [hq, ↓reduceIte]
  field_simp
  ring

/-- **Uniqueness for the triangular system**: a sequence that satisfies
`qₛ bₛ + ∑_{k < s} K s k bₖ + eₛ = 0` at every index with `qₛ ≠ 0` and takes the prescribed value
`vₛ` at every index with `qₛ = 0` is `TauCeti.triangularSolve q K e v`. -/
theorem eq_triangularSolve {q : ℕ → 𝕜} {K : ℕ → ℕ → 𝕜} {e v b : ℕ → 𝕜}
    (hb : ∀ s, q s ≠ 0 → q s * b s + ∑ k ∈ range s, K s k * b k + e s = 0)
    (hv : ∀ s, q s = 0 → b s = v s) : b = triangularSolve q K e v :=
  funext fun s ↦ eq_of_triangular (n := s + 1) (fun j _ ↦ hb j)
    (fun _ _ hq ↦ triangularSolve_spec K e v hq) (fun _ _ ↦ rfl)
    (fun j _ hq ↦ (hv j hq).trans (triangularSolve_of_eq_zero K e v hq).symm) s s.lt_succ_self

end TauCeti
