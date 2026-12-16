/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Mul
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import TauCeti.Algebra.BigOperators.Ring.Finset

/-!
# Expected values over the probability simplex

For a point `p` of the probability simplex `TauCeti.simplex ι`, a mixed strategy over `ι`, the dot
product `p ⬝ᵥ v` is the expected value of `v` under `p`. It lies between any lower and upper
bounds of the values, so when any two values differ by at most `Δ`, each value is within `Δ` of
the expected value.

## Main results

* `TauCeti.le_dotProduct_of_mem_simplex`, `TauCeti.dotProduct_le_of_mem_simplex`: an expected
  value lies between any lower and upper bounds of the values.
* `TauCeti.dotProduct_le_sum_of_mem_simplex`: for nonnegative values, the expected value is at
  most the sum of the values.
* `TauCeti.abs_sub_dotProduct_le`: if any two values differ by at most `Δ`, each value differs
  from the expected value by at most `Δ`.
-/

public section

open Finset Matrix

namespace TauCeti

variable {ι : Type*}

/-- The expected value under a mixed strategy is at least any lower bound of the values. -/
theorem le_dotProduct_of_mem_simplex [Fintype ι] {p v : ι → ℝ} {c : ℝ} (hp : p ∈ simplex ι)
    (hv : ∀ i, c ≤ v i) : c ≤ p ⬝ᵥ v := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  rw [dotProduct]
  calc c = ∑ i, p i * c := (sum_mul_const_of_sum_eq_one hp1 c).symm
    _ ≤ ∑ i, p i * v i := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i) (hp0 i)

/-- The expected value under a mixed strategy is at most any upper bound of the values. -/
theorem dotProduct_le_of_mem_simplex [Fintype ι] {p v : ι → ℝ} {c : ℝ} (hp : p ∈ simplex ι)
    (hv : ∀ i, v i ≤ c) : p ⬝ᵥ v ≤ c := by
  obtain ⟨hp0, hp1⟩ := mem_simplex_iff.1 hp
  rw [dotProduct]
  calc ∑ i, p i * v i ≤ ∑ i, p i * c :=
        sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i) (hp0 i)
    _ = c := sum_mul_const_of_sum_eq_one hp1 c

/-- For nonnegative values, the expected value under a mixed strategy is at most the sum of the
values. -/
theorem dotProduct_le_sum_of_mem_simplex [Fintype ι] {p v : ι → ℝ} (hp : p ∈ simplex ι)
    (hv : ∀ i, 0 ≤ v i) : p ⬝ᵥ v ≤ ∑ i, v i :=
  dotProduct_le_of_mem_simplex hp fun i ↦ single_le_sum (fun j _ ↦ hv j) (mem_univ i)

/-- If any two values `v a` and `v b` differ by at most `Δ`, each value `v a` differs from its
expected value `q ⬝ᵥ v` under a mixed strategy `q` by at most `Δ`. -/
theorem abs_sub_dotProduct_le [Fintype ι] {q v : ι → ℝ} (hq : q ∈ simplex ι) {Δ : ℝ}
    (hv : ∀ a b, v a - v b ≤ Δ) (a : ι) : |v a - q ⬝ᵥ v| ≤ Δ := by
  have h₁ := le_dotProduct_of_mem_simplex hq fun i ↦ (by linarith [hv a i] : v a - Δ ≤ v i)
  have h₂ := dotProduct_le_of_mem_simplex hq fun i ↦ (by linarith [hv i a] : v i ≤ v a + Δ)
  rw [abs_sub_le_iff]
  constructor <;> linarith

end TauCeti
