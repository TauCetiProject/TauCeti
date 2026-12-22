/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Data.Nat.Factorial.Vandermonde

/-!
# Zero-safe descending-factorial geometric tails

For `‖t‖ < 1` in a normed field, the series with terms
`n.descFactorial j * t ^ (n - j)` has a rational closed sum. The tail starting at any `N` is a
finite binomial sum, including `j > N` and `t = 0`: vanishing descending factorials account for
truncated natural subtraction, and powers use the convention `0 ^ 0 = 1`.
-/

public section

namespace TauCeti

open scoped BigOperators

/-- Removing a finite zero prefix preserves the sum of a series. -/
theorem hasSum_nat_add_iff_of_eq_zero {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] {f : ℕ → G} {a : G} (j : ℕ)
    (hf : ∀ n < j, f n = 0) : HasSum (fun n ↦ f (n + j)) a ↔ HasSum f a := by
  have hz : ∑ n ∈ Finset.range j, f n = 0 :=
    Finset.sum_eq_zero fun n hn ↦ hf n (Finset.mem_range.mp hn)
  simpa [hz] using (hasSum_nat_add_iff' j (f := f) (g := a))

/-- A descending-factorial geometric series with its exponent shifted to start at zero. -/
theorem hasSum_descFactorial_mul_geometric_sub (j : ℕ) {𝕜 : Type*} [NormedField 𝕜]
    {t : 𝕜} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ (n.descFactorial j : 𝕜) * t ^ (n - j))
      ((j.factorial : 𝕜) / (1 - t) ^ (j + 1)) := by
  rw [← hasSum_nat_add_iff_of_eq_zero j (fun n hn ↦ by
    simp [Nat.descFactorial_eq_zero_iff_lt.mpr hn])]
  convert
    (hasSum_choose_mul_geometric_of_norm_lt_one j ht)
      |>.mul_left (j.factorial : 𝕜) using 1
  · funext n
    push_cast [Nat.descFactorial_eq_factorial_mul_choose]
    simp only [Nat.add_sub_cancel_right]
    ring
  · simp [div_eq_mul_inv]

/-- Exact closed sum of the descending-factorial geometric tail. -/
theorem hasSum_descFactorial_geometric_tail (N j : ℕ) {𝕜 : Type*} [NormedField 𝕜]
    {t : 𝕜} (ht : ‖t‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n + N).descFactorial j : 𝕜) * t ^ (n + N - j))
      (∑ ℓ ∈ Finset.range (j + 1),
        j.choose ℓ * N.descFactorial ℓ * (j - ℓ).factorial *
          t ^ (N - ℓ) / (1 - t) ^ (j - ℓ + 1)) := by
  have hs : HasSum (fun n : ℕ ↦ ∑ ℓ ∈ Finset.range (j + 1),
      ((j.choose ℓ * N.descFactorial ℓ : ℕ) : 𝕜) * t ^ (N - ℓ) *
        ((n.descFactorial (j - ℓ) : 𝕜) * t ^ (n - (j - ℓ))))
      (∑ ℓ ∈ Finset.range (j + 1),
        ((j.choose ℓ * N.descFactorial ℓ : ℕ) : 𝕜) * t ^ (N - ℓ) *
          ((j - ℓ).factorial / (1 - t) ^ (j - ℓ + 1))) := by
    exact hasSum_sum fun ℓ _ ↦
      (hasSum_descFactorial_mul_geometric_sub (j - ℓ) ht).mul_left
        (((j.choose ℓ * N.descFactorial ℓ : ℕ) : 𝕜) * t ^ (N - ℓ))
  convert hs using 1
  · funext n
    rw [add_comm n N, Nat.descFactorial_add]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓj : ℓ ≤ j := by simpa using Finset.mem_range.mp hℓ
    by_cases hℓN : ℓ ≤ N
    · by_cases hn : j - ℓ ≤ n
      · have hp : t ^ (N - ℓ) * t ^ (n - (j - ℓ)) = t ^ (N + n - j) := by
          rw [← pow_add]
          congr 1
          omega
        rw [← hp]
        ring
      · have hz : n.descFactorial (j - ℓ) = 0 :=
          Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hn)
        simp [hz]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hℓN)]
  · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    push_cast
    ring

end TauCeti
