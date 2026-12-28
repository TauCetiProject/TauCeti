/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio
public import TauCeti.Combinatorics.Words.Mechanical.Frequency
import TauCeti.Dynamics.Rotation.ThreeGap.Golden

/-!
# Worked examples: frequencies of factors of mechanical words

* For a slope `0 < α < 1`, the letter `1` of a lower or upper mechanical word has frequency `α`.
* For the slope `1/2` the points `{-k α}`, `k ≤ 2`, are only the two points `0` and `1/2`, and the
  word `10` has frequency `1/2`, in the lower and in the upper word and for every intercept. So the
  description of the factors covers rational slopes, where points coincide.
* For the slope `2 - φ`, the slope of the Fibonacci word, the factors of length `2` have the two
  frequencies `φ⁻¹ ^ 2` and `φ⁻¹ ^ 3`, and those of length `3` have the three frequencies
  `φ⁻¹ ^ 2`, `φ⁻¹ ^ 3` and `φ⁻¹ ^ 4`, of which the first is the sum of the other two. So the bound
  of three frequencies is attained. For every length, two factors have frequencies within a factor
  of `φ ^ 2` of each other.

## References

* P. Alessandri and V. Berthé, *Three distance theorems and combinatorics on words*,
  Enseign. Math. 44 (1998), 103–132, §2.
-/

public section

open Function Real
open scoped goldenRatio

namespace TauCeti.MechanicalFrequencyExamples

open Rotation

variable {α ρ : ℝ} {u : ℕ → ℤ}

/-- **Check.** For `0 < α < 1`, the letter `1` has frequency `α` in the lower and in the upper
mechanical word of slope `α`. -/
example (h₀ : 0 < α) (h₁ : α < 1)
    (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * α + ρ⌋ - ⌊(n : ℝ) * α + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * α + ρ⌉ - ⌈(n : ℝ) * α + ρ⌉) :
    frequency u [1] = α := by
  have hfract : Int.fract (-α) = 1 - α := by
    rw [Int.fract_eq_iff]
    exact ⟨by linarith, by linarith, -1, by push_cast; ring⟩
  have hO : orbitFract (-α) 2 = {0, 1 - α} := by
    ext x
    simp [mem_orbitFract, Nat.le_one_iff_eq_zero_or_eq_one, or_and_right,
      exists_or, hfract, eq_comm]
  have h := frequency_eq_of_tendsto <| tendsto_occurrenceCount_div (n := 1) hu (t := 1 - α)
    (by simp [hO]) (Or.inr ⟨by simp [hO, IsGreatest, h₁.le], rfl⟩)
  have h1 : ⌊1 - α⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩
  simpa [h1] using h

/-- **Check.** The word `10` has frequency `1/2` in the lower and in the upper mechanical word of
slope `1/2`, for every intercept. The upper word `1010…` and the lower word `0101…` of intercept `0`
differ at every position. -/
example (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * (1 / 2) + ρ⌋ - ⌊(n : ℝ) * (1 / 2) + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * (1 / 2) + ρ⌉ - ⌈(n : ℝ) * (1 / 2) + ρ⌉) :
    frequency u [1, 0] = 1 / 2 := by
  have hle : ∀ x ∈ orbitFract (-(1 / 2)) 3, x ≤ 1 / 2 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := mem_orbitFract.1 hx
    interval_cases k <;> norm_num [Int.fract_eq_iff, Int.fract]
  have hmem : (1 / 2 : ℝ) ∈ orbitFract (-(1 / 2)) 3 :=
    mem_orbitFract.2 ⟨1, by norm_num, by norm_num [Int.fract_eq_iff]⟩
  have h := frequency_eq_of_tendsto <| tendsto_occurrenceCount_div (n := 2) hu hmem
    (Or.inr ⟨⟨hmem, hle⟩, rfl⟩)
  norm_num [List.range_succ] at h ⊢
  exact h

/-- The points `{-k (2 - φ)}` of the slope of the Fibonacci word are the points `{k φ}` of the
golden rotation, so the gaps are the same. -/
theorem gaps_neg_two_sub_goldenRatio (N : ℕ) : gaps (-(2 - φ)) N = gaps φ N := by
  have h : orbitFract (-(2 - φ)) N = orbitFract φ N := by
    ext x
    have hk (k : ℕ) : Int.fract (k * -(2 - φ)) = Int.fract (k * φ) := by
      rw [show (k : ℝ) * -(2 - φ) = k * φ - (2 * k : ℕ) by push_cast; ring, Int.fract_sub_natCast]
    simp only [mem_orbitFract, hk]
  rw [gaps_eq_coe, gaps_eq_coe, h]

/-- **Check.** The factors of length `2` of a mechanical word of slope `2 - φ`, such as the
Fibonacci word, have two different frequencies, `φ⁻¹ ^ 3` and `φ⁻¹ ^ 2`. -/
example (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * (2 - φ) + ρ⌋ - ⌊(n : ℝ) * (2 - φ) + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * (2 - φ) + ρ⌉ - ⌈(n : ℝ) * (2 - φ) + ρ⌉) :
    frequency u '' (Set.range fun i : ℕ ↦ (List.range 2).map fun k ↦ u (i + k)) =
      {φ⁻¹ ^ 3, φ⁻¹ ^ 2} := by
  rw [image_frequency_range_factor hu, gaps_neg_two_sub_goldenRatio,
    gaps_goldenRatio_toFinset (k := 1) (by decide) (by decide)]
  simp [Nat.fib_add_two]

/-- **Check.** The factors of length `3` of a mechanical word of slope `2 - φ` have three different
frequencies, `φ⁻¹ ^ 4`, `φ⁻¹ ^ 3` and their sum `φ⁻¹ ^ 2`. -/
example (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * (2 - φ) + ρ⌋ - ⌊(n : ℝ) * (2 - φ) + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * (2 - φ) + ρ⌉ - ⌈(n : ℝ) * (2 - φ) + ρ⌉) :
    frequency u '' (Set.range fun i : ℕ ↦ (List.range 3).map fun k ↦ u (i + k)) =
      {φ⁻¹ ^ 4, φ⁻¹ ^ 3, φ⁻¹ ^ 2} := by
  rw [image_frequency_range_factor hu, gaps_neg_two_sub_goldenRatio,
    gaps_goldenRatio_toFinset (k := 2) (by decide) (by decide)]
  simp [Nat.fib_add_two]

/-- **Check.** Two factors of the same length of a mechanical word of slope `2 - φ` have frequencies
within a factor of `φ ^ 2` of each other. -/
example (hu : (∀ n : ℕ, u n = ⌊((n : ℝ) + 1) * (2 - φ) + ρ⌋ - ⌊(n : ℝ) * (2 - φ) + ρ⌋) ∨
      ∀ n : ℕ, u n = ⌈((n : ℝ) + 1) * (2 - φ) + ρ⌉ - ⌈(n : ℝ) * (2 - φ) + ρ⌉) (n i j : ℕ) :
    frequency u ((List.range n).map fun k ↦ u (i + k)) ≤
      φ ^ 2 * frequency u ((List.range n).map fun k ↦ u (j + k)) := by
  have key (i : ℕ) : frequency u ((List.range n).map fun k ↦ u (i + k)) ∈ gaps φ (n + 1) := by
    rw [← gaps_neg_two_sub_goldenRatio, ← Multiset.mem_toFinset, ← Finset.mem_coe,
      ← image_frequency_range_factor hu]
    exact Set.mem_image_of_mem _ ⟨i, rfl⟩
  exact gaps_goldenRatio_le_sq_mul _ _ (key i) _ (key j)

end TauCeti.MechanicalFrequencyExamples
