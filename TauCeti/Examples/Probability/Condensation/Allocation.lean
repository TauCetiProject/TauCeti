/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Condensation.Allocation
import TauCeti.Analysis.Analytic.ENNRealSeries

/-!
# Weighted allocations: three boxes, geometric letters and factorial weights

Examples for `TauCeti.Condensation.allocationLaw`.

* The six allocations of two balls in three boxes are the rotations of `[2, 0, 0]` and of
  `[1, 1, 0]`. For the constant weights `1`, the first box contains both balls with
  probability `1 / 6`.
* The uniform allocation is a word of independent geometric letters conditioned on its sum, for each
  parameter different from `0` and `1`. With no boxes and a positive total both sides vanish.
* The weights `k!` have an infinite generating series at each `s ≠ 0`, so
  `TauCeti.Condensation.allocationLaw_eq_cond` does not apply to them. Their allocation laws are
  still probability measures whenever an allocation exists. With no boxes,
  `TauCeti.Condensation.allocationLaw_zero` gives the point mass at the empty allocation for zero
  balls and the zero measure for a positive total.
* `TauCeti.Condensation.allocationLaw_eq_cond` fails at `s = 0`, for one ball in one box.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti.Condensation TauCeti.Probability
open scoped ENNReal Nat

/-- The allocations of two balls in three boxes are the rotations of `[2, 0, 0]` and those of
`[1, 1, 0]`. -/
example : (Finset.Nat.antidiagonalTuple 3 2).image List.ofFn =
    (Finset.range 3).image [2, 0, 0].rotate ∪ (Finset.range 3).image [1, 1, 0].rotate := by
  decide

/-- There are six allocations of two balls in three boxes. -/
example : allocationZ (fun _ ↦ 1) 3 2 = 6 := by
  have hcard : (Finset.Nat.antidiagonalTuple 3 2).card = 6 := by decide
  simp [allocationZ_def, hcard]

/-- In the uniform allocation of two balls in three boxes, the first box contains both balls with
probability `1 / 6`. -/
example : allocationLaw (fun _ ↦ 1) 3 2 {y | y 0 = 2} = 1 / 6 := by
  have hZ : allocationZ (fun _ ↦ 1) 3 2 = 6 := by
    have hcard : (Finset.Nat.antidiagonalTuple 3 2).card = 6 := by decide
    simp [allocationZ_def, hcard]
  rw [allocationLaw_apply, hZ, Finset.sum_eq_single ![2, 0, 0]]
  · have hmem : ![2, 0, 0] ∈ ({y : Fin 3 → ℕ | y 0 = 2} : Set (Fin 3 → ℕ)) := by decide
    rw [Set.indicator_of_mem hmem]
    simp
  · intro y hy hyne
    refine Set.indicator_of_notMem (fun hmem ↦ hyne ?_) _
    funext i
    have hy2 : ∑ i, y i = 2 := Finset.Nat.mem_antidiagonalTuple.mp hy
    fin_cases i <;> simp [Fin.sum_univ_three] at hy2 hmem ⊢ <;> omega
  · intro hnot
    exact absurd (by rw [Finset.Nat.mem_antidiagonalTuple]; decide) hnot

/-- The uniform allocation of `b` balls in `n` boxes is a word of `n` independent geometric letters
conditioned on the sum `b` for `0 < p < 1`. Both measures vanish when `n = 0 < b`. -/
example {p : unitInterval} (hp : p ≠ 0) (hp' : p ≠ 1) (n b : ℕ) :
    allocationLaw (fun _ ↦ 1) n b = sumCond (geometricMeasure p) n b := by
  have hp1 : (p : ℝ) < 1 := unitInterval.coe_lt_one.mpr (unitInterval.lt_one_iff_ne_one.mpr hp')
  have hp0 : (0 : ℝ) < p := unitInterval.coe_pos.mpr (unitInterval.pos_iff_ne_zero.mpr hp)
  have hs : ENNReal.ofReal (1 - (p : ℝ)) ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr (by linarith)
  have hlt : ENNReal.ofReal (1 - (p : ℝ)) < 1 := ENNReal.ofReal_lt_one.mpr (by linarith)
  have hΦ : ∑' k, (fun _ : ℕ ↦ (1 : ℝ≥0∞)) k * ENNReal.ofReal (1 - p) ^ k ≠ ∞ := by
    simpa only [one_mul] using (tsum_geometric_lt_top.mpr hlt).ne
  rw [← tiltedLaw_one_eq_geometricMeasure hp]
  exact allocationLaw_eq_cond hs hΦ n b

/-- The generating series of the weights `k!` is infinite at each `s ≠ 0`, but these weights define
a probability law on the allocations of `b` balls in `n ≠ 0` boxes. -/
example :
    (∀ s : ℝ≥0∞, s ≠ 0 → ∑' k : ℕ, (k ! : ℝ≥0∞) * s ^ k = ∞) ∧
      ∀ n b : ℕ, n ≠ 0 → IsProbabilityMeasure (allocationLaw (fun k ↦ (k ! : ℝ≥0∞)) n b) := by
  refine ⟨fun _ hs ↦ ENNReal.tsum_factorial_mul_pow_eq_top hs, fun n b hn ↦ ?_⟩
  rw [isProbabilityMeasure_allocationLaw_iff]
  refine ⟨?_, allocationZ_ne_top (fun k _ ↦ by simp) n⟩
  intro hZ
  rw [allocationZ_eq_zero_iff] at hZ
  let y : Fin n → ℕ := Pi.single ⟨0, Nat.pos_of_ne_zero hn⟩ b
  have hsum : ∑ i, y i = b := Fintype.sum_pi_single' (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin n) b
  obtain ⟨i, hi⟩ := hZ y hsum
  exact absurd hi (by positivity)

/-- For the constant weights `1` and one ball in one box, the conclusion of `allocationLaw_eq_cond`
fails at `s = 0`: the left side is a point mass and the right side is the zero measure. -/
example : allocationLaw (fun _ ↦ 1) 1 1 ≠ sumCond (tiltedLaw (fun _ ↦ 1) 0) 1 1 := by
  have hleft : allocationLaw (fun _ ↦ 1) 1 1 ≠ 0 := by
    intro h
    rw [allocationLaw_eq_zero_iff] at h
    simp at h
  have hright : sumCond (tiltedLaw (fun _ ↦ 1) 0) 1 1 = 0 := by
    rw [sumCond_eq_allocationLaw, allocationLaw_eq_zero_iff]
    left
    rw [allocationZ_one, tiltedLaw_singleton]
    simp
  rw [hright]
  exact hleft
