/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.Hypergeometric.Zigzag
public import TauCeti.NumberTheory.Hypergeometric.Hodge.Vector

/-!
# Examples of the weight and the Hodge vector

* The Legendre pair `α = (1/2, 1/2)`, `β = (1, 1)`: the two copies of `1/2` are recorded at the
  heights `0` and `1`, so the weight is `1` and the Hodge vector is `(1, 1)`. Recording both
  copies at `Z(1/2) - 1 = 1` would give weight `0` and Hodge vector `(2)`.
* The pair `α = (1/2, 1/2)`, `β = (1/4, 3/4)`: the copies of `1/2` are recorded at `-1` and `0`,
  so the least recorded height is `-1`, the weight is `1` and the Hodge vector is `(1, 1)`.
* For a pair of degree `0` the weight is `0` and the Hodge vector is `(0)`.
-/

public section

open TauCeti.Hypergeometric

namespace TauCeti.Hypergeometric.Examples

/-- Given least and greatest elements `m` and `M` of `P.recordedHeights`, read off `P.minHeight`,
`P.maxHeight`, and `P.weight`. -/
theorem minHeight_maxHeight_weight_of_recordedHeights {P : Parameters} {m M : ℤ}
    (hm : m ∈ P.recordedHeights) (hM : M ∈ P.recordedHeights)
    (hlo : ∀ h ∈ P.recordedHeights, m ≤ h) (hhi : ∀ h ∈ P.recordedHeights, h ≤ M) :
    P.minHeight = m ∧ P.maxHeight = M ∧ P.weight = (M - m).toNat := by
  have hd : 0 < P.degree := by
    rw [← P.card_recordedHeights, Multiset.card_pos_iff_exists_mem]
    exact ⟨m, hm⟩
  have hmin : P.minHeight = m := (P.isLeast_minHeight hd).unique ⟨hm, hlo⟩
  have hmax : P.maxHeight = M := (P.isGreatest_maxHeight hd).unique ⟨hM, hhi⟩
  exact ⟨hmin, hmax, by rw [Parameters.weight_def, hmin, hmax]⟩

/-- The weight and the Hodge vector of a pair of positive degree whose recorded heights are
`{m, m + 1}`. -/
theorem weight_hodgeVector_of_recordedHeights {P : Parameters} {m : ℤ}
    (hP : P.recordedHeights = {m, m + 1}) :
    P.minHeight = m ∧ P.weight = 1 ∧ P.hodgeVector = [1, 1] := by
  obtain ⟨hmin, _, hw⟩ := minHeight_maxHeight_weight_of_recordedHeights
    (P := P) (m := m) (M := m + 1)
    (by simp [hP]) (by simp [hP]) (by simp [hP]) (by simp [hP])
  have hw1 : P.weight = 1 := by rw [hw]; omega
  refine ⟨hmin, hw1, ?_⟩
  simp [Parameters.hodgeVector_def, hw1, List.range_succ, Parameters.hodgeNumber_def, hmin, hP]

theorem recordedHeights_zigzagLegendre : zigzagLegendre.recordedHeights = {0, 1} := by
  have hZ : zigzagLegendre.countingFunction (rep ((2⁻¹ : ℚ) : AddCircle (1 : ℚ))) = 2 := by
    rw [← one_div, rep_half, countingFunction_zigzagLegendre]
  rw [Parameters.recordedHeights_def, zigzagLegendre_α]
  simp [hZ]

example : zigzagLegendre.weight = 1 ∧ zigzagLegendre.hodgeVector = [1, 1] :=
  (weight_hodgeVector_of_recordedHeights (m := 0) (by simpa using
    recordedHeights_zigzagLegendre)).2

theorem recordedHeights_zigzagHalfQuarter : zigzagHalfQuarter.recordedHeights = {-1, 0} := by
  have hZ : zigzagHalfQuarter.countingFunction (rep ((2⁻¹ : ℚ) : AddCircle (1 : ℚ))) = 1 := by
    rw [← one_div, rep_half, countingFunction_zigzagHalfQuarter]
  rw [Parameters.recordedHeights_def, zigzagHalfQuarter_α]
  simp [hZ]

example : zigzagHalfQuarter.minHeight = -1 ∧ zigzagHalfQuarter.weight = 1 ∧
    zigzagHalfQuarter.hodgeVector = [1, 1] :=
  weight_hodgeVector_of_recordedHeights (by simpa using recordedHeights_zigzagHalfQuarter)

-- For a pair of degree `0` the weight is `0` and the Hodge vector is `(0)`.
example (P : Parameters) (hP : P.degree = 0) : P.weight = 0 ∧ P.hodgeVector = [0] :=
  ⟨P.weight_of_degree_eq_zero hP, P.hodgeVector_of_degree_eq_zero hP⟩

end TauCeti.Hypergeometric.Examples
