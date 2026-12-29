/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.Hypergeometric.Zigzag
public import TauCeti.NumberTheory.Hypergeometric.HodgeVector

/-!
# Examples of the weight and the Hodge vector

* The Legendre pair `α = (1/2, 1/2)`, `β = (1, 1)`: the two copies of `1/2` are recorded at the
  heights `0` and `1`, so the weight is `1` and the Hodge vector is `(1, 1)`. Recording both
  copies at `Z(1/2) - 1 = 1` would give weight `0` and Hodge vector `(2)`.
  The sorted-height formula reads the same weight off the values `Z(1/2) = 2`, `Z(1) = 0` and
  `0`, as `2 - 0 - 1 = 1`.
* The pair `α = (1/2, 1/2)`, `β = (1/4, 3/4)`: the copies of `1/2` are recorded at `-1` and `0`,
  so the least recorded height is `-1`, the weight is `1` and the Hodge vector is `(1, 1)`.
* For a pair of degree `0` the weight is `0` and the Hodge vector is `(0)`.
* The Legendre pair is stable under negation, so its Hodge numbers are symmetric: `h_0 = h_1 = 1`.
  The bound `p ≤ w` of the symmetry is needed: `h_2 = 0`, while `h_{1-2} = h_0 = 1` in `ℕ`.
-/

public section

open TauCeti.Hypergeometric

namespace TauCeti.Hypergeometric.Examples

/-- The weight and the Hodge vector of a pair of positive degree whose recorded heights are
`{m, m + 1}`. -/
private theorem weight_hodgeVector_of_recordedHeights {P : Parameters} {m : ℤ}
    (hP : P.recordedHeights = {m, m + 1}) :
    P.minHeight = m ∧ P.weight = 1 ∧ P.hodgeVector = [1, 1] := by
  have hd : 0 < P.degree := by
    rw [← P.card_recordedHeights, hP]
    simp
  have hmin : P.minHeight = m :=
    (P.isLeast_minHeight hd).unique ⟨by simp [hP], by simp [hP, lowerBounds]⟩
  have hmax : P.maxHeight = m + 1 :=
    (P.isGreatest_maxHeight hd).unique ⟨by simp [hP], by simp [hP, upperBounds]⟩
  have hw : P.weight = 1 := by
    have := P.natCast_weight
    rw [hmin, hmax] at this
    omega
  refine ⟨hmin, hw, ?_⟩
  simp [Parameters.hodgeVector_def, hw, List.range_succ, Parameters.hodgeNumber_def, hmin, hP]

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

/-- The values `Z(rep x)` of the Legendre pair, together with `0`: `Z(1/2) = 2` and `Z(1) = 0`. -/
theorem insert_zero_countingFunction_zigzagLegendre :
    (insert 0 ((zigzagLegendre.α + zigzagLegendre.β).map fun x ↦
      zigzagLegendre.countingFunction (rep x)).toFinset : Set ℤ) = {0, 2} := by
  have hZ : zigzagLegendre.countingFunction (rep ((1 / 2 : ℚ) : AddCircle (1 : ℚ))) = 2 := by
    rw [rep_half, countingFunction_zigzagLegendre]
  have hZ₁ : zigzagLegendre.countingFunction (rep ((1 : ℚ) : AddCircle (1 : ℚ))) = 0 :=
    zigzagLegendre.countingFunction_of_one_le (le_of_eq (rep_coe_of_mem (by norm_num)).symm)
  simp only [zigzagLegendre_α, zigzagLegendre_β, Multiset.insert_eq_cons, Multiset.cons_add,
    Multiset.singleton_add, Multiset.map_cons, Multiset.map_singleton, hZ, hZ₁]
  ext z
  simp only [Set.mem_insert_iff, Finset.mem_coe, Multiset.mem_toFinset, Multiset.mem_cons,
    Multiset.mem_singleton, Set.mem_singleton_iff]
  omega

-- The sorted-height formula: the weight of the Legendre pair is `2 - 0 - 1 = 1`.
example : zigzagLegendre.weight = 1 := by
  have h := zigzagLegendre.weight_eq_sSup_sub_sInf (by simp [← Parameters.card_α, zigzagLegendre_α])
  rw [insert_zero_countingFunction_zigzagLegendre, sSup_pair, sInf_pair] at h
  omega

-- For a pair of degree `0` the weight is `0` and the Hodge vector is `(0)`.
example (P : Parameters) (hP : P.degree = 0) : P.weight = 0 ∧ P.hodgeVector = [0] :=
  ⟨P.weight_of_degree_eq_zero hP, P.hodgeVector_of_degree_eq_zero hP⟩

/-- The Legendre pair is stable under negation: `-(1/2) = 1/2` and `-1 = 1` in `ℚ/ℤ`. -/
theorem neg_zigzagLegendre : -zigzagLegendre = zigzagLegendre := by
  have h₁ : -((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    rw [neg_eq_iff_add_eq_zero, ← AddCircle.coe_add, add_halves, AddCircle.coe_period]
  have h₂ : -((1 : ℚ) : AddCircle (1 : ℚ)) = ((1 : ℚ) : AddCircle (1 : ℚ)) := by
    rw [AddCircle.coe_period, neg_zero]
  ext1 <;> simp only [Parameters.neg_α, Parameters.neg_β, zigzagLegendre_α, zigzagLegendre_β,
    Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, h₁, h₂]

-- Hodge symmetry for the Legendre pair: `h_0 = h_{1-0} = h_1`, and both are `1`.
example : zigzagLegendre.hodgeNumber 0 = zigzagLegendre.hodgeNumber 1 ∧
    zigzagLegendre.hodgeNumber 1 = 1 := by
  obtain ⟨-, hw, hv⟩ := weight_hodgeVector_of_recordedHeights (m := 0) (by simpa using
    recordedHeights_zigzagLegendre)
  have h := zigzagLegendre.hodgeNumber_symm neg_zigzagLegendre (p := 0) (by omega)
  refine ⟨by simpa [hw] using h, ?_⟩
  simpa [hv] using (zigzagLegendre.getElem_hodgeVector (p := 1) (by simp [hw])).symm

-- The bound `p ≤ w` in the symmetry is needed: at `p = 2 > w = 1` the Legendre pair has
-- `h_2 = 0`, while `h_{1-2} = h_0 = 1` in `ℕ`.
example : zigzagLegendre.hodgeNumber 2 = 0 ∧
    zigzagLegendre.hodgeNumber (zigzagLegendre.weight - 2) = 1 := by
  obtain ⟨-, hw, hv⟩ := weight_hodgeVector_of_recordedHeights (m := 0) (by simpa using
    recordedHeights_zigzagLegendre)
  refine ⟨zigzagLegendre.hodgeNumber_eq_zero_of_weight_lt (by omega), ?_⟩
  simpa [hv, hw] using (zigzagLegendre.getElem_hodgeVector (p := 0) (by simp [hw])).symm

end TauCeti.Hypergeometric.Examples
