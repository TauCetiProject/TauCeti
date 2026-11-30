/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.Hypergeometric.Hodge.Symmetry
public import TauCeti.NumberTheory.Hypergeometric.Hodge.Parity
import Mathlib.Tactic.NormNum

/-!
# Examples of parity laws, Hodge twist, and motive type

* `A = {1}`, `B = {2}` has `degree = 1`, `weight = 0`, `m_A = 1`, `m_B = 0`, `hodgeTwist = 0`,
  `minHeight = -1`, `hodgeVector = [1]`, and `type = MotiveType.orthogonal`; its swap
  `A = {2}`, `B = {1}` keeps `hodgeTwist = 0` and `type = MotiveType.orthogonal` with
  `minHeight = 0`.
* `A = {2, 2}`, `B = {4}` has `degree = 2`, `toParameters = zigzagHalfQuarter`, `weight = 1`,
  `hodgeVector = [1, 1]`, `m_A = m_B = 0`, `hodgeTwist = 1 = -minHeight`,
  `type = MotiveType.symplectic`, and even degree.
* The empty datum has `hodgeTwist = 0` and `type = MotiveType.orthogonal`.
-/

public section

open TauCeti.Hypergeometric

namespace TauCeti.Hypergeometric.Examples

/-- The datum `A = {1}`, `B = {2}` of degree `1`, weight `0`, and orthogonal type. -/
def oneTwoHodge : CyclotomicData where
  A := {1}
  B := {2}
  pos := by decide
  disjoint := Multiset.disjoint_left.2 (by simp)
  totient_sum_eq := by decide

private theorem oneTwoHodge_A : oneTwoHodge.A = {1} := (rfl)
private theorem oneTwoHodge_B : oneTwoHodge.B = {2} := (rfl)

example : oneTwoHodge.degree = 1 ∧ oneTwoHodge.weight = 0 ∧ oneTwoHodge.hodgeVector = [1] ∧
    oneTwoHodge.multOneA = 1 ∧ oneTwoHodge.multOneB = 0 ∧ oneTwoHodge.hodgeTwist = 0 ∧
    oneTwoHodge.toParameters.minHeight = -1 ∧ oneTwoHodge.type = .orthogonal ∧
    oneTwoHodge.swap.hodgeTwist = 0 ∧ oneTwoHodge.swap.type = .orthogonal ∧
    oneTwoHodge.swap.toParameters.minHeight = 0 := by
  have hdeg : oneTwoHodge.degree = 1 := by
    rw [← CyclotomicData.sum_map_totient_A, oneTwoHodge_A]
    simp
  have hα : oneTwoHodge.toParameters.α = {0} := by
    rw [CyclotomicData.toParameters_α, oneTwoHodge_A, primitiveClasses_singleton,
      show (Finset.Icc 1 1).filter (Nat.Coprime 1) = {1} by decide]
    simp [AddCircle.coe_period]
  have hrec : oneTwoHodge.toParameters.recordedHeights = {-1} := by
    rw [Parameters.recordedHeights_def, hα, Multiset.toFinset_singleton, Finset.sum_singleton]
    simp [oneTwoHodge.toParameters.countingFunction_of_one_le le_rfl]
  obtain ⟨hmin, hmax, hw0⟩ := oneTwoHodge.toParameters.minHeight_maxHeight_weight_of_recordedHeights
    (m := -1) (M := -1) (by simp [hrec]) (by simp [hrec]) (by simp [hrec]) (by simp [hrec])
  have hw : oneTwoHodge.weight = 0 := by rw [CyclotomicData.weight_def, hw0]; omega
  have hv : oneTwoHodge.hodgeVector = [1] := by
    simp [CyclotomicData.hodgeVector_def, Parameters.hodgeVector_def, ← CyclotomicData.weight_def,
      hw, Parameters.hodgeNumber_def, hmin, hrec]
  have hmA : oneTwoHodge.multOneA = 1 := by simp [← CyclotomicData.count_one_A, oneTwoHodge_A]
  have hmB : oneTwoHodge.multOneB = 0 := by simp [← CyclotomicData.count_one_B, oneTwoHodge_B]
  have hδ : oneTwoHodge.hodgeTwist = 0 := by rw [CyclotomicData.hodgeTwist_def, hw, hmA, hmB]
  have hty : oneTwoHodge.type = .orthogonal := by
    rw [CyclotomicData.type_eq_orthogonal_iff, hw]
    exact Even.zero
  refine ⟨hdeg, hw, hv, hmA, hmB, hδ, hmin, hty, by simpa using hδ, by simpa using hty, ?_⟩
  rw [CyclotomicData.toParameters_swap, oneTwoHodge.toParameters.minHeight_swap
    (by rw [CyclotomicData.degree_toParameters, hdeg]; omega), hmax]
  norm_num

/-- The datum `A = {2, 2}`, `B = {4}` whose parameter pair is `zigzagHalfQuarter`. -/
def twoTwoFour : CyclotomicData where
  A := {2, 2}
  B := {4}
  pos := by decide
  disjoint := Multiset.disjoint_left.2 (by simp)
  totient_sum_eq := by decide

private theorem twoTwoFour_A : twoTwoFour.A = {2, 2} := (rfl)
private theorem twoTwoFour_B : twoTwoFour.B = {4} := (rfl)

private theorem twoTwoFour_toParameters : twoTwoFour.toParameters = zigzagHalfQuarter := by
  ext x
  · rw [CyclotomicData.toParameters_α, twoTwoFour_A, Multiset.insert_eq_cons,
      ← Multiset.singleton_add, primitiveClasses_add, primitiveClasses_singleton,
      show (Finset.Icc 1 2).filter (Nat.Coprime 2) = {1} by decide]
    simp [zigzagHalfQuarter_α]
  · rw [CyclotomicData.toParameters_β, twoTwoFour_B, primitiveClasses_singleton,
      show (Finset.Icc 1 4).filter (Nat.Coprime 4) = {1, 3} by decide]
    simp [zigzagHalfQuarter_β]

example : twoTwoFour.degree = 2 ∧ twoTwoFour.weight = 1 ∧ twoTwoFour.hodgeVector = [1, 1] ∧
    twoTwoFour.multOneA = 0 ∧ twoTwoFour.multOneB = 0 ∧
    (twoTwoFour.hodgeTwist : ℤ) = -twoTwoFour.toParameters.minHeight ∧
    twoTwoFour.hodgeTwist = 1 ∧ twoTwoFour.type = .symplectic ∧ Even twoTwoFour.degree := by
  have hdeg : twoTwoFour.degree = 2 := by
    rw [← CyclotomicData.sum_map_totient_A, twoTwoFour_A]
    simp [Multiset.insert_eq_cons]
  have hrec : twoTwoFour.toParameters.recordedHeights = {-1, 0} := by
    rw [twoTwoFour_toParameters]
    exact recordedHeights_zigzagHalfQuarter
  obtain ⟨hmin, _, hw0⟩ := twoTwoFour.toParameters.minHeight_maxHeight_weight_of_recordedHeights
    (m := -1) (M := 0) (by simp [hrec]) (by simp [hrec]) (by simp [hrec]) (by simp [hrec])
  have hw : twoTwoFour.weight = 1 := by rw [CyclotomicData.weight_def, hw0]; omega
  have hv : twoTwoFour.hodgeVector = [1, 1] := by
    simp [CyclotomicData.hodgeVector_def, Parameters.hodgeVector_def, ← CyclotomicData.weight_def,
      hw, List.range_succ, Parameters.hodgeNumber_def, hmin, hrec]
  have hmA : twoTwoFour.multOneA = 0 := by simp [← CyclotomicData.count_one_A, twoTwoFour_A]
  have hmB : twoTwoFour.multOneB = 0 := by simp [← CyclotomicData.count_one_B, twoTwoFour_B]
  have hA1 : 1 ∉ twoTwoFour.A := by simp [twoTwoFour_A]
  have hδmin := twoTwoFour.hodgeTwist_eq_neg_minHeight hA1
  have hδ : twoTwoFour.hodgeTwist = 1 := by omega
  have hty : twoTwoFour.type = .symplectic := by
    rw [CyclotomicData.type_eq_symplectic_iff, hw]
    exact odd_one
  exact ⟨hdeg, hw, hv, hmA, hmB, hδmin, hδ, hty,
    twoTwoFour.even_degree_of_type_eq_symplectic hty⟩

-- The empty datum has Hodge twist `0` and orthogonal type.
example : (default : CyclotomicData).hodgeTwist = 0 ∧
    (default : CyclotomicData).type = .orthogonal :=
  ⟨CyclotomicData.hodgeTwist_default, CyclotomicData.type_default⟩

end TauCeti.Hypergeometric.Examples
