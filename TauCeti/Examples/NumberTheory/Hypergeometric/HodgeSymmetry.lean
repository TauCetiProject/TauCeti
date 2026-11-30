/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.NumberTheory.Hypergeometric.HodgeVector
public import TauCeti.NumberTheory.Hypergeometric.HodgeSymmetry
import Mathlib.Tactic.NormNum

/-!
# Examples of Hodge symmetry, parity laws, twist, and type

* `A = {1}`, `B = {2}` has `degree = 1`, `weight = 0`, `m_A = 1`, `m_B = 0`, `hodgeTwist = 0`,
  `minHeight = -1`, and `type = MotiveType.orthogonal`; its swap `A = {2}`, `B = {1}` keeps
  `hodgeTwist = 0` and `type = MotiveType.orthogonal` with `minHeight = 0`.
* `A = {2, 2}`, `B = {4}` has `degree = 2`, `toParameters = zigzagHalfQuarter`, `weight = 1`,
  `hodgeVector = [1, 1]`, `m_A = m_B = 0`, `hodgeTwist = 1 = -minHeight`, and
  `type = MotiveType.symplectic`.
* For `zigzagHalfQuarter`, `-zigzagHalfQuarter = zigzagHalfQuarter`, so `swap` fixes its Hodge
  vector `[1, 1]`.
* The asymmetric pair `α = {1/4, 1/4, 1/2}`, `β = {1/3, 2/3, 1}` has `hodgeVector = [1, 2]`, and
  its swap has the reversed Hodge vector `[2, 1]`.
* The empty datum has `hodgeTwist = 0` and `type = MotiveType.orthogonal`.
-/

public section

open Set TauCeti.Hypergeometric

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

example : oneTwoHodge.weight = 0 ∧ oneTwoHodge.hodgeVector = [1] ∧ oneTwoHodge.hodgeTwist = 0 ∧
    oneTwoHodge.toParameters.minHeight = -1 ∧ oneTwoHodge.type = .orthogonal ∧
    oneTwoHodge.swap.toParameters.minHeight = 0 := by
  have hα : oneTwoHodge.toParameters.α = {0} := by
    rw [CyclotomicData.toParameters_α, oneTwoHodge_A, primitiveClasses_singleton,
      show (Finset.Icc 1 1).filter (Nat.Coprime 1) = {1} by decide]
    simp [AddCircle.coe_period]
  have hrec : oneTwoHodge.toParameters.recordedHeights = {-1} := by
    rw [Parameters.recordedHeights_def, hα, Multiset.toFinset_singleton, Finset.sum_singleton]
    simp [oneTwoHodge.toParameters.countingFunction_of_one_le le_rfl]
  have hd : 0 < oneTwoHodge.toParameters.degree := by
    rw [← oneTwoHodge.toParameters.card_recordedHeights, hrec]; simp
  have hmin : oneTwoHodge.toParameters.minHeight = -1 :=
    (oneTwoHodge.toParameters.isLeast_minHeight hd).unique
      ⟨by simp [hrec], by simp [hrec, lowerBounds]⟩
  have hmax : oneTwoHodge.toParameters.maxHeight = -1 :=
    (oneTwoHodge.toParameters.isGreatest_maxHeight hd).unique
      ⟨by simp [hrec], by simp [hrec, upperBounds]⟩
  have hw : oneTwoHodge.weight = 0 := by
    rw [CyclotomicData.weight_def]
    have := oneTwoHodge.toParameters.natCast_weight
    rw [hmin, hmax] at this
    omega
  have hv : oneTwoHodge.hodgeVector = [1] := by
    simp [CyclotomicData.hodgeVector_def, Parameters.hodgeVector_def, ← CyclotomicData.weight_def,
      hw, Parameters.hodgeNumber_def, hmin, hrec]
  have hmA : oneTwoHodge.multOneA = 1 := by simp [← CyclotomicData.count_one_A, oneTwoHodge_A]
  have hmB : oneTwoHodge.multOneB = 0 := by simp [← CyclotomicData.count_one_B, oneTwoHodge_B]
  refine ⟨hw, hv, ?_, hmin, ?_, ?_⟩
  · rw [CyclotomicData.hodgeTwist_def, hw, hmA, hmB]
  · rw [CyclotomicData.type_eq_orthogonal_iff, hw]
    exact Even.zero
  · rw [CyclotomicData.toParameters_swap, oneTwoHodge.toParameters.minHeight_swap hd, hmax]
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
  · rw [CyclotomicData.toParameters_α, twoTwoFour_A,
      show ({2, 2} : Multiset ℕ) = {2} + {2} from rfl, primitiveClasses_add,
      primitiveClasses_singleton,
      show (Finset.Icc 1 2).filter (Nat.Coprime 2) = {1} by decide]
    simp [zigzagHalfQuarter_α]
  · rw [CyclotomicData.toParameters_β, twoTwoFour_B, primitiveClasses_singleton,
      show (Finset.Icc 1 4).filter (Nat.Coprime 4) = {1, 3} by decide]
    simp [zigzagHalfQuarter_β]

example : twoTwoFour.weight = 1 ∧ twoTwoFour.hodgeVector = [1, 1] ∧
    (twoTwoFour.hodgeTwist : ℤ) = -twoTwoFour.toParameters.minHeight ∧
    twoTwoFour.hodgeTwist = 1 ∧ twoTwoFour.type = .symplectic ∧ Even twoTwoFour.degree := by
  have hrec : twoTwoFour.toParameters.recordedHeights = {-1, 0} := by
    rw [twoTwoFour_toParameters]
    exact recordedHeights_zigzagHalfQuarter
  have hd : 0 < twoTwoFour.toParameters.degree := by
    rw [← twoTwoFour.toParameters.card_recordedHeights, hrec]; simp
  have hmin : twoTwoFour.toParameters.minHeight = -1 :=
    (twoTwoFour.toParameters.isLeast_minHeight hd).unique
      ⟨by simp [hrec], by simp [hrec, lowerBounds]⟩
  have hmax : twoTwoFour.toParameters.maxHeight = 0 :=
    (twoTwoFour.toParameters.isGreatest_maxHeight hd).unique
      ⟨by simp [hrec], by simp [hrec, upperBounds]⟩
  have hw : twoTwoFour.weight = 1 := by
    rw [CyclotomicData.weight_def]
    have := twoTwoFour.toParameters.natCast_weight
    rw [hmin, hmax] at this
    omega
  have hv : twoTwoFour.hodgeVector = [1, 1] := by
    simp [CyclotomicData.hodgeVector_def, Parameters.hodgeVector_def, ← CyclotomicData.weight_def,
      hw, List.range_succ, Parameters.hodgeNumber_def, hmin, hrec]
  have hA1 : 1 ∉ twoTwoFour.A := by simp [twoTwoFour_A]
  have hδmin := twoTwoFour.hodgeTwist_eq_neg_minHeight hA1
  have hδ : twoTwoFour.hodgeTwist = 1 := by omega
  have hty : twoTwoFour.type = .symplectic := by
    rw [CyclotomicData.type_eq_symplectic_iff, hw]
    exact odd_one
  exact ⟨hw, hv, hδmin, hδ, hty, twoTwoFour.even_degree_of_type_eq_symplectic hty⟩

-- Negating `zigzagHalfQuarter` fixes it, so swapping preserves its Hodge vector.
example : zigzagHalfQuarter.swap.hodgeVector = [1, 1] := by
  have hneg : -zigzagHalfQuarter = zigzagHalfQuarter := by
    ext x
    · simp only [Parameters.neg_α, zigzagHalfQuarter_α, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton]
      have h2 : -((1 / 2 : ℚ) : AddCircle (1 : ℚ)) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
        sub_eq_zero.mp (by rw [← AddCircle.coe_neg, ← AddCircle.coe_sub]; norm_num)
      rw [h2]
    · simp only [Parameters.neg_β, zigzagHalfQuarter_β, Multiset.insert_eq_cons, Multiset.map_cons,
        Multiset.map_singleton]
      have h14 : -((1 / 4 : ℚ) : AddCircle (1 : ℚ)) = ((3 / 4 : ℚ) : AddCircle (1 : ℚ)) :=
        sub_eq_zero.mp (by rw [← AddCircle.coe_neg, ← AddCircle.coe_sub]; norm_num)
      have h34 : -((3 / 4 : ℚ) : AddCircle (1 : ℚ)) = ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) :=
        sub_eq_zero.mp (by rw [← AddCircle.coe_neg, ← AddCircle.coe_sub]; norm_num)
      rw [h14, h34]
      simp [Multiset.count_cons, Multiset.count_singleton]
      norm_num
      omega
  rw [Parameters.hodgeVector_swap_of_neg_eq hneg]
  have hrec := recordedHeights_zigzagHalfQuarter
  have hd : 0 < zigzagHalfQuarter.degree := by
    rw [← zigzagHalfQuarter.card_recordedHeights, hrec]; simp
  have hmin : zigzagHalfQuarter.minHeight = -1 :=
    (zigzagHalfQuarter.isLeast_minHeight hd).unique ⟨by simp [hrec], by simp [hrec, lowerBounds]⟩
  have hmax : zigzagHalfQuarter.maxHeight = 0 :=
    (zigzagHalfQuarter.isGreatest_maxHeight hd).unique ⟨by simp [hrec], by simp [hrec, upperBounds]⟩
  have hw : zigzagHalfQuarter.weight = 1 := by
    have := zigzagHalfQuarter.natCast_weight; rw [hmin, hmax] at this; omega
  simp [Parameters.hodgeVector_def, hw, List.range_succ, Parameters.hodgeNumber_def, hmin, hrec]

/-- An asymmetric pair `α = {1/4, 1/4, 1/2}`, `β = {1/3, 2/3, 1}` with non-palindromic
Hodge vector `(1, 2)`. -/
noncomputable def asymmetricQuarter : Parameters where
  α := {((1 / 4 : ℚ) : AddCircle (1 : ℚ)), ((1 / 4 : ℚ) : AddCircle (1 : ℚ)),
    ((1 / 2 : ℚ) : AddCircle (1 : ℚ))}
  β := {((1 / 3 : ℚ) : AddCircle (1 : ℚ)), ((2 / 3 : ℚ) : AddCircle (1 : ℚ)),
    ((1 : ℚ) : AddCircle (1 : ℚ))}
  card_eq := rfl
  disjoint := by
    rw [Multiset.disjoint_iff_ne]
    rintro x hx y hy
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
      exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := 0) (by norm_num) (by norm_num)).not.2
        (by norm_num)

example : asymmetricQuarter.hodgeVector = [1, 2] ∧
    asymmetricQuarter.swap.hodgeVector = [2, 1] := by
  have hne : ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ≠ ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ioc (a := 0) (by norm_num) (by norm_num)).not.2 (by norm_num)
  have hZ14 : asymmetricQuarter.countingFunction (1 / 4) = 2 := by
    simp only [Parameters.countingFunction_def, asymmetricQuarter, Multiset.insert_eq_cons,
      Multiset.filter_cons, Multiset.filter_singleton,
      rep_coe_of_mem (show (1 / 4 : ℚ) ∈ Ioc 0 1 by norm_num), rep_half,
      rep_coe_of_mem (show (1 / 3 : ℚ) ∈ Ioc 0 1 by norm_num),
      rep_coe_of_mem (show (2 / 3 : ℚ) ∈ Ioc 0 1 by norm_num),
      rep_coe_of_mem (show (1 : ℚ) ∈ Ioc 0 1 by norm_num)]
    norm_num
  have hZ12 : asymmetricQuarter.countingFunction (1 / 2) = 2 := by
    simp only [Parameters.countingFunction_def, asymmetricQuarter, Multiset.insert_eq_cons,
      Multiset.filter_cons, Multiset.filter_singleton,
      rep_coe_of_mem (show (1 / 4 : ℚ) ∈ Ioc 0 1 by norm_num), rep_half,
      rep_coe_of_mem (show (1 / 3 : ℚ) ∈ Ioc 0 1 by norm_num),
      rep_coe_of_mem (show (2 / 3 : ℚ) ∈ Ioc 0 1 by norm_num),
      rep_coe_of_mem (show (1 : ℚ) ∈ Ioc 0 1 by norm_num)]
    norm_num
  have hrec : asymmetricQuarter.recordedHeights = {0, 1, 1} := by
    rw [Parameters.recordedHeights_def]
    have hα : asymmetricQuarter.α = ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ::ₘ
        ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ::ₘ {((1 / 2 : ℚ) : AddCircle (1 : ℚ))} := rfl
    rw [hα, Multiset.toFinset_cons, Multiset.toFinset_cons, Multiset.toFinset_singleton,
      Finset.insert_idem, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton]
    have hc14 : Multiset.count ((1 / 4 : ℚ) : AddCircle (1 : ℚ))
        (((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ::ₘ ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ::ₘ
          {((1 / 2 : ℚ) : AddCircle (1 : ℚ))}) = 2 := by
      rw [Multiset.count_cons_self, Multiset.count_cons_self, Multiset.count_singleton,
        ite_eq_right hne]
    have hc12 : Multiset.count ((1 / 2 : ℚ) : AddCircle (1 : ℚ))
        (((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ::ₘ ((1 / 4 : ℚ) : AddCircle (1 : ℚ)) ::ₘ
          {((1 / 2 : ℚ) : AddCircle (1 : ℚ))}) = 1 := by
      rw [Multiset.count_cons_of_ne hne.symm, Multiset.count_cons_of_ne hne.symm,
        Multiset.count_singleton, ite_eq_left rfl]
    rw [hc14, hc12, rep_coe_of_mem (show (1 / 4 : ℚ) ∈ Ioc 0 1 by norm_num), rep_half, hZ14, hZ12]
    ext z
    simp only [Multiset.range_succ, Multiset.range_zero, Multiset.map_cons, Multiset.map_zero,
      Multiset.insert_eq_cons, Multiset.count_add, Multiset.count_cons, Multiset.count_singleton]
    norm_num
    omega
  have hd : 0 < asymmetricQuarter.degree := by
    rw [← asymmetricQuarter.card_recordedHeights, hrec]; simp
  have hmin : asymmetricQuarter.minHeight = 0 :=
    (asymmetricQuarter.isLeast_minHeight hd).unique ⟨by simp [hrec], by simp [hrec, lowerBounds]⟩
  have hmax : asymmetricQuarter.maxHeight = 1 :=
    (asymmetricQuarter.isGreatest_maxHeight hd).unique ⟨by simp [hrec], by simp [hrec, upperBounds]⟩
  have hw : asymmetricQuarter.weight = 1 := by
    have := asymmetricQuarter.natCast_weight; rw [hmin, hmax] at this; omega
  have hv : asymmetricQuarter.hodgeVector = [1, 2] := by
    simp [Parameters.hodgeVector_def, hw, List.range_succ, Parameters.hodgeNumber_def, hmin, hrec]
  refine ⟨hv, ?_⟩
  rw [asymmetricQuarter.hodgeVector_swap, hv]
  rfl

-- The empty datum has Hodge twist `0` and orthogonal type.
example : (default : CyclotomicData).hodgeTwist = 0 ∧
    (default : CyclotomicData).type = .orthogonal :=
  ⟨CyclotomicData.hodgeTwist_default, CyclotomicData.type_default⟩

end TauCeti.Hypergeometric.Examples
