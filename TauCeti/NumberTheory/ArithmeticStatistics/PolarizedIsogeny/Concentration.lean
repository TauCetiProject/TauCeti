/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Concentration of square mass in polarized isogeny decompositions

The isogeny decomposition of a principally polarized abelian variety produces nonnegative block
sizes with a fixed total dimension.  This file records the elementary convex estimate used to show
that square mass is concentrated only when one block is nearly the whole dimension.  The statement
is formulated for an arbitrary finite family, so it can be reused before introducing the arithmetic
objects whose block sizes it bounds.
-/

public section

namespace TauCeti.ArithmeticStatistics

private theorem sum_sq_le_convex_concentration_of_half_lt {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    {ε g : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ ε * g) (hsum : ∑ i ∈ s, x i = g) (hs : s.Nonempty) :
    ∑ i ∈ s, x i ^ 2 ≤ (ε ^ 2 + (1 - ε) ^ 2) * g ^ 2 := by
  classical
  have hg : 0 ≤ g := by
    rw [← hsum]
    exact Finset.sum_nonneg fun i hi ↦ (hx i hi).1
  have hcoef : 1 / 2 ≤ ε ^ 2 + (1 - ε) ^ 2 := by
    nlinarith [sq_nonneg (ε - 1 / 2)]
  obtain ⟨i, hi, hmax⟩ := s.exists_mem_eq_sup' hs x
  let m : ℝ := x i
  have hm_nonneg : 0 ≤ m := by
    exact (hx i hi).1
  have hm_upper : m ≤ ε * g := by
    exact (hx i hi).2
  have hxi_le : ∀ j ∈ s, x j ≤ m := by
    intro j hj
    dsimp [m]
    exact (Finset.le_sup' x hj).trans_eq hmax
  let t := s.erase i
  have hsum_t : ∑ j ∈ t, x j = g - m := by
    have h := Finset.sum_erase_add s x hi
    rw [hsum] at h
    dsimp [t, m]
    linarith
  have hsq_t : ∑ j ∈ t, x j ^ 2 ≤ (g - m) ^ 2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg
      (s := t) (f := x) (fun j hj ↦ (hx j (Finset.mem_of_mem_erase hj)).1)
    simpa [hsum_t] using h
  have hsq_split : (∑ j ∈ s, x j ^ 2) = m ^ 2 + ∑ j ∈ t, x j ^ 2 := by
    have h := Finset.sum_erase_add s (fun j ↦ x j ^ 2) hi
    dsimp [t, m]
    linarith
  by_cases hm : m < g / 2
  · have hsq_le : (∑ j ∈ s, x j ^ 2) ≤ m * g := by
      calc
        (∑ j ∈ s, x j ^ 2) ≤ ∑ j ∈ s, m * x j := by
          apply Finset.sum_le_sum
          intro j hj
          have h := mul_le_mul_of_nonneg_right (hxi_le j hj) (hx j hj).1
          simpa [pow_two, mul_comm] using h
        _ = m * g := by rw [← Finset.mul_sum, hsum]
    nlinarith [hm_nonneg]
  · have hm_half : g / 2 ≤ m := le_of_not_gt hm
    have hprod : 0 ≤ 2 * (ε * g - m) * (m + ε * g - g) := by
      have h₁ : 0 ≤ ε * g - m := sub_nonneg.mpr hm_upper
      have hεg : g / 2 ≤ ε * g := hm_half.trans hm_upper
      have h₂ : 0 ≤ m + ε * g - g := by nlinarith [hm_half, hεg]
      exact mul_nonneg (mul_nonneg (by norm_num) h₁) h₂
    nlinarith [hsq_split, hsq_t, hprod]

/--
**Convex concentration of square mass.**  If nonnegative numbers have total mass `g` and each is
at most `ε g`, their sum of squares is at most the value obtained from the extreme pair `ε g` and
`(1 - ε) g`.
-/
theorem sum_sq_le_convex_concentration {ι : Type*} (s : Finset ι) (x : ι → ℝ) {ε g : ℝ}
    (hx : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ ε * g) (hsum : ∑ i ∈ s, x i = g) :
    ∑ i ∈ s, x i ^ 2 ≤ (ε ^ 2 + (1 - ε) ^ 2) * g ^ 2 := by
  classical
  by_cases hs : s.Nonempty
  · by_cases heps : ε ≤ 1 / 2
    · have hsq_le : (∑ i ∈ s, x i ^ 2) ≤ ε * g ^ 2 := by
        calc
          (∑ i ∈ s, x i ^ 2) ≤ ∑ i ∈ s, (ε * g) * x i := by
            apply Finset.sum_le_sum
            intro i hi
            have h := mul_le_mul_of_nonneg_right (hx i hi).2 (hx i hi).1
            simpa [pow_two, mul_comm] using h
          _ = ε * g ^ 2 := by rw [← Finset.mul_sum, hsum]; ring
      have hεg : 0 ≤ 1 - ε := by linarith
      have hhalf : 0 ≤ 1 - 2 * ε := by linarith
      have hfac : 0 ≤ (1 - ε) * (1 - 2 * ε) * g ^ 2 := by
        exact mul_nonneg (mul_nonneg hεg hhalf) (sq_nonneg g)
      nlinarith [hsq_le, hfac]
    · exact sum_sq_le_convex_concentration_of_half_lt s x hx hsum hs
  · have hs' : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
    rw [hs']
    simp only [Finset.sum_empty]
    positivity

end TauCeti.ArithmeticStatistics
