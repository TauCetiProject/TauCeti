/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Fin
public import TauCeti.RepresentationTheory.ClassicalGroups.GelfandTsetlin.Basic

/-!
# The integral branching coefficient for general linear groups

The branching integer for `GL (m + 1) ↓ GL m` multiplies the differences of shifted
weights between each entry of the interlacing defect sets and every entry of the smaller weight.
Interlacing keeps all these differences nonzero and bounds their sizes by the spread of the
larger weight plus `m - 1`.

## References

Levent Alpöge's Lean formalization of the Riemann hypothesis defines the intervals in
`Formalism.BranchingDeterminantCap.rset` and states the nonvanishing and bound in
`Formalism.BranchingDeterminantCap.CapConst`, both in
`Formalism/BranchSandwichDivisors/StatementR.lean`.
-/

public section

namespace TauCeti

open Finset

/-- The integers from `λᵢ₊₁` through `min(λᵢ, λᵢ₊₁ + D₀)`, with `σᵢ` erased, where
`D₀ = ∑ⱼ (σⱼ - λⱼ₊₁)`. -/
def interlacingDefectSet (m : ℕ) (lam : Fin (m + 1) → ℤ) (sigma : Fin m → ℤ) (i : Fin m) :
    Finset ℤ :=
  (Icc (lam i.succ) (min (lam i.castSucc) (lam i.succ + ∑ j : Fin m, (sigma j - lam j.succ)))).erase
    (sigma i)

/-- The branching integer `c_Br` is the product of `(v - i) - (σⱼ - j)` over the defect entries
`v` at each index `i` and all indices `j` of the smaller weight. -/
def branchingInteger (m : ℕ) (lam : Fin (m + 1) → ℤ) (sigma : Fin m → ℤ) : ℤ :=
  ∏ i : Fin m, ∏ v ∈ interlacingDefectSet m lam sigma i,
    ∏ j : Fin m, ((v - (i : ℕ)) - (sigma j - (j : ℕ)))

section API

variable {m : ℕ} {lam : Fin (m + 1) → ℤ} {sigma : Fin m → ℤ} {i : Fin m} {v : ℤ}

@[simp]
theorem mem_interlacingDefectSet :
    v ∈ interlacingDefectSet m lam sigma i ↔ v ≠ sigma i ∧ lam i.succ ≤ v ∧
      v ≤ min (lam i.castSucc) (lam i.succ + ∑ j : Fin m, (sigma j - lam j.succ)) := by
  simp only [interlacingDefectSet, mem_erase, mem_Icc]

theorem sigma_notMem_interlacingDefectSet : sigma i ∉ interlacingDefectSet m lam sigma i := by
  simp

/-- Every entry of the defect set at `i` lies between `λᵢ₊₁` and `λᵢ`. -/
theorem mem_Icc_of_mem_interlacingDefectSet (hv : v ∈ interlacingDefectSet m lam sigma i) :
    v ∈ Icc (lam i.succ) (lam i.castSucc) := by
  obtain ⟨-, hvLow, hvHigh⟩ := mem_interlacingDefectSet.mp hv
  exact mem_Icc.mpr ⟨hvLow, hvHigh.trans (min_le_left _ _)⟩

/-- For interlacing weights, the number of defects in row `i` is the smaller of the
adjacent weight gap and the total defect `∑ j, (σⱼ - λⱼ₊₁)`. -/
theorem card_interlacingDefectSet (h : Interlaces sigma lam) (i : Fin m) :
    (interlacingDefectSet m lam sigma i).card =
      (min (lam i.castSucc - lam i.succ) (∑ j : Fin m, (sigma j - lam j.succ))).toNat := by
  have hrow : sigma i - lam i.succ ≤ ∑ j : Fin m, (sigma j - lam j.succ) :=
    single_le_sum (fun j _ ↦ sub_nonneg.mpr (h.succ_le j)) (mem_univ i)
  have hmem : sigma i ∈ Icc (lam i.succ)
      (min (lam i.castSucc) (lam i.succ + ∑ j : Fin m, (sigma j - lam j.succ))) :=
    mem_Icc.mpr ⟨h.succ_le i, le_min (h.le_castSucc i) (by omega)⟩
  rw [interlacingDefectSet, card_erase_of_mem hmem, Int.card_Icc]
  omega

variable (m lam sigma)

theorem branchingInteger_def : branchingInteger m lam sigma =
    ∏ i : Fin m, ∏ v ∈ interlacingDefectSet m lam sigma i,
      ∏ j : Fin m, ((v - (i : ℕ)) - (sigma j - (j : ℕ))) := (rfl)

@[simp]
theorem branchingInteger_zero (lam : Fin 1 → ℤ) (sigma : Fin 0 → ℤ) :
    branchingInteger 0 lam sigma = 1 := by
  simp [branchingInteger_def]

end API

/-- For interlacing weights, the branching integer is nonzero and bounded in absolute value
by `(λ₀ - λₘ + m - 1)^(m * D₁)`, where `D₁` is the sum of the sizes of the defect sets. -/
theorem branchingInteger_ne_zero_and_abs_le (m : ℕ) (lam : Fin (m + 1) → ℤ) (sigma : Fin m → ℤ)
    (hinterlace : Interlaces sigma lam) :
    branchingInteger m lam sigma ≠ 0 ∧
      |branchingInteger m lam sigma| ≤
        (lam 0 - lam (Fin.last m) + (m : ℤ) - 1) ^
          (m * ∑ i : Fin m, (interlacingDefectSet m lam sigma i).card) := by
  have hlam : Antitone lam :=
    Fin.antitone_iff_succ_le.mpr fun i ↦ (hinterlace.succ_le i).trans (hinterlace.le_castSucc i)
  constructor
  · rw [branchingInteger_def]
    refine prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun v hv ↦
      prod_ne_zero_iff.mpr fun j _ ↦ ?_
    obtain ⟨hvLow, hvHigh⟩ := mem_Icc.mp (mem_Icc_of_mem_interlacingDefectSet hv)
    rcases lt_trichotomy j i with hji | rfl | hij
    · have h : v ≤ sigma j :=
        hvHigh.trans ((hlam (Fin.succ_le_castSucc_iff.mpr hji)).trans (hinterlace.succ_le j))
      omega
    · have h : v ≠ sigma j := (mem_interlacingDefectSet.mp hv).1
      omega
    · have h : sigma j ≤ v :=
        (hinterlace.le_castSucc j).trans ((hlam (Fin.succ_le_castSucc_iff.mpr hij)).trans hvLow)
      omega
  · rw [branchingInteger_def]
    simp only [abs_prod]
    -- The base of the power is also the upper bound for each absolute factor.
    set bound := lam 0 - lam (Fin.last m) + (m : ℤ) - 1 with hbound
    calc
      _ ≤ ∏ i : Fin m, ∏ _v ∈ interlacingDefectSet m lam sigma i, ∏ _j : Fin m, bound := by
        refine prod_le_prod₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ abs_nonneg _) ?_
        intro i _
        refine prod_le_prod₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ abs_nonneg _) ?_
        intro v hv
        refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) ?_
        intro j _
        obtain ⟨hvLow, hvHigh⟩ := mem_Icc.mp (mem_Icc_of_mem_interlacingDefectSet hv)
        have hvMin := (hlam (Fin.le_last i.succ)).trans hvLow
        have hvMax := hvHigh.trans (hlam (Fin.zero_le i.castSucc))
        have hsMin := (hlam (Fin.le_last j.succ)).trans (hinterlace.succ_le j)
        have hsMax := (hinterlace.le_castSucc j).trans (hlam (Fin.zero_le j.castSucc))
        have hi := i.isLt
        have hj := j.isLt
        rw [hbound]
        exact abs_le.mpr ⟨by omega, by omega⟩
      _ = _ := by
        simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul, prod_pow_eq_pow_sum, mul_sum]

end TauCeti
