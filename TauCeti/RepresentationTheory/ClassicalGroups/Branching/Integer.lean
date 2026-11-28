/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Fin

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
See the IntegralWeylModulesOfGeneralLinearGroups roadmap at revision
`99c986c049c735a69050e03494c5a1c4fd36d896` (README §1.1 and `Suggested.lean`, lines 148–149).
-/

public section

namespace TauCeti

open Finset

/-- The integers from `λᵢ₊₁` through `min(λᵢ, λᵢ₊₁ + D₀)`, with `σᵢ` erased, where
`D₀ = ∑ⱼ (σⱼ - λⱼ₊₁)`. -/
@[expose] def interlacingDefectSet (m : ℕ) (lam : Fin (m + 1) → ℤ) (sigma : Fin m → ℤ) (i : Fin m) :
    Finset ℤ :=
  (Icc (lam i.succ) (min (lam i.castSucc) (lam i.succ + ∑ j : Fin m, (sigma j - lam j.succ)))).erase
    (sigma i)

/-- The branching integer `c_Br` is the product of `(v - i) - (σⱼ - j)` over the defect entries
`v` at each index `i` and all indices `j` of the smaller weight. -/
@[expose] def branchingInteger (m : ℕ) (lam : Fin (m + 1) → ℤ) (sigma : Fin m → ℤ) : ℤ :=
  ∏ i : Fin m, ∏ v ∈ interlacingDefectSet m lam sigma i,
    ∏ j : Fin m, ((v - (i : ℕ)) - (sigma j - (j : ℕ)))

/-- For interlacing weights, the branching integer is nonzero and bounded in absolute value
by `(λ₀ - λₘ + m - 1)^(m * D₁)`, where `D₁` is the sum of the sizes of the defect sets. -/
theorem branchingInteger_ne_zero_and_abs_le (m : ℕ) (lam : Fin (m + 1) → ℤ) (sigma : Fin m → ℤ)
    (hinterlace : ∀ i : Fin m, sigma i ≤ lam i.castSucc ∧ lam i.succ ≤ sigma i) :
    branchingInteger m lam sigma ≠ 0 ∧
      |branchingInteger m lam sigma| ≤
        (lam 0 - lam (Fin.last m) + (m : ℤ) - 1) ^
          (m * ∑ i : Fin m, (interlacingDefectSet m lam sigma i).card) := by
  have hlam : Antitone lam :=
    Fin.antitone_iff_succ_le.mpr fun i ↦ (hinterlace i).2.trans (hinterlace i).1
  have defectBounds (i : Fin m) (v : ℤ) (hv : v ∈ interlacingDefectSet m lam sigma i) :
      lam i.succ ≤ v ∧ v ≤ lam i.castSucc := by
    have h := mem_Icc.mp (mem_of_mem_erase hv)
    exact ⟨h.1, h.2.trans (min_le_left _ _)⟩
  constructor
  · unfold branchingInteger
    refine prod_ne_zero_iff.mpr fun i _ ↦ prod_ne_zero_iff.mpr fun v hv ↦
      prod_ne_zero_iff.mpr fun j _ ↦ ?_
    obtain ⟨hvLow, hvHigh⟩ := defectBounds i v hv
    rcases lt_trichotomy j i with hji | rfl | hij
    · have h : v ≤ sigma j :=
        hvHigh.trans ((hlam (Fin.succ_le_castSucc_iff.mpr hji)).trans (hinterlace j).2)
      omega
    · have h : v ≠ sigma j := ne_of_mem_erase hv
      omega
    · have h : sigma j ≤ v :=
        (hinterlace j).1.trans ((hlam (Fin.succ_le_castSucc_iff.mpr hij)).trans hvLow)
      omega
  · simp only [branchingInteger, abs_prod]
    let bound := lam 0 - lam (Fin.last m) + (m : ℤ) - 1
    -- The base of the power is also the upper bound for each absolute factor.
    change _ ≤ bound ^ _
    calc
      _ ≤ ∏ i : Fin m, ∏ _v ∈ interlacingDefectSet m lam sigma i, ∏ _j : Fin m, bound := by
        refine prod_le_prod₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ abs_nonneg _) ?_
        intro i _
        refine prod_le_prod₀ (fun _ _ ↦ prod_nonneg fun _ _ ↦ abs_nonneg _) ?_
        intro v hv
        refine prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) ?_
        intro j _
        obtain ⟨hvLow, hvHigh⟩ := defectBounds i v hv
        have hvMin := (hlam (Fin.le_last i.succ)).trans hvLow
        have hvMax := hvHigh.trans (hlam (Fin.zero_le i.castSucc))
        have hsMin := (hlam (Fin.le_last j.succ)).trans (hinterlace j).2
        have hsMax := (hinterlace j).1.trans (hlam (Fin.zero_le j.castSucc))
        have hi := i.isLt
        have hj := j.isLt
        dsimp [bound]
        exact abs_le.mpr ⟨by omega, by omega⟩
      _ = _ := by
        simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul, prod_pow_eq_pow_sum, mul_sum]

end TauCeti
