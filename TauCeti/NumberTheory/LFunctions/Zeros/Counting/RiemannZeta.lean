/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Data.RiemannZeta
public import TauCeti.NumberTheory.LFunctions.Zeros.Counting.Basic
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity

/-!
# Counting the zeros of the Riemann zeta function

The function counting the nontrivial zeros of the Riemann zeta function of positive ordinate is
the sum of their multiplicities over any finite window containing that ordinate.

## Main results

* `TauCeti.LFunctions.zeroCountingFunction_riemannZetaData_eq_sum`: the zeta zero count as a
  finite sum of multiplicities.
-/

public section

open Set

namespace TauCeti.LFunctions

/-- The zeta zero count at a height at most T is the sum of the multiplicities of the positive
ordinates at most that height among the zeros in the window of height T. -/
theorem zeroCountingFunction_riemannZetaData_eq_sum {T t : ℝ} (ht : t ≤ T) :
    (riemannZetaData.zeroCountingFunction t : ℝ) =
      ∑ ρ ∈ zetaZerosWithinHeight T,
        if 0 < ρ.im ∧ ρ.im ≤ t then (zetaZeroMult ρ : ℝ) else 0 := by
  classical
  have hnat : riemannZetaData.zeroCountingFunction t =
      ∑ ρ ∈ (zetaZerosWithinHeight T).filter (fun ρ ↦ 0 < ρ.im ∧ ρ.im ≤ t),
        zetaZeroMult ρ := by
    rw [AnalyticLFunctionData.zeroCountingFunction_def, zeroCount_def, riemannZetaData_completed]
    simp_rw [← zetaZeroMult_def]
    refine finsum_mem_eq_sum_of_subset _ ?_ ?_
    · intro ρ hρ
      have hz : zetaZeroMult ρ ≠ 0 := hρ.2
      have hmem : ρ.re ∈ Icc (0 : ℝ) 1 ∧ ρ.im ∈ Ioc 0 t := hρ.1
      simp only [Finset.coe_filter, mem_ofPred_eq, mem_zetaZerosWithinHeight]
      exact ⟨⟨hz, abs_le.mpr ⟨by linarith [hmem.2.1, hmem.2.2], hmem.2.2.trans ht⟩⟩,
        hmem.2.1, hmem.2.2⟩
    · intro ρ hρ
      simp only [Finset.coe_filter, mem_ofPred_eq, mem_zetaZerosWithinHeight] at hρ
      have hr := re_mem_Ioo_of_zetaZeroMult_ne_zero hρ.1.1
      exact ⟨⟨hr.1.le, hr.2.le⟩, hρ.2.1, hρ.2.2⟩
  rw [hnat, Nat.cast_sum, Finset.sum_filter]

end TauCeti.LFunctions
