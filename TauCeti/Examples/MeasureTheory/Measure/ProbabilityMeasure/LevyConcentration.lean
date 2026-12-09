/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.LevyConcentration
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex

/-!
# Checks: the concentration function of a real law

These examples check the concentration function `Q(ν, δ) = sup_u ν((u - δ, u + δ))` on two laws.

* A point mass has `Q = 0` at radius `0`, because the interval `(u, u)` is empty, and `Q = 1` at
  each positive radius.
* The law with atoms of mass `1/2` at `0` and at `1` has `Q = 1/2` at radius `1/2`: an open
  interval of length `1` does not contain both atoms. The closed interval `[0, 1]` of radius `1/2`
  has mass `1`, so closed intervals would give `1`.
-/

open MeasureTheory Set
open scoped ENNReal

public noncomputable section

namespace TauCeti.Examples.LevyConcentration

-- A point mass has concentration `0` at radius `0`: the strict intervals are empty.
example (x : ℝ) : (diracProba x).concentration 0 = 0 :=
  ProbabilityMeasure.concentration_zero _

-- A point mass has concentration `1` at each positive radius.
example (x δ : ℝ) (hδ : 0 < δ) : (diracProba x).concentration δ = 1 :=
  ProbabilityMeasure.concentration_diracProba_of_pos x hδ

/-- The law with atoms of mass `1/2` at `0` and at `1`. -/
def twoAtoms : ProbabilityMeasure ℝ :=
  ProbabilityMeasure.convexComb ENNReal.inv_two_add_inv_two (diracProba 0) (diracProba 1)

/-- The mass of a set under `twoAtoms` is half the number of atoms in it. -/
private theorem measureReal_twoAtoms (s : Set ℝ) :
    (twoAtoms : Measure ℝ).real s = 2⁻¹ * s.indicator 1 0 + 2⁻¹ * s.indicator 1 1 := by
  by_cases h0 : (0 : ℝ) ∈ s
  · by_cases h1 : (1 : ℝ) ∈ s
    · simp only [twoAtoms, measureReal_def, ProbabilityMeasure.toMeasure_convexComb,
        FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        diracProba_toMeasure_apply_of_mem h0, diracProba_toMeasure_apply_of_mem h1, mul_one,
        ENNReal.inv_two_add_inv_two, indicator_of_mem h0, indicator_of_mem h1, Pi.one_apply,
        ENNReal.toReal_one]
      norm_num
    · simp [twoAtoms, measureReal_def, h0, h1]
  · by_cases h1 : (1 : ℝ) ∈ s
    · simp [twoAtoms, measureReal_def, h0, h1]
    · simp [twoAtoms, measureReal_def, h0, h1]

-- For equal atoms at `0` and `1`, the radius `1/2` gives concentration `1/2`.
example : twoAtoms.concentration (1 / 2) = 1 / 2 := by
  refine le_antisymm (ProbabilityMeasure.concentration_le_of_forall fun u ↦ ?_) ?_
  · -- An open interval of length `1` does not contain both atoms.
    rw [measureReal_twoAtoms]
    by_cases h0 : (0 : ℝ) ∈ Ioo (u - 1 / 2) (u + 1 / 2)
    · have h1 : (1 : ℝ) ∉ Ioo (u - 1 / 2) (u + 1 / 2) := fun h1 ↦ by linarith [h0.1, h1.2]
      rw [indicator_of_mem h0, indicator_of_notMem h1]
      norm_num
    · rw [indicator_of_notMem h0]
      by_cases h1 : (1 : ℝ) ∈ Ioo (u - 1 / 2) (u + 1 / 2)
      · rw [indicator_of_mem h1]
        norm_num
      · rw [indicator_of_notMem h1]
        norm_num
  · -- The interval centred at `0` contains the atom `0` and not the atom `1`.
    have h := twoAtoms.measureReal_Ioo_le_concentration 0 (1 / 2)
    have h0 : (0 : ℝ) ∈ Ioo (0 - 1 / 2) (0 + 1 / 2) := ⟨by norm_num, by norm_num⟩
    have h1 : (1 : ℝ) ∉ Ioo (0 - 1 / 2) (0 + 1 / 2) := fun h1 ↦ by linarith [h1.2]
    rw [measureReal_twoAtoms, indicator_of_mem h0, indicator_of_notMem h1] at h
    norm_num at h ⊢
    exact h

-- Closed intervals would give `1`: the closed interval `[0, 1]` of radius `1/2` holds both atoms.
example : (twoAtoms : Measure ℝ).real (Icc (1 / 2 - 1 / 2) (1 / 2 + 1 / 2)) = 1 := by
  rw [measureReal_twoAtoms, indicator_of_mem (by norm_num), indicator_of_mem (by norm_num)]
  norm_num

end TauCeti.Examples.LevyConcentration
