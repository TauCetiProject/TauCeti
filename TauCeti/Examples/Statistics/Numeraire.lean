/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.EValue.Numeraire.Log
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Examples of numeraires for the logarithm

The null hypothesis on `Bool` with one law, the Dirac mass at `false`, has the e-variables `Y` with
`Y false ≤ 1`. The observation `true` is impossible under the null, and the function with value `1`
at `false` and `∞` at `true` is a numeraire for every finite measure `P`. Since numeraires are
unique up to `P`-null sets, the value `∞` at `true` is necessary only if `P {true} ≠ 0`. The
integral of the ratios is at most `P {false}`, which is the measure of the set where this numeraire
is positive and finite. This bound cannot be replaced with the total mass of `P`, which is also a
bound for functions smaller than the numeraire.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti

/-- A numeraire for the null `{δ_false}` on `Bool`, chosen to be infinite at `true`, which is
impossible under the null. If `P {true} = 0`, its value at `true` could be any other one. -/
example (P : Measure Bool) :
    let X : Bool → ℝ≥0∞ := fun b ↦ if b then ∞ else 1
    ∫⁻ b, X b ∂(Measure.dirac false) ≤ 1 ∧ P {b | X b ≠ 0 ∧ X b ≠ ∞} = P {false} ∧
      ∀ Y : Bool → ℝ≥0∞, ∫⁻ b, Y b ∂(Measure.dirac false) ≤ 1 →
        ∫⁻ b, Y b / X b ∂P ≤ P {b | X b ≠ 0 ∧ X b ≠ ∞} := by
  intro X
  have hX : {b | X b ≠ 0 ∧ X b ≠ ∞} = {false} := by ext b; cases b <;> simp [X]
  refine ⟨by simp [X], by rw [hX], fun Y hY ↦ ?_⟩
  rw [lintegral_dirac] at hY
  rw [hX]
  simpa [X, lintegral_fintype] using mul_le_mul_left hY (P {false})

/-- With the total mass of `P` in place of `P {X ≠ 0 ∧ X ≠ ∞}`, the bound on the ratios does not
characterize the numeraire: for the null `{δ_false}` and the uniform measure on `Bool`, it also
holds for the e-variable with value `1 / 2` at `false`. -/
example :
    let P : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count
    let X : Bool → ℝ≥0∞ := fun b ↦ if b then ∞ else 2⁻¹
    ∫⁻ b, X b ∂(Measure.dirac false) ≤ 1 ∧
      ∀ Y : Bool → ℝ≥0∞, ∫⁻ b, Y b ∂(Measure.dirac false) ≤ 1 → ∫⁻ b, Y b / X b ∂P ≤ P univ := by
  intro P X
  refine ⟨by simp [X], fun Y hY ↦ ?_⟩
  rw [lintegral_dirac] at hY
  have hP : P univ = 1 := by
    rw [← lintegral_one, lintegral_smul_measure, lintegral_count, tsum_bool, one_add_one_eq_two,
      smul_eq_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  rw [hP, lintegral_smul_measure, lintegral_count, tsum_bool]
  simpa [X, div_eq_mul_inv, mul_left_comm, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
    using hY

end TauCeti
