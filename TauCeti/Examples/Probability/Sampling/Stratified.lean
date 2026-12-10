/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Sampling.Stratified

/-!
# Stratifying a two-point population

Each singleton stratum is sampled once. The estimate recovers the exact target mean for every
observable. Omitting the second stratum biases the estimate for its indicator.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Examples

private noncomputable def target : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (dirac false + dirac true)

private theorem atom (b : Bool) : target.real {b} = 1 / 2 := by
  cases b <;> norm_num [measureReal_def, target, smul_apply, add_apply]

/-- Sampling one value from each singleton stratum gives the exact answer for any observable. -/
theorem stratifiedEstimator_two_atoms (f : Bool → ℝ) :
    let Q : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (dirac false + dirac true)
    stratifiedEstimator Q id (fun _ ↦ 1) (fun i (_ : Unit) ↦ i.1) f () =
      ∫ x, f x ∂Q := by
  intro Q
  have mass (b : Bool) : Q.real {b} = 1 / 2 := by simpa only [Q, target] using atom b
  simp only [stratifiedEstimator_apply, Fintype.sum_sigma]
  simp only [Set.preimage_id_eq, Nat.cast_one, div_one, Fin.sum_univ_one, Fintype.sum_bool]
  rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp))]
  simp only [id_eq, ENNReal.toReal_inv, ENNReal.toReal_ofNat, integral_dirac, smul_eq_mul]
  rw [mass true, mass false]
  ring

/-- Leaving out the true stratum gives zero for its indicator, whose population mean is one half. -/
theorem stratifiedEstimator_missing_stratum :
    let Q : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (dirac false + dirac true)
    let f := fun b : Bool ↦ if b then (1 : ℝ) else 0
    stratifiedEstimator Q id (fun b ↦ if b then 0 else 1) (fun i (_ : Unit) ↦ i.1) f () = 0 ∧
      (∫ x, f x ∂Q) = 1 / 2 := by
  intro Q f
  constructor
  · simp only [stratifiedEstimator_apply, Fintype.sum_sigma, Fintype.sum_bool]
    simp [f]
  · rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp))]
    norm_num [f, smul_eq_mul]

/-- A zero-draw stratum of zero mass does not affect the integral of any observable. -/
theorem stratifiedEstimator_omits_null_atom (f : Bool → ℝ) :
    stratifiedEstimator (dirac false) id (fun b ↦ if b then 0 else 1)
      (fun i (_ : Unit) ↦ i.1) f () = ∫ x, f x ∂dirac false := by
  simp only [stratifiedEstimator_apply, Fintype.sum_sigma, Fintype.sum_bool, integral_dirac]
  simp [measureReal_def]

end TauCeti.Examples
