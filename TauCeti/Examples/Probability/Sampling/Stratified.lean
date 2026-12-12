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
observable. Omitting the second stratum biases the estimate for its indicator. Omitting a
zero-mass stratum still gives the exact integral.
-/

public section

open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Examples

open TauCeti.Probability

/-- The uniform two-atom target used in the stratified sampling examples. -/
noncomputable def stratifiedTwoAtomTarget : Measure Bool :=
  (2 : ℝ≥0∞)⁻¹ • (dirac false + dirac true)

private theorem atom (b : Bool) : stratifiedTwoAtomTarget.real {b} = 1 / 2 := by
  cases b <;> norm_num [measureReal_def, stratifiedTwoAtomTarget, smul_apply, add_apply]

private theorem integral_target (f : Bool → ℝ) :
    ∫ b, f b ∂stratifiedTwoAtomTarget = (f false + f true) / 2 := by
  rw [stratifiedTwoAtomTarget, integral_smul_measure, integral_add_measure
    (integrable_dirac (by simp)) (integrable_dirac (by simp))]
  simp [smul_eq_mul, div_eq_inv_mul]

/-- Sampling one value from each singleton stratum gives the exact answer for any observable. -/
theorem stratifiedEstimator_two_atoms (f : Bool → ℝ) :
    stratifiedEstimator stratifiedTwoAtomTarget id (fun _ ↦ 1) (fun i (_ : Unit) ↦ i.1) f () =
      ∫ x, f x ∂stratifiedTwoAtomTarget := by
  simp only [stratifiedEstimator_apply, Fintype.sum_sigma]
  simp only [Set.preimage_id_eq, Nat.cast_one, div_one, Fin.sum_univ_one, Fintype.sum_bool]
  simp only [id_eq, atom, integral_target]
  ring

/-- Leaving out the true stratum gives zero for its indicator, whose population mean is one half. -/
theorem stratifiedEstimator_missing_stratum :
    let f := fun b : Bool ↦ if b then (1 : ℝ) else 0
    stratifiedEstimator stratifiedTwoAtomTarget id (fun b ↦ if b then 0 else 1)
      (fun i (_ : Unit) ↦ i.1) f () = 0 ∧
      (∫ x, f x ∂stratifiedTwoAtomTarget) = 1 / 2 := by
  intro f
  constructor
  · simp only [stratifiedEstimator_apply, Fintype.sum_sigma, Fintype.sum_bool]
    simp [f]
  · norm_num [integral_target, f]

/-- With no draws from the zero-mass stratum, the stratified estimate still equals the integral
of every observable. -/
theorem stratifiedEstimator_omits_null_atom (f : Bool → ℝ) :
    stratifiedEstimator (dirac false) id (fun b ↦ if b then 0 else 1)
      (fun i (_ : Unit) ↦ i.1) f () = ∫ x, f x ∂dirac false := by
  simp only [stratifiedEstimator_apply, Fintype.sum_sigma, Fintype.sum_bool, integral_dirac]
  simp [measureReal_def]

end TauCeti.Examples
