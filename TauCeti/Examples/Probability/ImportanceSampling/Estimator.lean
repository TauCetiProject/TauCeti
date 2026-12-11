/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.Estimator
import Mathlib.Tactic.NormNum

/-!
# Importance sampling with a singular proposal

A point-mass proposal cannot sample the other atom of a uniform target. The estimate for the
constant one misses half of its target integral, whereas the same sample is exact for the
indicator of the observed atom. For a pair of atom indicators the estimate is the vector (1/2, 0).
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti
open scoped ENNReal Function

namespace TauCeti.Examples

private noncomputable def target : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (dirac false + dirac true)

private theorem weight_false : (target.rnDeriv (dirac false) false).toReal = 1 / 2 := by
  have hs : dirac true ⟂ₘ dirac false :=
    ⟨{false}, MeasurableSet.singleton _, by simp, by simp⟩
  have hadd := rnDeriv_add_of_mutuallySingular (dirac false) (dirac true) (dirac false) hs
  have hscale := rnDeriv_smul_left_of_ne_top (dirac false + dirac true) (dirac false)
    (r := (2 : ℝ≥0∞)⁻¹) (by norm_num)
  have he := hadd.trans (rnDeriv_self (dirac false))
  simp only [ae_dirac_eq, Filter.EventuallyEq, Filter.eventually_pure] at he hscale
  rw [target, hscale]
  simp only [Pi.smul_apply, smul_eq_mul]
  norm_num [he]

/-- Every sample is `false`. For both observables the estimate is one half at every positive
sample size, but their target integrals are one and one half respectively. -/
theorem isEstimator_two_atom_singular (n : ℕ) (hn : n ≠ 0) :
    let p : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (dirac false + dirac true)
    let X := fun (_ : ℕ) (_ : Unit) ↦ false
    let f := fun b : Bool ↦ if b then (0 : ℝ) else 1
    isEstimator p (dirac false) (fun _ ↦ (1 : ℝ)) X n () = 1 / 2 ∧
      (∫ _, (1 : ℝ) ∂p) = 1 ∧ isEstimator p (dirac false) f X n () = 1 / 2 ∧
      (∫ b, f b ∂p) = 1 / 2 := by
  intro p X f
  have h (g : Bool → ℝ) (hg : g false = 1) : isEstimator p (dirac false) g X n () = 1 / 2 := by
    rw [isEstimator_def]
    have hw : isWeight p (dirac false) false = 1 / 2 := by
      simpa only [isWeight_def, p, target] using weight_false
    simp only [X, hw, hg, one_mul]
    simp [hn, field]
  refine ⟨h _ rfl, ?_, h f rfl, ?_⟩
  · rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp))]
    norm_num
  · rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp))]
    norm_num [f]

/-- The two coordinates of the observation are unit indicators of the two atoms. The proposal
sees only the first coordinate, so averaging any positive number of draws gives (1/2, 0). -/
theorem vectorIsEstimator_two_atom_singular (n : ℕ) (hn : n ≠ 0) :
    let p : Measure Bool := (2 : ℝ≥0∞)⁻¹ • (dirac false + dirac true)
    let f := fun b : Bool ↦ if b then ((0, 1) : ℝ × ℝ) else (1, 0)
    vectorIsEstimator p (dirac false) f (fun _ (_ : Unit) ↦ false) n () = (1 / 2, 0) := by
  intro p f
  change vectorIsEstimator target (dirac false) f _ n () = _
  simp [vectorIsEstimator_def, f, isWeight_def, weight_false, hn, ← Nat.cast_smul_eq_nsmul ℝ,
    Prod.smul_mk, smul_eq_mul, field]

end TauCeti.Examples
