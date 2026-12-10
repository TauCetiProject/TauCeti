/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.ImportanceSampling.Estimator
import Mathlib.Tactic.NormNum

/-!
# Importance sampling with singular and identical proposals

A point-mass proposal cannot sample the other atom of a uniform target. The estimate for the
constant one misses half of its target integral, whereas the same sample is exact for the
indicator of the observed atom. Taking the target itself as proposal gives the ordinary Monte
Carlo variance `variance f q / n`.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability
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
    simp only [X, smul_eq_mul, hw, hg]
    simp [hn, field]
  refine ⟨h _ rfl, ?_, h f rfl, ?_⟩
  · rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp))]
    norm_num
  · rw [integral_smul_measure, integral_add_measure (integrable_dirac (by simp))
      (integrable_dirac (by simp))]
    norm_num [f]

-- Using the target itself as proposal recovers the usual variance of a sample mean at every size.
example {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω] {q : Measure α}
    [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → α}
    (hX : ∀ i, HasLaw (X i) q P) (hind : Pairwise ((· ⟂ᵢ[P] ·) on X))
    {f : α → ℝ} (hf : MemLp f 2 q) (n : ℕ) :
    variance (isEstimator q q f X n) P = variance f q / n := by
  have he (g : α → ℝ) : (fun x ↦ g x * isWeight q q x) =ᵐ[q] g := by
    filter_upwards [rnDeriv_self q] with x hx
    simp [isWeight_def, show q.rnDeriv q x = 1 from hx]
  rw [variance_isEstimator n (fun i _ ↦ hX i) (fun _ _ _ _ hij ↦ hind hij)
    hf.aestronglyMeasurable (withDensity_absolutelyContinuous _ _)
    ((memLp_congr_ae (he f)).2 hf), variance_eq_sub hf]
  rw [integral_congr_ae (he (fun x ↦ f x ^ 2))]
  simp only [Pi.pow_apply]

end TauCeti.Examples
