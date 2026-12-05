/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# The optimal importance sampling proposal

The proposal proportional to the norm of the observable times the target attains the smallest
weighted second moment. Only the norm-weighted part of the target needs to be absolutely
continuous with respect to a competing proposal. In particular, the optimum may assign zero
mass to part of the target.

The scalar result is due to H. Kahn and A. W. Marshall (1953), as described by Art B. Owen,
*Monte Carlo theory, methods and examples*, Chapter 9, §9.1.
-/

public section

open MeasureTheory Measure
open scoped ENNReal

namespace ProbabilityTheory

variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]

/-- The probability proposal proportional to the norm of the observable under the target.
When the normalizing mass is zero or infinite this expression is the zero measure. -/
noncomputable def optimalProposal (p : Measure α) (f : α → E) : Measure α :=
  (∫⁻ x, ‖f x‖ₑ ∂p)⁻¹ • p.withDensity (fun x ↦ ‖f x‖ₑ)

/-- The defining normalization of the optimal proposal. -/
theorem optimalProposal_def (p : Measure α) (f : α → E) :
    optimalProposal p f = (∫⁻ x, ‖f x‖ₑ ∂p)⁻¹ • p.withDensity (fun x ↦ ‖f x‖ₑ) := by
  rw [optimalProposal]

/-- Finite positive observable mass makes the optimal proposal a probability measure. -/
theorem isProbabilityMeasure_optimalProposal {p : Measure α} {f : α → E}
    (h₀ : (∫⁻ x, ‖f x‖ₑ ∂p) ≠ 0) (htop : (∫⁻ x, ‖f x‖ₑ ∂p) ≠ ∞) :
    IsProbabilityMeasure (optimalProposal p f) := by
  constructor
  simp [optimalProposal_def, smul_apply, withDensity_apply, ENNReal.inv_mul_cancel h₀ htop]

private theorem weighted_rnDeriv {p q : Measure α} [SigmaFinite p] [SigmaFinite q]
    {f : α → E} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) q) :
    (p.withDensity (fun x ↦ ‖f x‖ₑ)).rnDeriv q =ᵐ[q] fun x ↦ ‖f x‖ₑ * p.rnDeriv q x :=
  rnDeriv_withDensity_left hf (.of_forall fun _ ↦ eNorm_ne_top)

private theorem sq_lintegral_le_lintegral_sq {q : Measure α} [IsProbabilityMeasure q]
    {g : α → ℝ≥0∞} (hg : AEMeasurable g q) :
    (∫⁻ x, g x ∂q) ^ 2 ≤ ∫⁻ x, g x ^ 2 ∂q := by
  have hh : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq q hh hg (g := fun _ ↦ 1) aemeasurable_const
  have h' : (∫⁻ x, g x ∂q) ≤ (∫⁻ x, g x ^ 2 ∂q) ^ (1 / 2 : ℝ) := by
    simpa [Pi.mul_apply, ENNReal.rpow_two] using h
  have hs := pow_le_pow_left' h' 2
  rw [← ENNReal.rpow_two ((∫⁻ x, g x ^ 2 ∂q) ^ (1 / 2 : ℝ)), ← ENNReal.rpow_mul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hs
  exact hs

/-- Kahn–Marshall lower bound for any proposal dominating the norm-weighted target. -/
theorem sq_lintegral_le_lintegral_importanceWeight_sq {p q : Measure α}
    [SigmaFinite p] [IsProbabilityMeasure q] {f : α → E}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) q)
    (hs : p.withDensity (fun x ↦ ‖f x‖ₑ) ≪ q) :
    (∫⁻ x, ‖f x‖ₑ ∂p) ^ 2 ≤ ∫⁻ x, (‖f x‖ₑ * p.rnDeriv q x) ^ 2 ∂q := by
  let m := p.withDensity (fun x ↦ ‖f x‖ₑ)
  have : SigmaFinite m := SigmaFinite.withDensity_of_ne_top (.of_forall fun _ ↦ eNorm_ne_top)
  have he : (∫⁻ x, ‖f x‖ₑ ∂p) = ∫⁻ x, ‖f x‖ₑ * p.rnDeriv q x ∂q := by
    calc
      _ = m Set.univ := by simp [m, withDensity_apply]
      _ = ∫⁻ x, m.rnDeriv q x ∂q := (lintegral_rnDeriv hs).symm
      _ = _ := lintegral_congr_ae (weighted_rnDeriv hf)
  rw [he]
  exact sq_lintegral_le_lintegral_sq (hf.mul (measurable_rnDeriv p q).aemeasurable)

/-- The optimal proposal vanishes precisely for a zero or infinite normalizing mass. -/
theorem optimalProposal_eq_zero_iff {p : Measure α} {f : α → E} :
    optimalProposal p f = 0 ↔ (∫⁻ x, ‖f x‖ₑ ∂p) = 0 ∨ (∫⁻ x, ‖f x‖ₑ ∂p) = ∞ := by
  constructor
  · intro h
    by_contra! hmass
    have := isProbabilityMeasure_optimalProposal hmass.1 hmass.2
    exact IsProbabilityMeasure.ne_zero _ h
  · rintro (hz | ht)
    · have h : p.withDensity (fun x ↦ ‖f x‖ₑ) = 0 := by
        apply measure_univ_eq_zero.mp
        simpa [withDensity_apply] using hz
      simp [optimalProposal_def, h]
    · simp [optimalProposal_def, ht]

/-- At the optimal proposal, the norm times the importance weight is almost surely constant. -/
theorem eNorm_mul_rnDeriv_optimalProposal {p : Measure α} [SigmaFinite p] {f : α → E}
    (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) p) (htop : (∫⁻ x, ‖f x‖ₑ ∂p) ≠ ∞) :
    ∀ᵐ x ∂optimalProposal p f, ‖f x‖ₑ * p.rnDeriv (optimalProposal p f) x = ∫⁻ y, ‖f y‖ₑ ∂p := by
  let c := ∫⁻ x, ‖f x‖ₑ ∂p
  let m := p.withDensity (fun x ↦ ‖f x‖ₑ)
  let q := optimalProposal p f
  by_cases h₀ : c = 0
  · simp [optimalProposal_eq_zero_iff.mpr (Or.inl h₀)]
  have : IsProbabilityMeasure q := isProbabilityMeasure_optimalProposal h₀ htop
  have hmq : c • q = m := by
    change c • c⁻¹ • m = m
    rw [smul_smul, ENNReal.mul_inv_cancel h₀ htop, one_smul]
  have hqp : q ≪ p :=
    (smul_absolutelyContinuous (μ := m) (c := c⁻¹)).trans (withDensity_absolutelyContinuous _ _)
  have hweight := weighted_rnDeriv (p := p) (q := q) (hf.mono_ac hqp)
  have hscale := rnDeriv_smul_left_of_ne_top' q q htop
  filter_upwards [hweight, hscale, rnDeriv_self q] with x hx hx' hx''
  rw [← hx]
  change m.rnDeriv q x = c
  rw [← hmq, hx']
  simp [hx'', c]

/-- The proposal proportional to the observable norm attains the Kahn–Marshall bound. -/
theorem lintegral_importanceWeight_optimalProposal_sq {p : Measure α} [SigmaFinite p]
    {f : α → E} (hf : AEMeasurable (fun x ↦ ‖f x‖ₑ) p) (htop : (∫⁻ x, ‖f x‖ₑ ∂p) ≠ ∞) :
    (∫⁻ x, (‖f x‖ₑ * p.rnDeriv (optimalProposal p f) x) ^ 2 ∂optimalProposal p f) =
      (∫⁻ x, ‖f x‖ₑ ∂p) ^ 2 := by
  let c := ∫⁻ x, ‖f x‖ₑ ∂p
  by_cases h₀ : c = 0
  · rw [optimalProposal_eq_zero_iff.mpr (Or.inl h₀)]
    simp [show (∫⁻ x, ‖f x‖ₑ ∂p) = 0 from h₀]
  have := isProbabilityMeasure_optimalProposal h₀ htop
  calc
    _ = ∫⁻ _, c ^ 2 ∂optimalProposal p f :=
      lintegral_congr_ae ((eNorm_mul_rnDeriv_optimalProposal hf htop).mono fun _ h ↦
        congrArg (· ^ 2) h)
    _ = _ := by simp [c]

end ProbabilityTheory
