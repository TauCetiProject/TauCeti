/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Changing the reference measure of a relative entropy

For measures `γ ≪ π ≪ R`, the Radon–Nikodym chain rule `dγ/dR = dγ/dπ · dπ/dR` turns into an
additive rule for log-likelihood ratios, `llr γ R = llr γ π + llr π R` almost everywhere with
respect to `γ`. Integrating it against `γ` relates the relative entropies of `γ` against the two
references `R` and `π`, up to the term `∫ llr π R dγ`. When this term equals its value
`∫ llr π R dπ` at `γ = π`, the relation is **Csiszár's Pythagorean identity**
`klDiv γ R = klDiv γ π + klDiv π R`.

The typical use is to identify an I-projection: if `π` belongs to a family of measures and
`log (dπ/dR)` integrates to the same value against every member `γ ≪ π` of the family, then the
identity shows at once that `π` minimises `klDiv · R` over the family. In entropic optimal
transport the family is the set of couplings of two fixed marginals and `log (dπ/dR)` is a sum
`φ(x) + ψ(y)` of two potentials, whose integral depends on a coupling only through its
marginals.

## Main statements

* `TauCeti.llr_withDensity_exp`: the log-likelihood ratio of `R.withDensity (exp ∘ f)` against
  `R` is `f`.
* `TauCeti.llr_add_llr`: the chain rule `llr γ π + llr π R = llr γ R`, `γ`-almost everywhere,
  for `γ` absolutely continuous with respect to both `π` and `R`.
* `TauCeti.llr_ae_eq_llr_sub_llr`: the same rule for the reversed ratio,
  `llr π γ = llr π R - llr γ R`, `γ`-almost everywhere.
* `TauCeti.integrable_llr_iff_of_klDiv_ne_top`: if `γ ≪ π` and `klDiv γ R` is finite, then
  `llr π γ` is `γ`-integrable exactly when `llr π R` is.
* `TauCeti.integrable_llr_of_le_smul_of_integrable_llr`: if `γ ≪ π`, `γ ≤ c • R` for a finite
  measure `R`, and `llr π R` is `R`-integrable, then `llr π γ` is `γ`-integrable.
* `TauCeti.integrable_mul_llr_add_mul_llr_iff`: for finite measures `γ`, `π` and `R` with `γ ≪ π`
  and `γ ≪ R`, a combination of `llr γ π` and `llr γ R` with positive coefficients is `γ`-integrable
  exactly when both are.
* `TauCeti.klDiv_eq_klDiv_add_klDiv`: the Pythagorean identity.

## References

* I. Csiszár, *I-divergence geometry of probability distributions and minimization problems*,
  Ann. Probab. 3 (1975), 146–158.
-/

public section

open MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {α : Type*} [MeasurableSpace α] {γ π R : Measure α}

/-- The log-likelihood ratio of the measure with density `exp ∘ f` with respect to `R` is `f`,
almost everywhere. -/
theorem llr_withDensity_exp [SigmaFinite R] {f : α → ℝ} (hf : AEMeasurable f R) :
    llr (R.withDensity fun x ↦ ENNReal.ofReal (Real.exp (f x))) R =ᵐ[R] f := by
  filter_upwards [Measure.rnDeriv_withDensity₀ R (f := fun x ↦ ENNReal.ofReal (Real.exp (f x)))
    (by fun_prop)] with x hx
  simp [llr_def, hx, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- **Chain rule for log-likelihood ratios.** If `γ ≪ π` and `γ ≪ R`, then
`llr γ π + llr π R = llr γ R`, `γ`-almost everywhere. No relation between `π` and `R` is
needed. -/
theorem llr_add_llr [SigmaFinite γ] [SigmaFinite π] [SigmaFinite R] (hγπ : γ ≪ π)
    (hγR : γ ≪ R) : llr γ π + llr π R =ᵐ[γ] llr γ R := by
  filter_upwards [hγR.ae_le (Measure.rnDeriv_mul_rnDeriv hγπ), Measure.rnDeriv_pos hγR,
    hγR.ae_le (Measure.rnDeriv_lt_top γ R)] with x hx h₀ h₁
  have h := (ENNReal.toReal_pos h₀.ne' h₁.ne).ne'
  rw [← hx, Pi.mul_apply, ENNReal.toReal_mul] at h
  obtain ⟨h₂, h₃⟩ := mul_ne_zero_iff.1 h
  simp [llr_def, ← hx, Real.log_mul h₂ h₃]

/-- **Changing the reference of a reversed log-likelihood ratio.** If `γ ≪ π` and `γ ≪ R`, then
`llr π γ = llr π R - llr γ R`, `γ`-almost everywhere. No relation between `π` and `R` is
needed. -/
theorem llr_ae_eq_llr_sub_llr [SigmaFinite γ] [SigmaFinite π] [SigmaFinite R] (hγπ : γ ≪ π)
    (hγR : γ ≪ R) : llr π γ =ᵐ[γ] llr π R - llr γ R := by
  filter_upwards [llr_add_llr hγπ hγR, neg_llr hγπ] with x hx hneg
  rw [← hneg, Pi.sub_apply, ← hx, Pi.add_apply, Pi.neg_apply]
  ring

/-- Let `γ ≪ π` have finite relative entropy from `R`. Then the reversed log-likelihood ratio
`llr π γ` is `γ`-integrable exactly when `llr π R` is. No relation between `π` and `R` is
needed. -/
theorem integrable_llr_iff_of_klDiv_ne_top [SigmaFinite γ] [SigmaFinite π] [SigmaFinite R]
    (hγπ : γ ≪ π) (hkl : klDiv γ R ≠ ∞) :
    Integrable (llr π γ) γ ↔ Integrable (llr π R) γ := by
  obtain ⟨hγR, hint⟩ := klDiv_ne_top_iff.1 hkl
  rw [integrable_congr (llr_ae_eq_llr_sub_llr hγπ hγR)]
  exact ⟨fun h ↦ by simpa using h.add hint, fun h ↦ h.sub hint⟩

/-- **Integrability of a reversed log-likelihood ratio under domination.** Let `R` be a finite
measure with `llr π R` integrable under `R`, and let `γ ≪ π` with `γ ≤ c • R`. Then `llr π γ` is
integrable under `γ`. -/
theorem integrable_llr_of_le_smul_of_integrable_llr [SigmaFinite π] [IsFiniteMeasure R] {c : ℝ≥0}
    (hγπ : γ ≪ π) (hγR : γ ≤ c • R) (hint : Integrable (llr π R) R) :
    Integrable (llr π γ) γ :=
  have : IsFiniteMeasure γ := isFiniteMeasure_of_le (c • R) hγR
  (integrable_llr_iff_of_klDiv_ne_top hγπ (klDiv_ne_top_of_le_smul hγR)).2
    (hint.smul_measure_nnreal.mono_measure hγR)

/-- **Integrability of a positive combination of log-likelihood ratios.** Let `γ`, `π` and `R` be
finite measures with `γ ≪ π` and `γ ≪ R`, and let `a, b > 0`. Then `a llr γ π + b llr γ R` is
`γ`-integrable exactly when both `llr γ π` and `llr γ R` are: their negative parts are always
integrable, so they cannot cancel. -/
theorem integrable_mul_llr_add_mul_llr_iff [IsFiniteMeasure γ] [IsFiniteMeasure π]
    [IsFiniteMeasure R] {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hγπ : γ ≪ π) (hγR : γ ≪ R) :
    Integrable (fun x ↦ a * llr γ π x + b * llr γ R x) γ ↔
      Integrable (llr γ π) γ ∧ Integrable (llr γ R) γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ (h.1.const_mul a).add (h.2.const_mul b)⟩
  have hπ : Integrable (llr γ π) γ := by
    -- Since `-llr γ R = llr R γ ≤ dR/dγ`, the combination bounds `llr γ π` from above.
    refine integrable_llr_of_ae_le hγπ ((h.add
      ((Measure.integrable_toReal_rnDeriv (μ := R) (ν := γ)).const_mul b)).const_mul a⁻¹) ?_
    filter_upwards [neg_llr hγR] with x hx
    have hle : -llr γ R x ≤ (R.rnDeriv γ x).toReal := by
      rw [← Pi.neg_apply, hx, llr_def]
      exact Real.log_le_self ENNReal.toReal_nonneg
    rw [Pi.add_apply, le_inv_mul_iff₀ ha]
    linarith [mul_le_mul_of_nonneg_left hle hb.le]
  exact ⟨hπ, (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hb.ne') _).mp
    ((integrable_add_iff_integrable_right' (hπ.const_mul a)).mp h)⟩

/-- **Csiszár's Pythagorean identity.** Let `γ ≪ π ≪ R` be finite measures such that `llr π R` is
integrable against both `γ` and `π`, with the same integral. Then
`klDiv γ R = klDiv γ π + klDiv π R`. -/
theorem klDiv_eq_klDiv_add_klDiv [IsFiniteMeasure γ] [IsFiniteMeasure π] [IsFiniteMeasure R]
    (hγπ : γ ≪ π) (hπR : π ≪ R) (hγ : Integrable (llr π R) γ) (hπ : Integrable (llr π R) π)
    (h : ∫ x, llr π R x ∂γ = ∫ x, llr π R x ∂π) :
    klDiv γ R = klDiv γ π + klDiv π R := by
  have hγR := hγπ.trans hπR
  have hchain := llr_add_llr hγπ hγR
  by_cases hint : Integrable (llr γ π) γ
  swap
  · have hint' : ¬ Integrable (llr γ R) γ := fun h' ↦
      hint <| (integrable_add_iff_integrable_left' hγ).1 <| (integrable_congr hchain).2 h'
    simp [klDiv_of_not_integrable hint, klDiv_of_not_integrable hint']
  have hint' : Integrable (llr γ R) γ := (integrable_congr hchain).1 (hint.add hγ)
  rw [klDiv_of_ac_of_integrable hγR hint', klDiv_of_ac_of_integrable hγπ hint,
    klDiv_of_ac_of_integrable hπR hπ, ← ENNReal.ofReal_add
      (integral_llr_add_sub_measure_univ_nonneg hγπ hint)
      (integral_llr_add_sub_measure_univ_nonneg hπR hπ),
    ← integral_congr_ae hchain, Pi.add_def, integral_add hint hγ, h]
  congr 1
  ring

end TauCeti
