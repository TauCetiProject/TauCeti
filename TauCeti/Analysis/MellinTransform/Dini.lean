/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robby Sneiderman, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
import TauCeti.Analysis.LaplaceTransform.Dini
import TauCeti.Analysis.MellinTransform.Basic

/-!
# Principal-value Mellin inversion at a Dini point

If `f` is Mellin convergent on the line `Re s = σ` and satisfies Dini's condition at `x₀ > 0`, the
symmetric truncations of its inverse Mellin integral converge to `f(x₀)`. The Mellin transform of
`f` is the two-sided Laplace transform of `u ↦ f(e^{-u})`, and under the substitution `t = x₀e^v`
Dini's condition at `x₀` for `f` gives Dini's condition for `u ↦ f(e^{-u})` at `-log x₀`, so this
is `TauCeti.tendsto_truncated_laplaceInv_of_dini`. Neither continuity at `x₀` nor integrability
of the transform on the line is assumed.

## Main results

* `TauCeti.tendsto_truncated_mellinInv_of_dini`: principal-value Mellin inversion at a Dini
  point.

## References

Adapted from Robby Sneiderman's bilateral Laplace inversion in the Prime Number Theorem and more
project, `PrimeNumberTheoremAnd/LaplaceInversion.lean`
(<https://github.com/AlexKontorovich/PrimeNumberTheoremAnd>, revision `19a7a38`).
-/

public section

open Complex Filter MeasureTheory Real Set
open scoped Topology

namespace TauCeti

/-- Under `t = x₀e^v`, Dini's condition at `x₀ > 0` for `f` gives Dini's condition at `0` for
`v ↦ f(x₀e^v)`. -/
private theorem exists_intervalIntegrable_dini_comp_mul_exp {f : ℝ → ℂ} {x₀ δ : ℝ}
    (hx₀ : 0 < x₀) (hδ : δ ≠ 0)
    (hdini : IntervalIntegrable (fun t : ℝ ↦ (f t - f x₀) / ((t - x₀ : ℝ) : ℂ)) volume
      (x₀ - δ) (x₀ + δ)) :
    ∃ δ' > 0, IntervalIntegrable (fun v : ℝ ↦ (f (x₀ * Real.exp v) - f x₀) / (v : ℂ))
      volume (-δ') δ' := by
  -- `[x₀ - δ, x₀ + δ]` depends only on `|δ|`
  obtain ⟨δ, hδ, hdini⟩ : ∃ ε, 0 < ε ∧ IntervalIntegrable
      (fun t : ℝ ↦ (f t - f x₀) / ((t - x₀ : ℝ) : ℂ)) volume (x₀ - ε) (x₀ + ε) := by
    refine ⟨|δ|, abs_pos.mpr hδ, ?_⟩
    rcases abs_cases δ with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact hdini
    · simpa only [sub_neg_eq_add, ← sub_eq_add_neg] using hdini.symm
  set δ' := Real.log ((x₀ + δ) / x₀)
  have hδ' : 0 < δ' := Real.log_pos (by rw [one_lt_div hx₀]; linarith)
  have hup : x₀ * Real.exp δ' = x₀ + δ := by
    rw [Real.exp_log (by positivity)]
    field_simp
  have hlow : x₀ - δ ≤ x₀ * Real.exp (-δ') := by
    rw [Real.exp_neg, Real.exp_log (by positivity), inv_div, ← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    nlinarith
  refine ⟨δ', hδ', ?_⟩
  have hmaps : (fun v ↦ x₀ * Real.exp v) '' Icc (-δ') δ' ⊆ Icc (x₀ - δ) (x₀ + δ) := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hlow.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.1) hx₀.le),
      hup ▸ mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hv.2) hx₀.le⟩
  -- change of variables `t = x₀e^v`
  have hI := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc
    (fun v _ ↦ ((Real.hasDerivAt_exp v).const_mul x₀).hasDerivWithinAt)
    (fun a _ b _ hab ↦ Real.exp_injective (mul_left_cancel₀ hx₀.ne' hab)) _).mp
    (((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mp hdini).mono_set hmaps)
  -- the Jacobian `x₀e^v` and the factor `(x₀e^v - x₀)/v` combine to `x₀(1 - e^{-v})/v`
  let ψ : ℝ → ℝ := dslope (fun v ↦ -Real.exp (-v)) 0
  have hψ : Continuous ψ := by
    rw [← continuousOn_univ, continuousOn_dslope univ_mem]
    exact ⟨by fun_prop, by fun_prop⟩
  have h := ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hI).continuousOn_smul
    hψ.continuousOn
  refine h.congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with v hv
  have hv' : (v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv
  have hne : ((x₀ * Real.exp v - x₀ : ℝ) : ℂ) ≠ 0 := by
    refine ofReal_ne_zero.mpr (sub_ne_zero.mpr fun h ↦ hv ?_)
    exact Real.exp_eq_one_iff v |>.mp (by simpa [hx₀.ne'] using h)
  simp only [ψ, dslope_of_ne _ hv, slope_def_field, sub_zero, Real.exp_zero,
    Real.exp_neg, abs_of_pos (mul_pos hx₀ (Real.exp_pos v)), Complex.real_smul]
  have hE : (Real.exp v : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.exp_pos v).ne'
  set E := Real.exp v
  push_cast at hne ⊢
  field_simp
  linear_combination (f (x₀ * E) - f x₀) * mul_inv_cancel₀ (a := (E : ℂ) * x₀ - x₀)
    (by rwa [mul_comm])

/-- **Principal-value Mellin inversion at a Dini point.** Let `f : ℝ → ℂ` be Mellin convergent on
the line `Re s = σ`, and let `x₀ > 0` and `δ ≠ 0` with `t ↦ (f(t) - f(x₀))/(t - x₀)` integrable
on `[x₀ - δ, x₀ + δ]`. Then the inverse Mellin integral truncated at height `T` tends to `f(x₀)`.
Neither Dini's condition nor local bounded variation implies the other. -/
theorem tendsto_truncated_mellinInv_of_dini {f : ℝ → ℂ} {σ : ℝ} (hf : MellinConvergent f σ)
    {x₀ δ : ℝ} (hx₀ : 0 < x₀) (hδ : δ ≠ 0)
    (hdini : IntervalIntegrable (fun t : ℝ ↦ (f t - f x₀) / ((t - x₀ : ℝ) : ℂ)) volume
      (x₀ - δ) (x₀ + δ)) :
    Tendsto (fun T : ℝ ↦ (1 / (2 * π) : ℂ) *
        ∫ y in -T..T, (x₀ : ℂ) ^ (-((σ : ℂ) + y * I)) * mellin f ((σ : ℂ) + y * I))
      atTop (𝓝 (f x₀)) := by
  obtain ⟨δ', hδ', hq⟩ := exists_intervalIntegrable_dini_comp_mul_exp hx₀ hδ hdini
  -- the Laplace form for `g(u) = f(e^{-u})` at `u₀ = -log x₀`, with `c = σ`
  have hg : Integrable fun u : ℝ ↦ (Real.exp (-σ * u) : ℂ) * f (Real.exp (-u)) := by
    simpa [ofReal_exp, smul_eq_mul] using (mellinConvergent_iff_integrable_exp_smul f σ).mp hf
  have H := tendsto_truncated_laplaceInv_of_dini hg (u₀ := -Real.log x₀) hδ'.ne' <| hq.congr
    fun v _ ↦ by rw [show -(-Real.log x₀ - v) = Real.log x₀ + v by ring, Real.exp_add, neg_neg,
      Real.exp_log hx₀]
  simp only [neg_neg, Real.exp_log hx₀] at H
  refine H.congr fun T ↦ ?_
  congr 1
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [mellin_eq_integral_exp_smul, mul_comm, cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx₀.ne'),
    ← ofReal_log hx₀.le]
  simp only [smul_eq_mul, neg_mul]
  push_cast
  ring_nf

end TauCeti
