/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Measure.Tilted
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Softmax.Lipschitz

/-!
# Total variation between exponential tilts

If the potentials `f` and `g` of two exponential tilts of a nonzero measure `μ` satisfy
`l ≤ f - g ≤ u` almost everywhere, the two tilts give every event probabilities that differ by at
most `tanh ((u - l) / 4)` (`TauCeti.abs_tilted_real_sub_le_tanh`). Only the oscillation `u - l` of
`f - g` enters, since adding a constant to a potential does not change the tilt.

The masses of an event `A` and of its complement under `μ.tilted f` are proportional to
`∫_A exp f` and `∫_{Aᶜ} exp f`, so they are the Boltzmann weights of two states, with log weights
`log ∫_A exp f` and `log ∫_{Aᶜ} exp f`. Replacing `f` by `g` moves each log weight by an amount in
`[l, u]`. So the bound is that for finitely many states,
`TauCeti.abs_sum_exp_div_sub_sum_exp_div_le_tanh`, applied to two states.

## Main results

* `TauCeti.abs_tilted_real_sub_le_tanh`: `|μ_f(A) - μ_g(A)| ≤ tanh ((u - l) / 4)`.

## References

* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, 2nd ed., de Gruyter (2011), proof of
  Proposition (8.8), pp. 143–144.
-/

public section

open MeasureTheory Set
open Real (exp log tanh)

namespace TauCeti

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α} {f g : α → ℝ} {l u : ℝ}

/-- If `l ≤ f - g ≤ u` almost everywhere, the logarithms of the exponential integrals of `f` and
`g` differ by an amount in `[l, u]`. -/
private theorem log_integral_exp_sub_mem_Icc [NeZero μ] (hf : Integrable (fun x ↦ exp (f x)) μ)
    (hg : Integrable (fun x ↦ exp (g x)) μ) (h : ∀ᵐ x ∂μ, l ≤ f x - g x ∧ f x - g x ≤ u) :
    l ≤ log (∫ x, exp (f x) ∂μ) - log (∫ x, exp (g x) ∂μ) ∧
      log (∫ x, exp (f x) ∂μ) - log (∫ x, exp (g x) ∂μ) ≤ u := by
  have key {f g : α → ℝ} (hf : Integrable (fun x ↦ exp (f x)) μ)
      (hg : Integrable (fun x ↦ exp (g x)) μ) {c : ℝ} (h : ∀ᵐ x ∂μ, f x ≤ c + g x) :
      log (∫ x, exp (f x) ∂μ) ≤ c + log (∫ x, exp (g x) ∂μ) := by
    calc log (∫ x, exp (f x) ∂μ)
        ≤ log (∫ x, exp c * exp (g x) ∂μ) := by
          refine Real.log_le_log (integral_exp_pos hf) (integral_mono_ae hf (hg.const_mul _) ?_)
          filter_upwards [h] with x hx
          rw [← Real.exp_add]
          exact Real.exp_le_exp.2 hx
      _ = c + log (∫ x, exp (g x) ∂μ) := by
          rw [integral_const_mul, Real.log_mul (Real.exp_pos c).ne' (integral_exp_pos hg).ne',
            Real.log_exp]
  have hu := key hf hg (c := u) (h.mono fun x hx ↦ by linarith [hx.2])
  have hl := key hg hf (c := -l) (h.mono fun x hx ↦ by linarith [hx.1])
  constructor <;> linarith

/-- **Total variation between exponential tilts.** If `l ≤ f - g ≤ u` almost everywhere for the
nonzero measure `μ`, the tilts of `μ` by `f` and by `g` give every event probabilities that differ
by at most `tanh ((u - l) / 4)`. The set `A` need not be measurable. -/
theorem abs_tilted_real_sub_le_tanh [NeZero μ] (hf : Integrable (fun x ↦ exp (f x)) μ)
    (hg : Integrable (fun x ↦ exp (g x)) μ) (h : ∀ᵐ x ∂μ, l ≤ f x - g x ∧ f x - g x ≤ u)
    (A : Set α) :
    |(μ.tilted f).real A - (μ.tilted g).real A| ≤ tanh ((u - l) / 4) := by
  have hlu : l ≤ u := by
    obtain ⟨x, hx⟩ := h.exists
    exact hx.1.trans hx.2
  have h₀ : 0 ≤ tanh ((u - l) / 4) := Real.tanh_nonneg_iff.2 (by linarith)
  have _ := isProbabilityMeasure_tilted hf
  have _ := isProbabilityMeasure_tilted hg
  wlog hA : MeasurableSet A generalizing A
  · -- the two tilts have a common measurable hull of `A`
    set B := toMeasurable (μ.tilted f + μ.tilted g) A
    have hf' : (μ.tilted f).real B = (μ.tilted f).real A := by
      simpa [measureReal_def] using congrArg ENNReal.toReal
        (Measure.measure_toMeasurable_add_inter_left (μ := μ.tilted f) (ν := μ.tilted g)
          MeasurableSet.univ (measure_ne_top _ A))
    have hg' : (μ.tilted g).real B = (μ.tilted g).real A := by
      simpa [measureReal_def] using congrArg ENNReal.toReal
        (Measure.measure_toMeasurable_add_inter_right (μ := μ.tilted f) (ν := μ.tilted g)
          MeasurableSet.univ (measure_ne_top _ A))
    rw [← hf', ← hg']
    exact this B (measurableSet_toMeasurable _ _)
  rcases eq_or_ne (μ A) 0 with hA₀ | hA₀
  · -- a null event is null for both tilts
    simpa [measureReal_def, tilted_absolutelyContinuous μ _ hA₀] using h₀
  rcases eq_or_ne (μ Aᶜ) 0 with hA₁ | hA₁
  · have hone (k : α → ℝ) [IsProbabilityMeasure (μ.tilted k)] : (μ.tilted k).real A = 1 := by
      rw [measureReal_def, (prob_compl_eq_zero_iff hA).1 (tilted_absolutelyContinuous μ k hA₁),
        ENNReal.toReal_one]
    simpa [hone] using h₀
  have _ : NeZero (μ.restrict A) := ⟨by simpa using hA₀⟩
  have _ : NeZero (μ.restrict Aᶜ) := ⟨by simpa using hA₁⟩
  -- the mass of `A` is the Boltzmann probability of one of two states
  have hmass {k : α → ℝ} (hk : Integrable (fun x ↦ exp (k x)) μ) :
      (μ.tilted k).real A = (∑ s ∈ {true}, exp (bif s then log (∫ x in A, exp (k x) ∂μ) else
        log (∫ x in Aᶜ, exp (k x) ∂μ))) / ∑ s, exp (bif s then log (∫ x in A, exp (k x) ∂μ) else
          log (∫ x in Aᶜ, exp (k x) ∂μ)) := by
    rw [measureReal_def, tilted_apply_eq_ofReal_integral' _ hA, ENNReal.toReal_ofReal
      (by positivity), integral_div, ← integral_add_compl hA hk, Fintype.sum_bool,
      Finset.sum_singleton, Bool.cond_true, Bool.cond_false,
      Real.exp_log (integral_exp_pos hk.integrableOn),
      Real.exp_log (integral_exp_pos hk.integrableOn)]
  rw [hmass hf, hmass hg]
  refine abs_sum_exp_div_sub_sum_exp_div_le_tanh (fun s ↦ ?_) _
  cases s
  · exact log_integral_exp_sub_mem_Icc hf.integrableOn hg.integrableOn (ae_restrict_of_ae h)
  · exact log_integral_exp_sub_mem_Icc hf.integrableOn hg.integrableOn (ae_restrict_of_ae h)

end TauCeti
