/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CondVar
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.Moments.CondVar

/-!
# Conditional variance of a known part plus independent noise

If `X` is the sum of an `m`-measurable part `Y` and a noise independent of `m`, then its conditional
mean given `m` is `Y` plus the mean of the noise, and its conditional variance is the variance of
the noise.

## Main statements

* `ProbabilityTheory.Indep.condExp_condVar_ae_eq_of_sub`: on a finite measure, if `X` is integrable,
  `Y` is known to `m` and `X - Y` is independent of `m`, then `E[X | m] = Y + E(X - Y)` and
  `Var[X | m] = Var(X - Y)` almost everywhere.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {Ω : Type*} {m m₁ m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} {X Y : Ω → ℝ}

/-- **Conditional mean and variance of a known part plus independent noise.** On a finite measure,
let `X` be integrable, let `Y` be `m`-measurable and let the noise `X - Y` be measurable for a
σ-algebra independent of `m`. Then, almost everywhere, the conditional mean of `X` given `m` is `Y`
plus the mean of the noise, and the conditional variance of `X` given `m` is the variance of the
noise. The noise need not be square integrable: otherwise both variances are `0` by convention. -/
theorem Indep.condExp_condVar_ae_eq_of_sub [IsFiniteMeasure μ] (h : Indep m₁ m μ) (hm : m ≤ m₀)
    (hY : AEStronglyMeasurable[m] Y μ) (hXY : AEStronglyMeasurable[m₁] (X - Y) μ)
    (hX : Integrable X μ) :
    μ[X | m] =ᵐ[μ] (fun ω ↦ Y ω + ∫ ω', (X - Y) ω' ∂μ) ∧
      Var[X; μ | m] =ᵐ[μ] fun _ ↦ Var[X - Y; μ] := by
  -- `Y` is integrable, since it is a summand of `X` independent of the other summand.
  have hind : IndepFun Y (X - Y) μ :=
    ((IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right h.symm
      hXY.stronglyMeasurable_mk.measurable.comap_le)
      hY.stronglyMeasurable_mk.measurable.comap_le)).congr hY.ae_eq_mk.symm hXY.ae_eq_mk.symm
  have hYi : Integrable Y μ := by
    refine memLp_one_iff_integrable.1 (hind.memLp_left_of_memLp_add (hY.mono hm)
      (hX.aestronglyMeasurable.sub (hY.mono hm)) ?_)
    rwa [add_sub_cancel, memLp_one_iff_integrable]
  have hmean : μ[X | m] =ᵐ[μ] fun ω ↦ Y ω + ∫ ω', (X - Y) ω' ∂μ := by
    have hadd := condExp_add hYi (hX.sub hYi) m
    rw [add_sub_cancel] at hadd
    filter_upwards [hadd, condExp_of_aestronglyMeasurable' hm hY hYi,
      h.condExp_ae_eq_integral hm hXY] with ω h₁ h₂ h₃
    rw [h₁, Pi.add_apply, h₂, h₃]
  refine ⟨hmean, (condVar_ae_eq_condExp_sub_sq_of_condExp_ae_eq hmean).trans ?_⟩
  have hsub : (X - fun ω ↦ Y ω + ∫ ω', (X - Y) ω' ∂μ) ^ 2 =
      fun ω ↦ ((X - Y) ω - ∫ ω', (X - Y) ω' ∂μ) ^ 2 := by
    ext ω; simp only [Pi.pow_apply, Pi.sub_apply]; ring
  rw [hsub, variance_eq_integral (hX.sub hYi).aemeasurable]
  exact h.condExp_ae_eq_integral hm ((hXY.sub aestronglyMeasurable_const).pow 2)

end ProbabilityTheory
