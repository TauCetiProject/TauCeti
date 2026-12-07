/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import TauCeti.Analysis.Sobolev.SmoothCutoff
import TauCeti.Probability.Moments.Variance

/-!
# Compactly supported tests for Poincaré and logarithmic Sobolev inequalities

For a finite measure on a finite-dimensional real normed space, it is enough to check the
smooth-test Poincaré and logarithmic Sobolev inequalities on compactly supported smooth functions.
The existing Sobolev cutoff approximation converges in both variance and derivative energy; for
logarithmic Sobolev, its pointwise convergence and domination give convergence of entropy as well.
The measure may be singular, and both criteria hold for every real constant.

This permits estimates proved for bounded functions with bounded derivatives to apply to the
canonical smooth test classes.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, §2.3.
* The cutoff argument is adapted from the KLS formalization,
  `FunctionalInequalities/Poincare/SmoothTest/WeakLimit.lean`, at
  https://github.com/human-ai-mathematics/kls-lean/tree/65810c73f9dd7945fc646ab484cb19d673f5291d.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open Real
open scoped ContDiff Topology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {C : ℝ}

theorem tendsto_entropy_of_dominated {α ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {F : ι → α → ℝ} {f : α → ℝ} (bound : α → ℝ)
    (hF_meas : ∀ᶠ n in l, AEStronglyMeasurable (F n) μ)
    (hF_nonneg : ∀ᶠ n in l, 0 ≤ᵐ[μ] F n) (hF_le : ∀ᶠ n in l, F n ≤ᵐ[μ] bound)
    (hbound : Integrable bound μ)
    (hbound_log : Integrable (fun x ↦ bound x * log (bound x)) μ)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ F n x) l (𝓝 (f x))) :
    Tendsto (fun n ↦ entropy μ (F n)) l (𝓝 (entropy μ f)) := by
  have hlim_int : Tendsto (fun n ↦ ∫ x, F n x ∂μ) l (𝓝 (∫ x, f x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence bound hF_meas
      ((hF_nonneg.and hF_le).mono fun _ ⟨h0, hle⟩ ↦
        (h0.and hle).mono fun _ ⟨hx0, hxle⟩ ↦ by rwa [Real.norm_of_nonneg hx0])
      hbound hlim
  have hlim_log :
      Tendsto (fun n ↦ ∫ x, F n x * log (F n x) ∂μ) l
        (𝓝 (∫ x, f x * log (f x) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ 1 + ‖bound x * log (bound x)‖)
      (hF_meas.mono fun _ hn ↦ Real.continuous_mul_log.comp_aestronglyMeasurable hn)
      ((hF_nonneg.and hF_le).mono fun _ ⟨h0, hle⟩ ↦
        (h0.and hle).mono fun _ ⟨hx0, hxle⟩ ↦ by
          simpa only [Real.norm_eq_abs] using
            TauCeti.abs_mul_log_le_one_add_abs_mul_log hx0 hxle)
      ((integrable_const 1).add hbound_log.norm)
      (hlim.mono fun _ hx ↦ Real.continuous_mul_log.continuousAt.tendsto.comp hx)
  simp_rw [entropy_def]
  exact hlim_log.sub (Real.continuous_mul_log.continuousAt.tendsto.comp hlim_int)

/-- On a finite measure space, the smooth-test Poincaré inequality can be checked on compactly
supported smooth functions. -/
theorem poincareInequality_iff_forall_hasCompactSupport :
    PoincareInequality μ C ↔
      ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        variance f μ ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  constructor
  · intro h f hf hc
    exact h.apply f hf (hf.continuous.memLp_of_hasCompactSupport hc)
      ((hf.continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport (hc.fderiv ℝ).norm)
  · intro h
    rw [PoincareInequality_def]
    intro f hf hfL hdf
    -- The existing Sobolev approximation controls values and first derivatives in L².
    have hmem : ∀ i ≤ 1, MemLp (iteratedFDeriv ℝ i f) 2 μ := by
      intro i hi
      interval_cases i
      · exact TauCeti.memLp_iteratedFDeriv_zero_iff.2 hfL
      · exact hdf.congr_norm
          (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
          (.of_forall fun x ↦ by simp only [norm_norm, norm_iteratedFDeriv_one])
    obtain ⟨g, hg, -, hgL, hlim, -⟩ :=
      TauCeti.exists_contDiff_hasCompactSupport_approximation_norm_le (μ := μ)
        ENNReal.ofNat_ne_top (m := ⊤) hf 1 le_top hmem
    have hvalue : Tendsto (fun n ↦ eLpNorm (g n - f) 2 μ) atTop (𝓝 0) :=
      (hlim 0 zero_le_one).congr fun n ↦ eLpNorm_congr_norm_ae
        (((hg n).1.continuous_iteratedFDeriv (by simp)).sub
          (hf.continuous_iteratedFDeriv (by simp))).aestronglyMeasurable
        ((hg n).1.continuous.sub hf.continuous).aestronglyMeasurable
        (.of_forall fun x ↦ by
          simp only [iteratedFDeriv_zero_eq_comp, Pi.sub_apply, Function.comp_apply,
            ← map_sub, LinearIsometryEquiv.norm_map])
    have hgL₂ (n : ℕ) : MemLp (g n) 2 μ :=
      TauCeti.memLp_iteratedFDeriv_zero_iff.1 (hgL n 0 zero_le_one)
    -- L² continuity supplies both limits, without a sign restriction on C.
    have hvar := tendsto_variance_of_tendsto_eLpNorm_sub hfL hgL₂ hvalue
    have henergy := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmem 1 le_rfl)
      (fun n ↦ hgL n 1 le_rfl) (hlim 1 le_rfl)
    simp only [norm_iteratedFDeriv_one] at henergy
    exact le_of_tendsto_of_tendsto' hvar (henergy.const_mul C)
      fun n ↦ h (g n) (hg n).1 (hg n).2

/-- On a finite measure space, the smooth-test logarithmic Sobolev inequality can be checked on
compactly supported smooth functions. -/
theorem logSobolevInequality_iff_forall_hasCompactSupport :
    LogSobolevInequality μ C ↔
      ∀ f : E → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        entropy μ (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  refine ⟨fun h f hf hc ↦ ?_, fun h ↦ (LogSobolevInequality_def _ _).2 fun f hf hdf hf2 hf2log ↦ ?_⟩
  · have hc2 : HasCompactSupport (fun x ↦ f x ^ 2) := hc.comp_left (zero_pow two_ne_zero)
    exact h.apply f hf
      ((hf.continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport (hc.fderiv ℝ).norm)
      (memLp_one_iff_integrable.1 <| (hf.continuous.pow 2).memLp_of_hasCompactSupport hc2)
      (memLp_one_iff_integrable.1 <|
        (Real.continuous_mul_log.comp (hf.continuous.pow 2)).memLp_of_hasCompactSupport
          (hc2.comp_left (g := fun t : ℝ ↦ t * log t) (zero_mul _)))
  · have hmem : ∀ i ≤ 1, MemLp (iteratedFDeriv ℝ i f) 2 μ := fun i hi ↦ by
      interval_cases i
      · exact ((memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).2 hf2).congr_norm
          (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
          (.of_forall fun _ ↦ norm_iteratedFDeriv_zero.symm)
      · exact hdf.congr_norm (hf.continuous_iteratedFDeriv (by simp)).aestronglyMeasurable
          (.of_forall fun _ ↦ by simp only [norm_norm, norm_iteratedFDeriv_one])
    obtain ⟨g, hg, hgnorm, hgL, hlim, hgpt⟩ :=
      TauCeti.exists_contDiff_hasCompactSupport_approximation_norm_le
        (μ := μ) ENNReal.ofNat_ne_top (m := ⊤) hf 1 le_top hmem
    have henergy := tendsto_integral_norm_sq_of_tendsto_eLpNorm_sub (hmem 1 le_rfl)
      (fun n ↦ hgL n 1 le_rfl) (hlim 1 le_rfl)
    simp only [norm_iteratedFDeriv_one] at henergy
    have hent : Tendsto (fun n ↦ entropy μ (fun x ↦ g n x ^ 2)) atTop
        (𝓝 (entropy μ (fun x ↦ f x ^ 2))) :=
      tendsto_entropy_of_dominated (fun x ↦ f x ^ 2)
        (.of_forall fun n ↦ ((hg n).1.continuous.pow 2).aestronglyMeasurable)
        (.of_forall fun _ ↦ .of_forall fun _ ↦ sq_nonneg _)
        (.of_forall fun n ↦ .of_forall fun x ↦
          sq_le_sq.2 (by simpa only [Real.norm_eq_abs] using hgnorm n x))
        hf2 hf2log (.of_forall fun x ↦ (hgpt x).pow 2)
    exact le_of_tendsto_of_tendsto' hent (henergy.const_mul (2 * C))
      fun n ↦ h (g n) (hg n).1 (hg n).2

end MeasureTheory.Measure
