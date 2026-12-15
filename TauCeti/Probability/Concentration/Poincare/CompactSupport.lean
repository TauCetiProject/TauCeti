/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import TauCeti.Analysis.Calculus.IteratedFDeriv.Lp
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Distribution.TestFunction.Approximation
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

In the other direction, on a finite measure a logarithmic Sobolev inequality required of smooth
test functions extends to continuously differentiable functions with compact support
(`MeasureTheory.Measure.LogSobolevInequality.apply_of_hasCompactSupport`): such a function is
approximated uniformly, together with its derivative, by smooth compactly supported functions, and
every term of the inequality passes to the limit by bounded convergence.

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, §2.3.
* L. Gross, *Logarithmic Sobolev inequalities*, Amer. J. Math. **97** (1975), 1061–1083.
* The cutoff argument is adapted from the KLS formalization,
  `FunctionalInequalities/Poincare/SmoothTest/WeakLimit.lean`, at
  https://github.com/human-ai-mathematics/kls-lean/tree/65810c73f9dd7945fc646ab484cb19d673f5291d.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open Real
open scoped ContDiff Topology

namespace MeasureTheory.Measure

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ] {C : ℝ}

/-- On a finite measure, the smooth-test logarithmic Sobolev inequality applies to every smooth
function with compact support: its derivative norm, square and entropy integrand are continuous
with compact support, hence integrable. -/
private lemma LogSobolevInequality.apply_of_contDiff_hasCompactSupport
    (h : LogSobolevInequality μ C) {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    entropy μ (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  have hc2 : HasCompactSupport (fun x ↦ f x ^ 2) := hc.comp_left (zero_pow two_ne_zero)
  exact h.apply f hf
    ((hf.continuous_fderiv (by simp)).norm.memLp_of_hasCompactSupport (hc.fderiv ℝ).norm)
    (memLp_one_iff_integrable.1 <| (hf.continuous.pow 2).memLp_of_hasCompactSupport hc2)
    (memLp_one_iff_integrable.1 <|
      (Real.continuous_mul_log.comp (hf.continuous.pow 2)).memLp_of_hasCompactSupport
        (hc2.comp_left (g := fun t : ℝ ↦ t * log t) (zero_mul _)))

end Smooth

section FiniteDimensional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {C : ℝ}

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
    have hmem := TauCeti.memLp_iteratedFDeriv_le_one (𝕜 := ℝ) hfL
      ((memLp_norm_iff (hf.continuous_fderiv (by simp)).aestronglyMeasurable).1 hdf)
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
  refine ⟨fun h f hf hc ↦ h.apply_of_contDiff_hasCompactSupport hf hc,
    fun h ↦ (LogSobolevInequality_def _ _).2 fun f hf hdf hf2 hf2log ↦ ?_⟩
  · have hmem := TauCeti.memLp_iteratedFDeriv_le_one (𝕜 := ℝ)
      ((memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).2 hf2)
      ((memLp_norm_iff (hf.continuous_fderiv (by simp)).aestronglyMeasurable).1 hdf)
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

end FiniteDimensional

section C1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E]

/-- **The logarithmic Sobolev inequality for `C¹` functions with compact support.** On a finite
measure, a logarithmic Sobolev inequality required of smooth test functions also holds for every
continuously differentiable function with compact support: such a function is a uniform limit,
together with its derivative, of smooth functions with compact support. -/
theorem LogSobolevInequality.apply_of_hasCompactSupport {μ : Measure E} [IsFiniteMeasure μ]
    {C : ℝ} (h : LogSobolevInequality μ C) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hfc : HasCompactSupport f) :
    entropy μ (fun x ↦ f x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  -- Smooth approximations within `1 / (n + 1)` of `f` and of its derivative.
  choose φ hφ using fun n : ℕ ↦ (hf.exists_testFunction_dist_le_and_dist_fderiv_le (Ω := ⊤)
    hfc.isCompact subset_rfl one_pos (by simp) (Nat.one_div_pos_of_nat (n := n))).imp fun _ h ↦ h.2
  obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨M', hM'⟩ := (hf.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (hfc.fderiv ℝ)
  have hε : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hle (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 :=
    div_le_one_of_le₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
  have hφf (x : E) : Tendsto (fun n ↦ φ n x) atTop (𝓝 (f x)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hφ n x).1) hε)
  have hDφf (x : E) : Tendsto (fun n ↦ ‖fderiv ℝ (φ n) x‖) atTop (𝓝 ‖fderiv ℝ f x‖) :=
    (tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (hφ n x).2) hε)).norm
  -- Bounds on the approximations and on their derivatives, uniform in `n`.
  have hφb (n : ℕ) (x : E) : |φ n x| ≤ M + 1 :=
    (norm_le_norm_add_const_of_dist_le ((hφ n x).1.trans (hle n))).trans
      (by linarith [hM x])
  have hDφb (n : ℕ) (x : E) : ‖fderiv ℝ (φ n) x‖ ≤ M' + 1 :=
    (norm_le_norm_add_const_of_dist_le ((hφ n x).2.trans (hle n))).trans
      (by linarith [hM' x])
  have hDφc (n : ℕ) : Continuous fun x ↦ ‖fderiv ℝ (φ n) x‖ :=
    ((φ n).contDiff.continuous_fderiv (by simp)).norm
  -- The inequality holds for each approximation, and both sides converge by bounded convergence.
  have hLSI (n : ℕ) :
      entropy μ (fun x ↦ φ n x ^ 2) ≤ 2 * C * ∫ x, ‖fderiv ℝ (φ n) x‖ ^ 2 ∂μ :=
    h.apply_of_contDiff_hasCompactSupport (φ n).contDiff (φ n).hasCompactSupport
  have hent := tendsto_entropy_of_dominated (μ := μ) (F := fun n x ↦ φ n x ^ 2)
    (f := fun x ↦ f x ^ 2) (fun _ ↦ (M + 1) ^ 2)
    (.of_forall fun n ↦ ((φ n).continuous.pow 2).aestronglyMeasurable)
    (.of_forall fun _ ↦ .of_forall fun _ ↦ sq_nonneg _)
    (.of_forall fun n ↦ .of_forall fun x ↦ sq_le_sq' (abs_le.1 (hφb n x)).1 (abs_le.1 (hφb n x)).2)
    (integrable_const _) (integrable_const _) (.of_forall fun x ↦ (hφf x).pow 2)
  have henergy := tendsto_integral_filter_of_norm_le_const (μ := μ)
    (F := fun n x ↦ ‖fderiv ℝ (φ n) x‖ ^ 2)
    (.of_forall fun n ↦ ((hDφc n).pow 2).aestronglyMeasurable)
    ⟨(M' + 1) ^ 2, .of_forall fun n ↦ .of_forall fun x ↦ by
      rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hDφb n x) 2⟩
    (.of_forall fun x ↦ (hDφf x).pow 2)
  exact le_of_tendsto_of_tendsto' hent (henergy.const_mul (2 * C)) hLSI

end C1

end MeasureTheory.Measure
