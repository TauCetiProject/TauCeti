/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Concentration.Poincare.LogSobolev
import TauCeti.Analysis.Calculus.BumpFunction.TruncatedIdentity
import TauCeti.Probability.Moments.Variance
import TauCeti.Probability.Moments.Variance.LowerSemicontinuity

/-!
# Bounded tests for the Poincaré inequality

On a real normed space of any dimension, a Poincaré inequality for bounded functions extends to all
functions with a square-integrable gradient. The values of the function are truncated by smooth maps
of the real line, so no cutoff in the space is needed. Open sets are assumed to be measurable.

## Main results

* `MeasureTheory.Measure.memLp_two_and_variance_le_of_forall_bounded`: for a finite measure, if
  the inequality holds for the bounded `Cⁿ` functions, `1 ≤ n ≤ ∞`, with a square-integrable
  gradient, then every `Cⁿ` function with a square-integrable gradient is square-integrable and
  satisfies it.
* `MeasureTheory.Measure.PoincareInequality.memLp_two`: for a finite measure that satisfies a
  Poincaré inequality, a smooth function with a square-integrable gradient is square-integrable.

## References

* Adapted from LML (https://github.com/anhhuyalex/LML at commit
  e3dc6da1d27aaa847ce32d7de27ab49ae4cc9dd9, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Probability/LogSobolevMoments.lean`.
-/

public section

open Filter MeasureTheory ProbabilityTheory
open scoped ContDiff Topology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [OpensMeasurableSpace E] {μ : Measure E} {C : ℝ} {f : E → ℝ}

/-- **Bounded tests suffice for the Poincaré inequality.** Let `1 ≤ n ≤ ∞`, and let `μ` be a
finite measure such that `Var_μ(g) ≤ C ∫ ‖Dg‖² dμ` for every bounded `Cⁿ` function `g` for
which `‖Dg‖` is square-integrable. Then every `Cⁿ` function `f` for which `‖Df‖` is
square-integrable is itself square-integrable, and satisfies the same inequality. -/
theorem memLp_two_and_variance_le_of_forall_bounded [IsFiniteMeasure μ] {n : ℕ∞} (hn : n ≠ 0)
    (h : ∀ g : E → ℝ, ContDiff ℝ n g → (∃ M, ∀ x, ‖g x‖ ≤ M) →
      MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ → variance g μ ≤ C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)
    (hf : ContDiff ℝ n f) (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) :
    MemLp f 2 μ ∧ variance f μ ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  -- The test function `1` shows that the total mass is `0` or `1`.
  have hvar := h (fun _ ↦ 1) contDiff_const ⟨1, fun _ ↦ by simp⟩ (by simp)
  rcases eq_zero_or_neZero μ with rfl | _
  · simp
  have hmass : μ.real Set.univ = 1 := by
    have hle : μ.real Set.univ * (1 - μ.real Set.univ) ^ 2 ≤ 0 := by
      simpa [Measure.variance_const] using hvar
    have hsq := nonpos_of_mul_nonpos_right hle measureReal_univ_pos
    exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (hsq.antisymm (sq_nonneg _)))).symm
  have : IsProbabilityMeasure μ := isProbabilityMeasure_iff_real.2 hmass
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := mod_cast hn
  obtain ⟨Φ, K, hΦ, hΦc, -, hΦK, hΦid⟩ :=
    TauCeti.exists_seq_contDiff_hasCompactSupport_eventuallyEq_id ℝ
  have hg (k : ℕ) : ContDiff ℝ n fun x ↦ Φ k (f x) := ((hΦ k).of_le (mod_cast le_top)).comp hf
  have hDg (k : ℕ) : Continuous fun x ↦ ‖fderiv ℝ (fun x ↦ Φ k (f x)) x‖ :=
    ((hg k).continuous_fderiv hn0).norm
  have hle (k : ℕ) (x : E) : ‖fderiv ℝ (fun x ↦ Φ k (f x)) x‖ ≤ K * ‖fderiv ℝ f x‖ := by
    rw [fderiv_fun_comp x ((hΦ k).differentiable (by simp) _) (hf.differentiable hn0 x)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr; exact hΦK k _)
  have hD (k : ℕ) : MemLp (fun x ↦ ‖fderiv ℝ (fun x ↦ Φ k (f x)) x‖) 2 μ :=
    (hdf.const_mul K).mono' (hDg k).aestronglyMeasurable
      (.of_forall fun x ↦ by simpa only [norm_norm] using hle k x)
  have hlim : Tendsto (fun k ↦ ∫ x, ‖fderiv ℝ (fun x ↦ Φ k (f x)) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (K * ‖fderiv ℝ f x‖) ^ 2)
      (fun k ↦ ((hDg k).pow 2).aestronglyMeasurable) (hdf.const_mul K).integrable_sq
      (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
    · rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hle k x) 2
    · filter_upwards [hΦid (f x)] with k hk
      have hfk : (fun x ↦ Φ k (f x)) =ᶠ[𝓝 x] f := hk.comp_tendsto hf.continuous.continuousAt
      rw [hfk.fderiv_eq]
  refine memLp_two_and_variance_le_of_ae_tendsto (l := atTop) (X := fun k x ↦ Φ k (f x))
    (.of_forall fun k ↦ ?_) (hlim.const_mul C) (.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
  · obtain ⟨M, hM⟩ := (hΦ k).continuous.bounded_above_of_compact_support (hΦc k)
    exact ⟨.of_bound (hg k).continuous.aestronglyMeasurable M (.of_forall fun x ↦ hM _),
      h _ (hg k) ⟨M, fun x ↦ hM _⟩ (hD k)⟩
  · filter_upwards [hΦid (f x)] with k hk
    exact hk.eq_of_nhds.symm

/-- **A smooth function with a square-integrable gradient is square-integrable**, for a finite
measure that satisfies a Poincaré inequality. In the definition of the Poincaré inequality the
square integrability of the function is a hypothesis. -/
theorem PoincareInequality.memLp_two [IsFiniteMeasure μ] (h : PoincareInequality μ C)
    (hf : ContDiff ℝ ∞ f) (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) : MemLp f 2 μ :=
  (memLp_two_and_variance_le_of_forall_bounded (n := ⊤) (by simp) (fun g hg ⟨M, hM⟩ ↦
    h.apply g hg (.of_bound hg.continuous.aestronglyMeasurable M (.of_forall hM))) hf hdf).1

end MeasureTheory.Measure
