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

Let `μ` be a finite measure on a real normed space of any dimension, and let `1 ≤ n ≤ ∞`. A Poincaré
inequality for the bounded `Cⁿ` functions with a square-integrable gradient extends to all `Cⁿ`
functions with a square-integrable gradient. The values of the function are truncated by smooth maps
of the real line, so no cutoff in the space is needed. Open sets need not be measurable, so all
functions are assumed to be almost everywhere measurable; when open sets are measurable, this
follows from continuity.

## Main results

* `MeasureTheory.Measure.memLp_two_and_variance_le_of_forall_bounded`: for a finite measure, if
  the inequality holds for the bounded measurable `Cⁿ` functions, `1 ≤ n ≤ ∞`, with a
  square-integrable gradient, then every measurable `Cⁿ` function with a square-integrable
  gradient is square-integrable and satisfies it.
* `MeasureTheory.Measure.PoincareInequality.memLp_two`: for a finite measure that satisfies a
  Poincaré inequality, a measurable smooth function with a square-integrable gradient is
  square-integrable.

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
  {μ : Measure E} {C : ℝ} {f : E → ℝ}

/-- **Bounded tests suffice for the Poincaré inequality.** Let `1 ≤ n ≤ ∞`, and let `μ` be a
finite measure such that `Var_μ(g) ≤ C ∫ ‖Dg‖² dμ` for every bounded and almost everywhere
measurable `Cⁿ` function `g` for which `‖Dg‖` is square-integrable. Then every almost everywhere
measurable `Cⁿ` function `f` for which `‖Df‖` is square-integrable is itself square-integrable, and
satisfies the same inequality. If open sets are measurable, then `hf.continuous.aemeasurable` proves
the measurability of `f`. -/
theorem memLp_two_and_variance_le_of_forall_bounded [IsFiniteMeasure μ] {n : ℕ∞} (hn : n ≠ 0)
    (h : ∀ g : E → ℝ, ContDiff ℝ n g → AEMeasurable g μ → (∃ M, ∀ x, ‖g x‖ ≤ M) →
      MemLp (fun x ↦ ‖fderiv ℝ g x‖) 2 μ → variance g μ ≤ C * ∫ x, ‖fderiv ℝ g x‖ ^ 2 ∂μ)
    (hf : ContDiff ℝ n f) (hfm : AEMeasurable f μ)
    (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) :
    MemLp f 2 μ ∧ variance f μ ≤ C * ∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ := by
  -- The test function `1` shows that the total mass is `0` or `1`.
  have hvar := h (fun _ ↦ 1) contDiff_const aemeasurable_const ⟨1, fun _ ↦ by simp⟩ (by simp)
  rcases (variance_const_eq_zero_iff one_ne_zero).1
    (le_antisymm (by simpa using hvar) (variance_nonneg _ _)) with rfl | hmass
  · simp
  have : IsProbabilityMeasure μ := ⟨hmass⟩
  have hn0 : (n : WithTop ℕ∞) ≠ 0 := mod_cast hn
  obtain ⟨Φ, K, hΦ, hΦc, -, hΦK, hΦid⟩ :=
    TauCeti.exists_seq_contDiff_hasCompactSupport_eventuallyEq_id ℝ
  have hg (k : ℕ) : ContDiff ℝ n fun x ↦ Φ k (f x) := ((hΦ k).of_le (mod_cast le_top)).comp hf
  have hgm (k : ℕ) : AEMeasurable (fun x ↦ Φ k (f x)) μ :=
    (hΦ k).continuous.measurable.comp_aemeasurable hfm
  have hDg (k : ℕ) (x : E) :
      ‖fderiv ℝ (fun x ↦ Φ k (f x)) x‖ = ‖deriv (Φ k) (f x)‖ * ‖fderiv ℝ f x‖ := by
    rw [← norm_smul]
    exact congrArg _ (((hΦ k).differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt x
      (hf.differentiable hn0 x).hasFDerivAt).fderiv
  have hDgm (k : ℕ) : AEStronglyMeasurable (fun x ↦ ‖fderiv ℝ (fun x ↦ Φ k (f x)) x‖) μ := by
    simp only [hDg]
    exact (((hΦ k).continuous_deriv (by simp)).norm.measurable.comp_aemeasurable
      hfm).aestronglyMeasurable.mul hdf.aestronglyMeasurable
  have hle (k : ℕ) (x : E) : ‖fderiv ℝ (fun x ↦ Φ k (f x)) x‖ ≤ K * ‖fderiv ℝ f x‖ := by
    rw [hDg, norm_deriv_eq_norm_fderiv]
    gcongr
    exact hΦK k _
  have hD (k : ℕ) : MemLp (fun x ↦ ‖fderiv ℝ (fun x ↦ Φ k (f x)) x‖) 2 μ :=
    (hdf.const_mul K).mono' (hDgm k)
      (.of_forall fun x ↦ by simpa only [norm_norm] using hle k x)
  have hlim : Tendsto (fun k ↦ ∫ x, ‖fderiv ℝ (fun x ↦ Φ k (f x)) x‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ x, ‖fderiv ℝ f x‖ ^ 2 ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (K * ‖fderiv ℝ f x‖) ^ 2)
      (fun k ↦ (hDgm k).pow 2) (hdf.const_mul K).integrable_sq
      (fun k ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
    · rw [norm_pow, norm_norm]
      exact pow_le_pow_left₀ (norm_nonneg _) (hle k x) 2
    · filter_upwards [hΦid (f x)] with k hk
      have hfk : (fun x ↦ Φ k (f x)) =ᶠ[𝓝 x] f := hk.comp_tendsto hf.continuous.continuousAt
      rw [hfk.fderiv_eq]
  refine memLp_two_and_variance_le_of_ae_tendsto (l := atTop) (X := fun k x ↦ Φ k (f x))
    (Frequently.of_forall fun k ↦ ?_) (hlim.const_mul C)
    (.of_forall fun x ↦ tendsto_const_nhds.congr' ?_)
  · obtain ⟨M, hM⟩ := (hΦ k).continuous.bounded_above_of_compact_support (hΦc k)
    exact ⟨.of_bound (hgm k).aestronglyMeasurable M (.of_forall fun x ↦ hM _),
      h _ (hg k) (hgm k) ⟨M, fun x ↦ hM _⟩ (hD k)⟩
  · filter_upwards [hΦid (f x)] with k hk
    exact hk.eq_of_nhds.symm

/-- **A smooth, almost everywhere measurable function with a square-integrable gradient is
square-integrable**, for a finite measure that satisfies a Poincaré inequality. In the definition
of the Poincaré inequality the square integrability of the function is a hypothesis. -/
theorem PoincareInequality.memLp_two [IsFiniteMeasure μ] (h : PoincareInequality μ C)
    (hf : ContDiff ℝ ∞ f) (hfm : AEMeasurable f μ)
    (hdf : MemLp (fun x ↦ ‖fderiv ℝ f x‖) 2 μ) : MemLp f 2 μ :=
  (memLp_two_and_variance_le_of_forall_bounded (n := ⊤) (by simp)
    (fun g hg hgm ⟨M, hM⟩ ↦ h.apply g hg (.of_bound hgm.aestronglyMeasurable M (.of_forall hM)))
    hf hfm hdf).1

end MeasureTheory.Measure
