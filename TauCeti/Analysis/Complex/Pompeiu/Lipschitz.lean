/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Pompeiu.Basic
public import TauCeti.Analysis.Complex.Wirtinger.Basic
import Mathlib.Analysis.Complex.Liouville
import TauCeti.Analysis.Calculus.FDeriv.Integrable.Basic
import TauCeti.Analysis.Complex.Pompeiu.Pointwise
import TauCeti.Analysis.Complex.Pompeiu.Weak
import TauCeti.Analysis.Complex.Wirtinger.Weyl
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz

/-!
# The Cauchy transform of the `\bar∂` of a Lipschitz function

A compactly supported Lipschitz function `v : ℂ → F`, with values in a finite-dimensional complex
normed space, is differentiable only almost everywhere, and its conjugate Wirtinger derivative
`\bar∂v` is only a bounded measurable function, in every `Lᵖ`
(`LipschitzWith.memLp_conjWirtingerDeriv`). It is nevertheless the Cauchy transform of `\bar∂v`
(`LipschitzWith.cauchyTransform_conjWirtingerDeriv`): the difference `v - T (\bar∂v)` has weak
`\bar∂` zero, so it is entire by Weyl's lemma, and it vanishes at infinity, so it is zero by
Liouville's theorem. For `C¹` functions this is
`HasCompactSupport.cauchyTransform_conjWirtingerDeriv`.

## Main results

* `LipschitzWith.memLp_conjWirtingerDeriv`: the `\bar∂` of a compactly supported Lipschitz function
  is in every `Lᵖ`.
* `LipschitzWith.cauchyTransform_conjWirtingerDeriv`: a compactly supported Lipschitz function is
  the Cauchy transform of its `\bar∂`.
-/

public section

open MeasureTheory Filter Topology Complex TopologicalSpace
open scoped ENNReal NNReal

namespace TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {v : ℂ → F}
  {K : ℝ≥0}

omit [FiniteDimensional ℂ F] in
private theorem support_conjWirtingerDeriv_subset (v : ℂ → F) :
    Function.support (fun z ↦ conjWirtingerDeriv v z 1) ⊆ tsupport v := fun z hz ↦ by
  by_contra h
  exact hz (by simp [conjWirtingerDeriv_of_notMem_tsupport h])

omit [FiniteDimensional ℂ F] in
private theorem norm_conjWirtingerDeriv_apply_one_le (hv : LipschitzWith K v) (z : ℂ) :
    ‖conjWirtingerDeriv v z 1‖ ≤ K :=
  (norm_conjWirtingerDeriv_apply_le v z 1).trans <| by
    simpa using norm_fderiv_le_of_lipschitz ℝ hv

/-- **The conjugate Wirtinger derivative of a compactly supported Lipschitz function is in every
`Lᵖ`.** It is a fixed continuous linear image of the derivative, which is bounded by the Lipschitz
constant and vanishes off the support. -/
theorem _root_.LipschitzWith.memLp_conjWirtingerDeriv (hv : LipschitzWith K v)
    (hc : HasCompactSupport v) (p : ℝ≥0∞) : MemLp (fun z ↦ conjWirtingerDeriv v z 1) p volume := by
  have := FiniteDimensional.completeSpace ℂ F
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  borelize (ℂ →L[ℝ] F)
  have hD : MemLp (fderiv ℝ v) p volume :=
    (memLp_norm_iff (measurable_fderiv ℝ v).aestronglyMeasurable).1
      (hv.memLp_norm_fderiv (𝕜 := ℝ) hc)
  simpa only [conjWirtingerDeriv_apply_eq_complexAntilinearPartL, Function.comp_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] using
    ((ContinuousLinearMap.apply ℝ F (1 : ℂ)).comp
      ContinuousLinearMap.complexAntilinearPartL).comp_memLp' hD

/-- **A compactly supported Lipschitz function is the Cauchy transform of its `\bar∂`.** -/
theorem _root_.LipschitzWith.cauchyTransform_conjWirtingerDeriv (hv : LipschitzWith K v)
    (hc : HasCompactSupport v) : cauchyTransform (fun z ↦ conjWirtingerDeriv v z 1) = v := by
  have := FiniteDimensional.completeSpace ℂ F
  have : FiniteDimensional ℝ F := .trans ℝ ℂ F
  set g : ℂ → F := fun z ↦ conjWirtingerDeriv v z 1
  have hgc : HasCompactSupport g := hc.mono' (support_conjWirtingerDeriv_subset v)
  have hgi : Integrable g := memLp_one_iff_integrable.1 (hv.memLp_conjWirtingerDeriv hc 1)
  -- `v - T (\bar∂v)` is entire and tends to `0` at infinity.
  have hw : HasWeakConjWirtingerDerivOn volume ⊤ v g := by
    have h := (hv.locallyLipschitz.locallyLipschitzOn (s := ((⊤ : Opens ℂ) : Set ℂ)))
      |>.hasWeakFDerivOn_fderiv (μ := volume) |>.hasWeakConjWirtingerDerivOn
    simpa only [g, conjWirtingerDeriv_apply, smul_eq_mul, mul_one] using h
  have hd := hw.sub (hasWeakConjWirtingerDerivOn_cauchyTransform hgi ⊤)
  rw [sub_self] at hd
  obtain ⟨r, hr⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
  have hTc : Continuous (cauchyTransform g) :=
    continuous_cauchyTransform_of_norm_le hgi.aestronglyMeasurable
      ((support_conjWirtingerDeriv_subset v).trans hr) (M := K)
      (ae_of_all _ (norm_conjWirtingerDeriv_apply_one_le hv))
  have hdiff : Differentiable ℂ (v - cauchyTransform g) := differentiableOn_univ.1
    (hd.differentiableOn (hv.continuous.sub hTc).continuousOn)
  have h0 : Tendsto (v - cauchyTransform g) (cocompact ℂ) (𝓝 0) := by
    rw [← sub_zero (0 : F)]
    refine Tendsto.sub hc.is_zero_at_infty ?_
    rw [← Metric.cobounded_eq_cocompact]
    exact hgc.tendsto_cauchyTransform_cobounded hgi
  exact (sub_eq_zero.1 (funext fun z ↦ hdiff.apply_eq_of_tendsto_cocompact z h0)).symm

end TauCeti
