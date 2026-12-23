/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.Calculus.DerivativeTest
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Calculus.ParametricIntegral.CompactSupport
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Second variation along an affine family

Let `u` and `v` be continuous fields on a compact space with a finite measure for which
every open set is measurable. A `C²` integrand can then be differentiated twice under the
integral along `u + t • v`
(`ContDiff.hasDerivAt_deriv_integral_add_smul`). At a local minimum of a real-valued
integral the resulting second variation is nonnegative
(`IsLocalMin.integral_fderiv_fderiv_self_nonneg`).

`IsLocalMin.setIntegral_fderiv_fderiv_self_nonneg` localizes this inequality to a compact
measurable set of finite measure. For gradient energies this lets us assume continuity
of the gradients only on the support of the variation.
-/

public section

open MeasureTheory Set TauCeti

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] {u v : X → E}

/-- For continuous `u` and `v` on a compact space with measurable open sets and a finite
measure, the second derivative of the integral of a `C²` function along `u + t • v` is the
integral of the second directional derivative. -/
theorem ContDiff.hasDerivAt_deriv_integral_add_smul {𝕜 G : Type*} [RCLike 𝕜]
    [NormedSpace 𝕜 E] [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedSpace 𝕜 G]
    {F : E → G} (hF : ContDiff 𝕜 2 F) (hu : Continuous u) (hv : Continuous v) (t : 𝕜) :
    HasDerivAt (deriv fun s : 𝕜 ↦ ∫ x, F (u x + s • v x) ∂μ)
      (∫ x, fderiv 𝕜 (fderiv 𝕜 F) (u x + t • v x) (v x) (v x) ∂μ) t := by
  let D (s : 𝕜) (x : X) := F (u x + s • v x)
  let D₁ (s : 𝕜) (x : X) := fderiv 𝕜 F (u x + s • v x) (v x)
  let D₂ (s : 𝕜) (x : X) := fderiv 𝕜 (fderiv 𝕜 F) (u x + s • v x) (v x) (v x)
  have hF' := hF.fderiv_right (m := 1) le_rfl
  have hd (s : 𝕜) (x : X) : HasDerivAt (D · x) (D₁ s x) s :=
    ((hF.differentiable two_ne_zero _).hasFDerivAt.hasLineDerivAt (v x)).hasDerivAt_add_smul
  have hd' (s : 𝕜) (x : X) : HasDerivAt (D₁ · x) (D₂ s x) s := by
    have he : (D₁ · x) = deriv (D · x) := funext fun r ↦ (hd r x).deriv.symm
    rw [he]
    exact (hF'.differentiable one_ne_zero _).hasDerivAt_deriv_comp_add_smul
      (Filter.Eventually.of_forall (hF.differentiable two_ne_zero))
  have hline : Continuous (fun p : 𝕜 × X ↦ u p.2 + p.1 • v p.2) := by fun_prop
  have hc₁ : Continuous (Function.uncurry D₁) := by
    simpa only [Function.uncurry_def, D₁, Function.comp_def] using
      (hF'.continuous.comp hline).clm_apply (hv.comp continuous_snd)
  have hc₂ : Continuous (Function.uncurry D₂) := by
    simpa only [Function.uncurry_def, D₂, Function.comp_def] using
      (((hF'.continuous_fderiv one_ne_zero).comp hline).clm_apply
        (hv.comp continuous_snd)).clm_apply (hv.comp continuous_snd)
  exact hasDerivAt_deriv_integral_of_compact_support (D := D) Filter.univ_mem isCompact_univ
    (fun _ _ ↦ by dsimp only [D]; fun_prop)
    hc₁.continuousOn hc₂.continuousOn (fun s _ ↦ hd s) (fun s _ ↦ hd' s) (by simp)

/-- Under the hypotheses of `ContDiff.hasDerivAt_deriv_integral_add_smul`, if the integral
of `F (u + t • v)` has a local minimum at zero, the second variation in the direction `v`
is nonnegative. -/
theorem IsLocalMin.integral_fderiv_fderiv_self_nonneg [NormedSpace ℝ E] {F : E → ℝ}
    (hmin : IsLocalMin (fun t : ℝ ↦ ∫ x, F (u x + t • v x) ∂μ) 0)
    (hF : ContDiff ℝ 2 F) (hu : Continuous u) (hv : Continuous v) :
    0 ≤ ∫ x, fderiv ℝ (fderiv ℝ F) (u x) (v x) (v x) ∂μ := by
  have hc := continuous_parametric_integral_of_compactSpace μ
    (f := fun (t : ℝ) x ↦ F (u x + t • v x)) (by fun_prop)
  have h := deriv_deriv_nonneg_of_isLocalMin hc.continuousAt hmin
  rw [(hF.hasDerivAt_deriv_integral_add_smul hu hv 0).deriv] at h
  simpa using h

omit [CompactSpace X] [IsFiniteMeasure μ] in
/-- Suppose open sets are measurable and `u` and `v` are continuous on a compact measurable
set `K` of finite measure. If the integral over `K` of a `C²` function along `u + t • v` has
a local minimum at zero, its second variation is nonnegative. -/
theorem IsLocalMin.setIntegral_fderiv_fderiv_self_nonneg [NormedSpace ℝ E]
    {F : E → ℝ} {K : Set X}
    (hmin : IsLocalMin (fun t : ℝ ↦ ∫ x in K, F (u x + t • v x) ∂μ) 0)
    (hF : ContDiff ℝ 2 F) (hu : ContinuousOn u K) (hv : ContinuousOn v K)
    (hK : IsCompact K) (hm : MeasurableSet K) (hμ : μ K < ⊤) :
    0 ≤ ∫ x in K, fderiv ℝ (fderiv ℝ F) (u x) (v x) (v x) ∂μ := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have := Measure.isFiniteMeasure_comap_subtype_coe μ hμ.ne
  simp only [← integral_subtype_comap hm] at hmin ⊢
  simp only [continuousOn_iff_continuous_domRestrict, domRestrict_def] at hu hv
  exact hmin.integral_fderiv_fderiv_self_nonneg hF hu hv
