/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Poisson.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Topology.MetricSpace.Pseudo.Defs

/-!
# Poisson representation from almost everywhere radial boundary values

A bounded holomorphic function on a disc is the Poisson integral of any almost everywhere
radial boundary trace. The trace is automatically circle integrable, including for a Banach
space valued function. No continuity of the trace at every boundary point is required.

Continuity from within the disc at all but countably many boundary points is enough to supply
such a trace, and at the centre of the disc the Poisson formula becomes the mean value property
(`TauCeti.circleAverage_of_continuousWithinAt_off_countable`).

This allows the Poisson formula to be applied after a conformal change of variables with
exceptional boundary points, such as the two ends of a vertical strip. The auxiliary convergence
result applies to any continuous function bounded on the open disc and any continuous scalar
weight on its boundary.

## References

* J. Bergh and J. Löfström, *Interpolation Spaces. An Introduction*, Springer, 1976, §4.3.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Lemma C.2.9, p. 544.
-/

public section

open Filter Metric MeasureTheory Set Topology Real Complex

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] {f G : ℂ → E} {c : ℂ} {R S : ℝ}

/-- An almost everywhere radial trace of a bounded continuous function on an open disc is
circle integrable. No measurability assumption on the trace is needed. -/
theorem circleIntegrable_of_tendsto_circleMap (hR : 0 < R)
    (hf : ContinuousOn f (ball c R)) (hS : ∀ z ∈ ball c R, ‖f z‖ ≤ S)
    (hlim : ∀ᵐ θ, Tendsto (fun r ↦ f (circleMap c r θ)) (𝓝[<] R)
      (𝓝 (G (circleMap c R θ)))) : CircleIntegrable G c R := by
  obtain ⟨ρ, -, hρ, hρlim⟩ := exists_seq_strictMono_tendsto' hR
  have hρlim' : Tendsto ρ atTop (𝓝[<] R) :=
    tendsto_nhdsWithin_iff.2 ⟨hρlim, .of_forall fun n ↦ (hρ n).2⟩
  have hmem (n : ℕ) (θ : ℝ) : circleMap c (ρ n) θ ∈ ball c R :=
    sphere_abs_subset_ball (hρ n) (circleMap_mem_sphere' c _ θ)
  have hcont (n : ℕ) : Continuous fun θ ↦ f (circleMap c (ρ n) θ) :=
    hf.comp_continuous (continuous_circleMap c _) (hmem n)
  have hu := hlim.mono fun θ h ↦ h.comp hρlim'
  have hgm := aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hcont n).aestronglyMeasurable) hu
  have hgS : ∀ᵐ θ, ‖G (circleMap c R θ)‖ ≤ S :=
    hu.mono fun θ h ↦ le_of_tendsto' h.norm fun n ↦ hS _ (hmem n θ)
  rw [circleIntegrable_def, intervalIntegrable_iff]
  exact (intervalIntegrable_iff.1 (intervalIntegrable_const (c := S))).mono'
    hgm.restrict (ae_restrict_of_ae hgS)

/-- A function continuous from within the open disc at all but countably many points of its
boundary circle has radial limits at almost every point of the circle. -/
theorem ae_tendsto_circleMap_of_continuousWithinAt_off_countable {X : Type*}
    [TopologicalSpace X] {f : ℂ → X} (hR : 0 < R) {s : Set ℂ} (hs : s.Countable)
    (hcont : ∀ z ∈ sphere c R \ s, ContinuousWithinAt f (ball c R) z) :
    ∀ᵐ θ, Tendsto (fun r ↦ f (circleMap c r θ)) (𝓝[<] R) (𝓝 (f (circleMap c R θ))) := by
  filter_upwards [(hs.preimage_circleMap c hR.ne').ae_notMem volume] with θ hθ
  apply (hcont _ ⟨circleMap_mem_sphere c hR.le θ, hθ⟩).tendsto.comp
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact (show Continuous (fun r : ℝ ↦ circleMap c r θ) by fun_prop [circleMap]).tendsto R
      |>.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT hR] with r hr
    exact sphere_abs_subset_ball hr (circleMap_mem_sphere' c r θ)

section Weighted

variable [NormedSpace ℝ E]

/-- Radial dilations of a bounded continuous function converge in every continuously weighted
circle average to the corresponding average of its almost everywhere radial trace. -/
theorem tendsto_circleAverage_smul_of_tendsto_circleMap (hR : 0 < R)
    (hf : ContinuousOn f (ball c R)) (hS : ∀ z ∈ ball c R, ‖f z‖ ≤ S)
    (hlim : ∀ᵐ θ, Tendsto (fun r ↦ f (circleMap c r θ)) (𝓝[<] R)
      (𝓝 (G (circleMap c R θ)))) {k : ℂ → ℝ}
    (hk : ContinuousOn k (sphere c R)) :
    Tendsto (fun r : ℝ ↦ circleAverage (fun z ↦ k z • f (c + (r / R : ℂ) * (z - c))) c R)
      (𝓝[<] R) (𝓝 (circleAverage (k • G) c R)) := by
  have hscale (r θ : ℝ) : c + (r / R : ℂ) * (circleMap c R θ - c) = circleMap c r θ := by
    simp only [circleMap, add_sub_cancel_left]
    field_simp
  have hmem {r : ℝ} (hr : r ∈ Ioo 0 R) (θ : ℝ) : circleMap c r θ ∈ ball c R :=
    sphere_abs_subset_ball hr (circleMap_mem_sphere' c _ θ)
  have hkc : Continuous fun θ ↦ k (circleMap c R θ) :=
    hk.comp_continuous (continuous_circleMap c _) fun θ ↦ circleMap_mem_sphere c hR.le θ
  obtain ⟨K, hK⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hk
  have hevent : ∀ᶠ r in 𝓝[<] R, r ∈ Ioo 0 R :=
    Ioo_mem_nhdsLT hR
  simp only [circleAverage_def, hscale]
  refine Tendsto.const_smul (intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ ↦ K * S) ?_ ?_ intervalIntegrable_const ?_) _
  · filter_upwards [hevent] with r hr
    exact (hkc.smul (hf.comp_continuous (continuous_circleMap c _) (hmem hr))).aestronglyMeasurable
      |>.restrict
  · filter_upwards [hevent] with r hr
    exact .of_forall fun θ _ ↦ by
      rw [norm_smul]
      exact mul_le_mul (hK _ (circleMap_mem_sphere c hR.le θ)) (hS _ (hmem hr θ))
        (norm_nonneg _) ((norm_nonneg _).trans (hK _ (circleMap_mem_sphere c hR.le θ)))
  · exact hlim.mono fun θ h _ ↦ h.const_smul _

end Weighted

variable [NormedSpace ℂ E] [CompleteSpace E]

/-- The Poisson formula for a bounded holomorphic function with almost everywhere radial
boundary trace. In particular, its values are determined by that trace up to null sets. -/
theorem circleAverage_poissonKernel_smul_of_tendsto_circleMap (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hS : ∀ z ∈ ball c R, ‖f z‖ ≤ S)
    (hlim : ∀ᵐ θ, Tendsto (fun r ↦ f (circleMap c r θ)) (𝓝[<] R)
      (𝓝 (G (circleMap c R θ)))) {w : ℂ} (hw : w ∈ ball c R) :
    circleAverage (poissonKernel c w • G) c R = f w := by
  have hk := continuousOn_poissonKernel (c := c)
    (Set.disjoint_right.mp sphere_disjoint_ball hw)
  have hav := tendsto_circleAverage_smul_of_tendsto_circleMap hR hf.continuousOn hS hlim hk
  have hevent : ∀ᶠ r in 𝓝[<] R, r ∈ Ioo 0 R := Ioo_mem_nhdsLT hR
  have hformula {r : ℝ} (hr : r ∈ Ioo 0 R) :
      circleAverage (fun z ↦ poissonKernel c w z • f (c + (r / R : ℂ) * (z - c))) c R =
        f (c + (r / R : ℂ) * (w - c)) := by
    have hmem (z : ℂ) (hz : z ∈ closedBall c R) : c + (r / R : ℂ) * (z - c) ∈ ball c R := by
      have hz' := mem_closedBall_iff_norm.1 hz
      rw [mem_ball_iff_norm, add_sub_cancel_left]
      simp only [norm_mul, norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
        abs_of_pos hR]
      calc r / R * ‖z - c‖ ≤ r / R * R := mul_le_mul_of_nonneg_left hz' (div_pos hr.1 hR).le
        _ = r := div_mul_cancel₀ _ hR.ne'
        _ < R := hr.2
    have hdiff : DiffContOnCl ℂ (fun z ↦ f (c + (r / R : ℂ) * (z - c))) (ball c R) := by
      apply DifferentiableOn.diffContOnCl
      intro z hz
      rw [closure_ball c hR.ne'] at hz
      exact ((hf.differentiableAt (isOpen_ball.mem_nhds (hmem z hz))).comp z
        (by fun_prop)).differentiableWithinAt
    simpa only [Pi.smul_def'] using hdiff.circleAverage_poissonKernel_smul hw
  have hv : Tendsto (fun r : ℝ ↦ c + (r / R : ℂ) * (w - c)) (𝓝[<] R) (𝓝 w) := by
    convert (((continuous_ofReal.tendsto R).div_const R).mul_const (w - c)).const_add c
      |>.mono_left nhdsWithin_le_nhds using 1
    simp [hR.ne']
  exact tendsto_nhds_unique hav ((hf.continuousOn.continuousAt (isOpen_ball.mem_nhds hw)).tendsto
    |>.comp hv |>.congr' (hevent.mono fun r hr ↦ (hformula hr).symm))

/-- A bounded holomorphic function on a disc satisfies the Poisson formula if, at all but
countably many boundary points, it is continuous from within the open disc. Values at those
exceptional points are unrestricted. -/
theorem circleAverage_poissonKernel_smul_of_continuousWithinAt_off_countable
    (hf : DifferentiableOn ℂ f (ball c R)) (hS : ∀ z ∈ ball c R, ‖f z‖ ≤ S)
    {s : Set ℂ} (hs : s.Countable)
    (hcont : ∀ z ∈ sphere c R \ s, ContinuousWithinAt f (ball c R) z)
    {w : ℂ} (hw : w ∈ ball c R) :
    circleAverage (poissonKernel c w • f) c R = f w :=
  circleAverage_poissonKernel_smul_of_tendsto_circleMap (pos_of_mem_ball hw) hf hS
    (ae_tendsto_circleMap_of_continuousWithinAt_off_countable (pos_of_mem_ball hw) hs hcont) hw

/-- **Mean value property** for a bounded holomorphic function on a disc that is continuous from
within the open disc at all but countably many boundary points: its average over the boundary
circle is its value at the centre. Values at the exceptional points are unrestricted. -/
theorem circleAverage_of_continuousWithinAt_off_countable (hR : 0 ≤ R)
    (hf : DifferentiableOn ℂ f (ball c R)) (hS : ∀ z ∈ ball c R, ‖f z‖ ≤ S)
    {s : Set ℂ} (hs : s.Countable)
    (hcont : ∀ z ∈ sphere c R \ s, ContinuousWithinAt f (ball c R) z) :
    circleAverage f c R = f c := by
  obtain rfl | hR := hR.eq_or_lt
  · exact circleAverage_zero
  rw [← circleAverage_poissonKernel_smul_of_continuousWithinAt_off_countable hf hS hs hcont
    (mem_ball_self hR)]
  refine circleAverage_congr_sphere fun z hz ↦ ?_
  have hz : ‖z - c‖ ≠ 0 := by
    rw [mem_sphere_iff_norm.1 hz, abs_of_pos hR]
    exact hR.ne'
  simp [poissonKernel_def, hz]

end TauCeti
