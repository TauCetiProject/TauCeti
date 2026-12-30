/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import Mathlib.Analysis.Complex.HalfPlane

/-!
# The continuity theorem for resolvent transforms

Let the resolvent transforms `m_{μᵢ}(z) = ∫ (x - z)⁻¹ dμᵢ(x)` of probability measures on `ℝ`
converge, along an arbitrary filter, to a function `g` at every point of the upper half-plane. In
general `g` is the transform of a measure of mass at most `1`, since mass can escape to infinity.
If `iy g(iy) → -1` as `y → ∞`, then no mass escapes and the measures converge weakly to a
probability measure. This is the analogue for resolvent transforms of Lévy's continuity theorem:
the limiting measure is part of the conclusion, whereas
`MeasureTheory.ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform` has it as a hypothesis.

Weak convergence of finite measures also gives convergence of the derivatives of the
transforms off the real axis.

## Main results

* `MeasureTheory.ProbabilityMeasure.exists_tendsto_of_tendsto_resolventTransform`: the continuity
  theorem.
* `MeasureTheory.ProbabilityMeasure.continuousAt_of_tendsto_resolventTransform`: a limit of
  transforms in the upper half-plane is continuous there.
* `MeasureTheory.FiniteMeasure.tendsto_deriv_resolventTransform_of_tendsto`: weak convergence
  gives convergence of the derivatives of the transforms off the real axis.

## References

* J. S. Geronimo, T. P. Hill, *Necessary and sufficient condition that the limit of Stieltjes
  transforms is a Stieltjes transform*, J. Approx. Theory 121 (2003), 54–60.
-/

public section

open Filter Complex Set Topology

namespace MeasureTheory

variable {ι : Type*} {l : Filter ι}

/-- Weak convergence of finite measures on `ℝ` gives convergence of the derivatives of their
resolvent transforms at every point off the real axis. -/
theorem FiniteMeasure.tendsto_deriv_resolventTransform_of_tendsto {μs : ι → FiniteMeasure ℝ}
    {μ : FiniteMeasure ℝ} (h : Tendsto μs l (𝓝 μ)) {z : ℂ} (hz : z.im ≠ 0) :
    Tendsto (fun i ↦ deriv (resolventTransform (μs i : Measure ℝ)) z) l
      (𝓝 (deriv (resolventTransform (μ : Measure ℝ)) z)) := by
  simp_rw [fun ν : FiniteMeasure ℝ ↦
    (hasDerivAt_resolventTransform_of_im_ne_zero (μ := (ν : Measure ℝ)) hz).deriv]
  have hb (x : ℝ) : ‖resolvent z x ^ 2‖ ≤ |z.im|⁻¹ ^ 2 := by
    rw [norm_pow]
    gcongr
    exact norm_resolvent_real_le z x hz
  rw [FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at h
  simpa only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, Pi.pow_apply] using
    h (.ofNormedAddCommGroup _ ((continuous_resolvent_real hz).pow 2) _ hb)

namespace ProbabilityMeasure

variable {μs : ι → ProbabilityMeasure ℝ}

/-- If the resolvent transforms of probability measures `μᵢ` on `ℝ` converge to a function `g` at
every point of the upper half-plane, then `g` is continuous there. -/
theorem continuousAt_of_tendsto_resolventTransform [l.NeBot] {g : ℂ → ℂ}
    (h : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l (𝓝 (g z)))
    {z : ℂ} (hz : 0 < z.im) : ContinuousAt g z := by
  -- The Lipschitz bound for the transforms passes to `g`.
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (g := fun w ↦ ‖w - z‖ / (|w.im| * |z.im|)) ?_ ?_)
  · filter_upwards [(isOpen_im_gt 0).mem_nhds hz] with w hw
    refine le_of_tendsto ((h w hw).sub (h z hz)).norm (.of_forall fun i ↦ ?_)
    simpa using norm_resolventTransform_sub_le (μ := (μs i : Measure ℝ)) hw.ne' hz.ne'
  · have : ContinuousAt (fun w : ℂ ↦ ‖w - z‖ / (|w.im| * |z.im|)) z :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hz.ne')
    simpa using this.tendsto

/-- **Continuity theorem for resolvent transforms.** If the resolvent transforms of probability
measures `μᵢ` on `ℝ` converge at every point of the upper half-plane to a function `g` with
`iy g(iy) → -1` as `y → ∞`, then `μᵢ` converges weakly to a probability measure. -/
theorem exists_tendsto_of_tendsto_resolventTransform {g : ℂ → ℂ}
    (hg : Tendsto (fun y : ℝ ↦ y * I * g (y * I)) atTop (𝓝 (-1)))
    (h : ∀ z : ℂ, 0 < z.im →
      Tendsto (fun i ↦ resolventTransform (μs i : Measure ℝ) z) l (𝓝 (g z))) :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto μs l (𝓝 μ) := by
  obtain rfl | hl := l.eq_or_neBot
  · exact ⟨⟨Measure.dirac 0, inferInstance⟩, tendsto_bot⟩
  obtain ⟨D, hDsub, hDc, hD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {z : ℂ | 0 < z.im}).exists_countable_dense_subset
  have : Countable D := hDc.to_subtype
  have hemb := isEmbedding_resolventTransform (fun z hz ↦ (hDsub hz).ne') hD
  have hgD : Tendsto (fun i (z : D) ↦ resolventTransform (μs i : Measure ℝ) (z : ℂ)) l
      (𝓝 fun z ↦ g z) := tendsto_pi_nhds.2 fun z ↦ h z (hDsub z.property)
  -- The values of `g` on `D` are the limit of the transforms of a sequence `ρ` of measures.
  obtain ⟨x, hx, hxg⟩ := mem_closure_iff_seq_limit.1
    (mem_closure_of_tendsto hgD (.of_forall fun i ↦ mem_range_self (f := fun ρ :
      ProbabilityMeasure ℝ ↦ fun z : D ↦ resolventTransform (ρ : Measure ℝ) (z : ℂ)) (μs i)))
  choose ρ hρ using hx
  have hρg {z : ℂ} (hz : 0 < z.im) :
      Tendsto (fun n ↦ resolventTransform (ρ n : Measure ℝ) z) atTop (𝓝 (g z)) :=
    tendsto_resolventTransform_of_mem_closure
      (fun w hw ↦ (tendsto_pi_nhds.1 hxg ⟨w, hw⟩).congr fun n ↦ (congrFun (hρ n) ⟨w, hw⟩).symm)
      hz.ne' (continuousAt_of_tendsto_resolventTransform h hz).continuousWithinAt (hD hz)
  -- The sequence is tight, so it converges weakly, and its limit has transform `g`.
  have htight : IsTightMeasureSet {(ρ n : Measure ℝ) | n} :=
    isTightMeasureSet_range_of_tendsto_resolventTransform hg fun y hy ↦ hρg (by simpa using hy)
  obtain ⟨ν, hν, -⟩ := existsUnique_tendsto_of_isTightMeasureSet_of_tendsto_resolventTransform
    htight (D := {z : ℂ | 0 < z.im}) (z₀ := I) (by simp)
    (mem_closure_ne_iff_frequently_within.2 (eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_im_gt 0).mem_nhds (by simp : 0 < I.im))).frequently) fun z hz ↦ hρg hz
  refine ⟨ν, hemb.tendsto_nhds_iff.2 (tendsto_pi_nhds.2 fun z ↦ ?_)⟩
  have hz := hDsub z.property
  rw [tendsto_nhds_unique (tendsto_resolventTransform_of_tendsto hν hz.ne') (hρg hz)]
  exact h z hz

end ProbabilityMeasure

end MeasureTheory
