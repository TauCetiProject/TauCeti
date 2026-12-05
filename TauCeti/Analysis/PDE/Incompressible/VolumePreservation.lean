/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.Basic
public import TauCeti.Dynamics.Flow.Interval
public import TauCeti.Topology.MetricSpace.LogLipschitz
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Convolution.CompactSupport
import TauCeti.Analysis.Convolution.Oscillation
import TauCeti.Analysis.PDE.Incompressible.Convolution
import TauCeti.Dynamics.Flow.LogLipschitz
import TauCeti.Dynamics.Flow.Volume
import TauCeti.MeasureTheory.Measure.UniformLimit

/-!
# The flow of a solenoidal log-Lipschitz field preserves volume

Let `v : ℝ → E → E` be a time-dependent field on a finite-dimensional inner product space which,
on a time interval `[a, b]`, is continuous in time and log-Lipschitz in space, with a uniform
constant. By `TauCeti.exists_isFlowOn_of_logLipschitzWith` it has a flow. If every `v s` is
solenoidal, that is, has weak divergence zero, then the time maps of the flow preserve volume
(`TauCeti.IsFlowOn.measurePreserving_of_isSolenoidalOn`). The field need not be differentiable,
and the time maps need not be Lipschitz, so neither Liouville's formula nor a change of
variables applies to them directly.

## The argument

The mollified fields `ρ ⋆ v s` are smooth in space, Lipschitz uniformly in `s`, and classically
divergence-free, so their flows preserve volume (`TauCeti.IsFlowOn.measurePreserving`). Their
Lipschitz constants may tend to infinity as the support of `ρ` shrinks, but the fields converge
uniformly to `v`, hence their flows converge uniformly to the flow of `v`
(`TauCeti.IsFlowOn.tendstoUniformlyOn_of_logLipschitzWith`). A uniform limit of measure preserving
maps is measure preserving (`MeasureTheory.MeasurePreserving.of_tendstoUniformly`).

## References

* A. J. Majda, A. L. Bertozzi, *Vorticity and Incompressible Flow*, Cambridge University Press,
  2002, Chapter 8, §8.2.
* G. Crippa, G. Stefani, *An elementary proof of existence and uniqueness for the Euler flow in
  localized Yudovich spaces*, arXiv:2110.15648.
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set
open scoped Convolution NNReal Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {C : ℝ≥0}

variable {v φ : ℝ → E → E} {a b t : ℝ}

/-- **The flow of a solenoidal log-Lipschitz field preserves volume.** Let `v` be continuous in
time and log-Lipschitz in space on `[a, b]`, with a uniform constant, and let `v s` have weak
divergence zero for every `s ∈ [a, b]`. Then each time map on `[a, b]` of the flow of `v`
preserves every additive Haar measure. -/
theorem IsFlowOn.measurePreserving_of_isSolenoidalOn (hφ : IsFlowOn v φ a b)
    (hcont : ∀ x, ContinuousOn (v · x) (Icc a b)) (hLL : ∀ s ∈ Icc a b, LogLipschitzWith C (v s))
    (hdiv : ∀ s ∈ Icc a b, IsSolenoidalOn μ ⊤ (v s)) (ht : t ∈ Icc a b) :
    MeasurePreserving (φ t) μ μ := by
  have hvc := LogLipschitzWith.continuousOn_uncurry hLL hcont
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking one_pos
  have hρ (n : ℕ) : ContDiff ℝ 1 ((ρ n).normed μ) := (ρ n).contDiff_normed
  have hρc (n : ℕ) : HasCompactSupport ((ρ n).normed μ) := (ρ n).hasCompactSupport_normed
  -- The mollified fields, with the hypotheses of the smooth theory.
  let w : ℕ → ℝ → E → E := fun n s ↦ (ρ n).normed μ ⋆[lsmul ℝ ℝ, μ] v s
  have hloc (s : ℝ) (hs : s ∈ Icc a b) : LocallyIntegrable (v s) μ :=
    (hLL s hs).continuous.locallyIntegrable
  have hwc (n : ℕ) (x : E) : ContinuousOn (w n · x) (Icc a b) :=
    ((hρc n).continuousOn_uncurry_convolution_left (μ := μ) (lsmul ℝ ℝ) (hρ n).continuous hvc).comp
      (f := fun s ↦ (s, x)) (by fun_prop) fun s hs ↦ ⟨hs, mem_univ _⟩
  choose R hR using fun n ↦ (hρc n).isCompact.isBounded.exists_norm_le
  have hwL (n : ℕ) (s : ℝ) (hs : s ∈ Icc a b) :=
    (hLL s hs).lipschitzWith_convolution_left (μ := μ) (hρc n) (hρ n) (hR n)
  have hwd (n : ℕ) (s : ℝ) (hs : s ∈ Icc a b) (x : E) :=
    (hρc n).hasFDerivAt_convolution_left (lsmul ℝ ℝ) (hρ n) (hloc s hs) x
  have hwdc (n : ℕ) :
      ContinuousOn (fun p : ℝ × E ↦ fderiv ℝ (w n p.1) p.2) (Icc a b ×ˢ univ) :=
    (((hρc n).fderiv ℝ).continuousOn_uncurry_convolution_left _
      ((hρ n).continuous_fderiv one_ne_zero) hvc).congr fun p hp ↦ (hwd n p.1 hp.1 p.2).fderiv
  choose Ψ hΨ _ using fun n ↦ exists_isFlowOn (hwc n) (hwL n)
  have hmp (n : ℕ) : MeasurePreserving (Ψ n t) μ μ :=
    (hΨ n).measurePreserving (hwc n) (hwL n) (fun s hs x ↦ (hwd n s hs x).differentiableAt)
      (hwdc n) (fun s hs ↦ (hdiv s hs).trace_fderiv_convolution_eq_zero (hρc n) (hρ n)) ht μ
  -- The mollified fields converge uniformly to `v`, so their flows converge uniformly.
  have hw : TendstoUniformlyOn (fun n ↦ uncurry (w n)) (uncurry v) atTop (Icc a b ×ˢ univ) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδε⟩ := Metric.uniformEquicontinuous_iff.1
      (LogLipschitzWith.uniformEquicontinuous fun s : Icc a b ↦ hLL s s.property) (ε / 2)
      (half_pos hε)
    filter_upwards [(ContDiffBump.tendsto_rOut_shrinking (c := (0 : E)) one_pos).eventually
      (gt_mem_nhds hδ)] with n hn
    rintro ⟨s, x⟩ ⟨hs, -⟩
    rw [dist_comm]
    refine (ContDiffBump.dist_normed_convolution_le (hloc s hs).aestronglyMeasurable
      fun y hy ↦ ?_).trans_lt (half_lt_self hε)
    exact (hδε y x ((mem_ball.1 hy).trans hn) ⟨s, hs⟩).le
  have hlim : TendstoUniformly (fun n ↦ Ψ n t) (φ t) atTop := by
    refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1
      (hφ.tendstoUniformlyOn_of_logLipschitzWith hLL hΨ hw) ε hε] with n hn x
    exact hn (t, x) ⟨ht, mem_univ _⟩
  exact MeasurePreserving.of_tendstoUniformly hmp hlim

end TauCeti
