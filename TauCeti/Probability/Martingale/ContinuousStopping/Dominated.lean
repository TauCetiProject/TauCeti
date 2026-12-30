/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Martingale.ContinuousStopping

/-!
# Dominated optional stopping at a possibly infinite time

Let `M` be a martingale under a finite measure with almost surely right-continuous paths, indexed
by a second-countable linear order with a least time and the order topology. Let `τ` be a stopping
time which may be infinite. If the stopped process is dominated by an integrable function
and `M` tends to `0` on the event `{τ = ∞}`, then the expectation of `M_τ` over `{τ < ∞}` is that of
the initial value of `M`
(`MeasureTheory.Martingale.setIntegral_stoppedValue_eq_of_norm_stoppedProcess_le`). Applied to an
exponential martingale, this computes the Laplace transform of a passage time that may be infinite.
The case of an almost surely finite `τ` is
`MeasureTheory.Martingale.integral_stoppedValue_eq_of_norm_stoppedProcess_le`.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace MeasureTheory

/-- **Optional stopping under domination, at a possibly infinite time.** Let `τ` be a stopping time
and `M` a martingale under a finite measure, indexed by a second-countable linear order with a least
time and the order topology. Assume that the paths are almost surely right-continuous and that
`M` almost surely tends to `0` on `{τ = ⊤}`. If at each time the stopped process is almost surely
bounded in norm by one integrable function `g`, then the integral of `M_τ` over the event
`{τ ≠ ⊤}` is the expectation of `M` at the initial time. -/
theorem Martingale.setIntegral_stoppedValue_eq_of_norm_stoppedProcess_le {Ω ι E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ℱ : Filtration ι mΩ} {M : ι → Ω → E} {τ : Ω → WithTop ι} (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ)
    (htop : ∀ᵐ ω ∂μ, τ ω = ⊤ → Tendsto (M · ω) atTop (𝓝 0)) {g : Ω → ℝ} (hg : Integrable g μ)
    (hle : ∀ t, ∀ᵐ ω ∂μ, ‖MeasureTheory.stoppedProcess M τ t ω‖ ≤ g ω) :
    ∫ ω in {ω | τ ω ≠ ⊤}, stoppedValue M τ ω ∂μ = ∫ ω, M ⊥ ω ∂μ := by
  have hmeas : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  have : CompleteSpace E := hE
  have hlim : Tendsto (fun t ↦ ∫ ω, MeasureTheory.stoppedProcess M τ t ω ∂μ) atTop
      (𝓝 (∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ) ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence g (.of_forall fun t ↦ ?_)
      (.of_forall hle) hg ?_
    · exact (hM.integrable_stoppedProcess hcont hτ t).aestronglyMeasurable
    · filter_upwards [htop] with ω hω
      by_cases h : τ ω = ⊤
      · have hfun : (fun t : ι ↦ MeasureTheory.stoppedProcess M τ t ω) = fun t ↦ M t ω :=
          funext fun t ↦ stoppedProcess_eq_of_le (h ▸ le_top)
        rw [hfun]
        simpa [h] using hω h
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h
        have hmem : ω ∈ {ω | τ ω ≠ ⊤} := h
        rw [Set.indicator_of_mem hmem]
        refine tendsto_nhds_of_eventually_eq ((eventually_ge_atTop k).mono fun t ht ↦ ?_)
        rw [stoppedProcess_eq_of_ge (hk ▸ WithTop.coe_le_coe.2 ht), stoppedValue]
  have hconst : (fun t : ι ↦ ∫ ω, MeasureTheory.stoppedProcess M τ t ω ∂μ) =
      fun _ ↦ ∫ ω, M ⊥ ω ∂μ :=
    funext fun t ↦ hM.integral_stoppedProcess_eq hcont hτ t
  rw [← integral_indicator hmeas]
  exact tendsto_nhds_unique hlim (by rw [hconst]; exact tendsto_const_nhds)

end MeasureTheory
