/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import TauCeti.MeasureTheory.Function.MemLpLoc
import TauCeti.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Local `Lᵖ` norms on small balls

Let `f` be locally `Lᵖ` on an open subset `U` of a nontrivial finite-dimensional real normed space
with an additive Haar measure, `1 ≤ p < ∞`. Its `Lᵖ` norm on a ball `B(x, r)` tends to `0` as
`r → 0`, uniformly for the centres `x` in a compact subset of `U`
(`TauCeti.MemLpLoc.exists_pos_forall_eLpNorm_restrict_ball_le`). The balls of radius `r` all have
the same measure, which tends to `0`, and `f` is uniformly integrable in `Lᵖ` on a compact
neighbourhood of the centres.

At the critical exponent `p = d`, the dimension, the `Lᵈ` norm of the gradient on a ball bounds
the mean oscillation of a Sobolev function there independently of the radius, so this uniform
smallness makes the mean oscillation of a `W^{1,d}_loc` function on small balls uniformly small
on compact sets.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set Topology
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Nontrivial E] [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  [NormedAddCommGroup F] {f : E → F} {p : ℝ≥0∞} {U S : Set E}

/-- **Local `Lᵖ` norms on small balls are uniformly small.** If `f` is locally `Lᵖ` on an open set
`U`, `1 ≤ p < ∞`, and `S ⊆ U` is compact, then for every `ε > 0` there is `r₀ > 0` such that
`‖f‖_{Lᵖ(B(x, r))} ≤ ε` for every centre `x ∈ S` and every radius `r ≤ r₀`. -/
theorem MemLpLoc.exists_pos_forall_eLpNorm_restrict_ball_le (hf : MemLpLoc p U f μ)
    (hp : 1 ≤ p) (hp' : p ≠ ∞) (hU : IsOpen U) (hS : IsCompact S) (hSU : S ⊆ U) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ r₀ > 0, ∀ x ∈ S, ∀ r ≤ r₀, eLpNorm f p (μ.restrict (ball x r)) ≤ ε := by
  -- `f` is `Lᵖ` on a neighbourhood `V` of `S` with compact closure in `U`, so uniformly integrable
  -- there, and `V` contains the closed balls of radius at most `δ` about the points of `S`.
  obtain ⟨V, -, δ, hδ, hVc, hVU, hδV⟩ := hS.exists_isOpen_closedBall_subset hU hSU
  obtain ⟨η, hη, hηf⟩ :=
    (hf.memLp_restrict_of_isCompact_closure hVc hVU).eLpNorm_indicator_le hp hp' hε
  -- Balls of small radius have measure at most `η`, as `μ (closedBall 0 r) = r ^ d μ (ball 0 1)`.
  obtain ⟨r₁, hr₁, hr₁η⟩ : ∃ r₁ > 0, μ (closedBall (0 : E) r₁) ≤ η := by
    have h : Tendsto (fun r : ℝ => ENNReal.ofReal (r ^ finrank ℝ E) * μ (ball (0 : E) 1)) (𝓝 0)
        (𝓝 0) := by
      simpa [zero_pow finrank_pos.ne'] using ENNReal.Tendsto.mul_const
        ((ENNReal.continuous_ofReal.comp (continuous_pow (finrank ℝ E))).tendsto 0)
        (.inr (measure_ball_lt_top (μ := μ) (x := 0) (r := 1)).ne)
    obtain ⟨r₁, hr₁η, hr₁⟩ := ((h.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).eventually
      (ge_mem_nhds hη) |>.and self_mem_nhdsWithin).exists
    exact ⟨r₁, hr₁, by rwa [Measure.addHaar_closedBall μ 0 (le_of_lt hr₁)]⟩
  refine ⟨min δ r₁, lt_min hδ hr₁, fun x hx r hr => ?_⟩
  have hBV : ball x r ⊆ V := ball_subset_closedBall.trans (hδV x hx r (hr.trans (min_le_left _ _)))
  have hBη : μ.restrict V (ball x r) ≤ η :=
    calc μ.restrict V (ball x r) ≤ μ (ball x r) := Measure.restrict_apply_le _ _
      _ = μ (ball (0 : E) r) := Measure.addHaar_ball_center μ x r
      _ ≤ μ (closedBall (0 : E) r₁) :=
          measure_mono (ball_subset_closedBall.trans
            (closedBall_subset_closedBall (hr.trans (min_le_right _ _))))
      _ ≤ η := hr₁η
  have hB : MeasurableSet (ball x r) := measurableSet_ball
  have h := hηf _ hB.nullMeasurableSet hBη
  rwa [eLpNorm_indicator_eq_eLpNorm_restrict hB.nullMeasurableSet, Measure.restrict_restrict hB,
    inter_eq_left.2 hBV] at h

end TauCeti
