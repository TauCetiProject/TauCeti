/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Oscillation bounds pass to the precise representative

Let `f` be a map from a metric measure space to a Banach space which is integrable near every point
of a ball `B(z, r)`, and suppose that on every ball `B(w, s) ⊆ B(z, r)` the inequality
`‖f a - f b‖ ≤ C s ^ α`, with `α > 0`, holds for almost all pairs of points `a, b`. Then the
averages of `f` converge at every point of `B(z, r)`, and the precise representative of `f`
satisfies the same inequality at *all* pairs of points of `B(z, r)`, with the same constant
(`TauCeti.MeasureTheory.dist_preciseRepresentative_le_of_ae_ae_dist_le`). Morrey's embedding for
Sobolev maps is obtained from its almost-everywhere version in this way.
-/

public section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace TauCeti.MeasureTheory

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {f : X → F} {z x y : X} {r C α : ℝ}

/-- **An almost-everywhere oscillation bound holds everywhere for the precise representative.** If
`f` is integrable near every point of `ball z r`, and `‖f a - f b‖ ≤ C s ^ α` for almost all
`a, b ∈ ball w s`, for every ball `ball w s ⊆ ball z r`, then the precise representative of `f`
satisfies `‖f*(x) - f*(y)‖ ≤ C r ^ α` for all `x, y ∈ ball z r`. -/
theorem dist_preciseRepresentative_le_of_ae_ae_dist_le (hα : 0 < α)
    (hf : ∀ w ∈ ball z r, IntegrableAtFilter f (𝓝 w) μ)
    (hosc : ∀ (w : X) (s : ℝ), 0 < s → ball w s ⊆ ball z r → ∀ᵐ a ∂μ.restrict (ball w s),
      ∀ᵐ b ∂μ.restrict (ball w s), dist (f a) (f b) ≤ C * s ^ α)
    (hx : x ∈ ball z r) (hy : y ∈ ball z r) :
    dist (preciseRepresentative μ f x) (preciseRepresentative μ f y) ≤ C * r ^ α := by
  -- The averages converge at every point of the ball.
  have hlim : ∀ w ∈ ball z r, Tendsto (fun ε => ⨍ b in closedBall w ε, f b ∂μ) (𝓝[>] 0)
      (𝓝 (preciseRepresentative μ f w)) := fun w hw =>
    tendsto_setAverage_closedBall_preciseRepresentative_of_rpow hα (sub_pos.2 hw) (hf w hw)
      fun s hs hsr => by
        have : (ae (μ.restrict (ball w s))).NeBot :=
          ae_restrict_neBot.2 (measure_ball_pos μ w hs).ne'
        obtain ⟨a, ha⟩ := (hosc w s hs (ball_subset_ball' (by linarith))).exists
        exact ⟨f a, ha.mono fun b hb => by rwa [mem_closedBall, dist_comm]⟩
  -- A closed ball containing almost all values of `f` contains all values of `f*`.
  have hmem : ∀ (c : F), (∀ᵐ b ∂μ.restrict (ball z r), dist c (f b) ≤ C * r ^ α) →
      ∀ w ∈ ball z r, dist c (preciseRepresentative μ f w) ≤ C * r ^ α := fun c hc w hw => by
    rw [dist_comm, ← mem_closedBall]
    refine preciseRepresentative_mem (convex_closedBall _ _) isClosed_closedBall (sub_pos.2 hw)
      (hf w hw) ?_ (hlim w hw)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by simp)) hc] with b hb
    rwa [mem_closedBall, dist_comm]
  refine hmem _ ?_ y hy
  filter_upwards [hosc z r (dist_nonneg.trans_lt hx) subset_rfl] with a ha
  rw [dist_comm]
  exact hmem _ ha x hx

end TauCeti.MeasureTheory
