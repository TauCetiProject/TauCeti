/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.PreciseRepresentative

/-!
# Continuity of the precise representative where the oscillation vanishes

If the essential oscillation of a locally integrable function `f` on `ball x r` tends to `0` with
`r` at every point `x` of an open set, then the precise representative of `f` is continuous there.
No rate is needed, and the convergence need not be uniform in `x`.

## Main declarations

* `TauCeti.MeasureTheory.continuousOn_preciseRepresentative`: the criterion.
* `TauCeti.MeasureTheory.mapsTo_of_continuousOn_of_ae_mem`: a function continuous on an open set
  with values almost everywhere in a closed set has all its values there. So the continuous
  representative of a function keeps constraints such as having values in a compact group.

## References

* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, §1.7
  (Lebesgue points and the precise representative).
-/

public section

open Filter Metric MeasureTheory Set Topology

namespace TauCeti.MeasureTheory

variable {X E : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [μ.IsOpenPosMeasure]
  {f : X → E} {U : Set X}

/-- **Vanishing oscillation gives continuity.** Let `f` be locally integrable on the open set `U`.
If for every `x ∈ U` and every `ε > 0` the function takes values almost everywhere on some ball
around `x` in a closed ball of radius `ε`, then the precise representative of `f` is continuous on
`U`. Here `E` is complete and `μ` is positive on open sets. -/
theorem continuousOn_preciseRepresentative (hU : IsOpen U) (hf : LocallyIntegrableOn f U μ)
    (hosc : ∀ x ∈ U, ∀ ε > 0, ∃ r > 0, ∃ c : E,
      ∀ᵐ y ∂μ.restrict (ball x r), f y ∈ closedBall c ε) :
    ContinuousOn (preciseRepresentative μ f) U := by
  have hint : ∀ w ∈ U, IntegrableAtFilter f (𝓝 w) μ := fun w hw ↦ by
    simpa [hU.nhdsWithin_eq hw] using hf w hw
  intro x hx
  refine Metric.continuousWithinAt_iff.2 fun ε hε ↦ ?_
  obtain ⟨r, hr, c, hc⟩ := hosc x hx (ε / 3) (by positivity)
  -- All values of the precise representative near `x` lie in the closed ball about `c`.
  have hmem : ∀ w ∈ U, w ∈ ball x r → preciseRepresentative μ f w ∈ closedBall c (ε / 3) :=
    fun w hw hwr ↦ preciseRepresentative_mem (convex_closedBall _ _) isClosed_closedBall
      (sub_pos.2 hwr) (hint w hw)
      (ae_restrict_of_ae_restrict_of_subset (ball_subset_ball' (by simp)) hc)
      (tendsto_setAverage_closedBall_preciseRepresentative (hint w hw) (hosc w hw))
  refine ⟨r, hr, fun {w} hw hwr ↦ ?_⟩
  have h1 := mem_closedBall.1 (hmem w hw hwr)
  have h2 := mem_closedBall'.1 (hmem x hx (mem_ball_self hr))
  linarith [dist_triangle (preciseRepresentative μ f w) c (preciseRepresentative μ f x)]

/-- **Closed constraints hold everywhere for continuous functions.** Let `g` be continuous on the
open set `U`. If `g x` lies in the closed set `K` for almost every `x ∈ U`, then it does for every
`x ∈ U`. Here `μ` is positive on open sets. -/
theorem mapsTo_of_continuousOn_of_ae_mem {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y] {μ : Measure X} [μ.IsOpenPosMeasure] {g : X → Y}
    {U : Set X} {K : Set Y} (hU : IsOpen U) (hg : ContinuousOn g U) (hK : IsClosed K)
    (h : ∀ᵐ x ∂μ.restrict U, g x ∈ K) : MapsTo g U K := by
  rw [ae_restrict_iff' hU.measurableSet] at h
  have hnull : μ (U ∩ g ⁻¹' Kᶜ) = 0 :=
    measure_mono_null (t := {x | ¬ (x ∈ U → g x ∈ K)}) (fun x hx hc ↦ hx.2 (hc hx.1)) (ae_iff.1 h)
  have hempty := ((hg.isOpen_inter_preimage hU hK.isOpen_compl).measure_eq_zero_iff μ).1 hnull
  intro x hx
  by_contra hxK
  exact (Set.eq_empty_iff_forall_notMem.1 hempty) x ⟨hx, hxK⟩

end TauCeti.MeasureTheory
