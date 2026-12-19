/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.LocallyNull
import TauCeti.MeasureTheory.Measure.OpenPos

/-!
# Lebesgue points along moving open balls

Mathlib's `IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub` is the Lebesgue differentiation
theorem along moving closed balls: for a uniformly locally doubling measure and a locally
integrable `f`, at almost every `x` the mean oscillation `⨍_{closedBall (c i) (r i)} ‖f - f x‖`
tends to zero whenever `r i → 0⁺` and `x ∈ closedBall (c i) (K * r i)`, for a fixed `K`. This file
proves the same for moving open balls `B(c i, r i)` and an additive Haar measure on a
finite-dimensional real normed space.

* **Almost every point.** Spheres are null for an additive Haar measure, so the averages over the
  open and the closed ball of the same positive radius agree, and Mathlib's closed-ball theorem
  applies.
* **A prescribed Lebesgue point.** Suppose `f` is integrable near `x` and the mean oscillation
  `⨍_{B(x, r)} ‖f - v‖` over the centred open balls tends to zero for a given value `v`. If
  `dist (c i) x ≤ K r i`, then `B(c i, r i) ⊆ B(x, κ r i)` with `κ = 1 + max K 0`, a ball of
  `κⁿ` times the measure in dimension `n`. So the mean oscillation of `f` about `v` over
  `B(c i, r i)` is at most `κⁿ` times that over `B(x, κ r i)`. It therefore tends to zero, and the
  averages of `f` over the moving balls tend to `v`. This holds at the given point `x`, not only
  almost everywhere.

Approximate identities and the uncentred maximal function average over such balls: an open ball
of radius `r` containing `x` has its centre within `r` of `x`, which is the case `K = 1`.

## Main results

* `TauCeti.tendsto_average_ball_norm_sub_of_tendsto_average_norm_sub`: at a prescribed Lebesgue
  value `v` for centred open balls, the mean oscillation about `v` tends to zero along moving
  open balls.
* `TauCeti.tendsto_average_ball_of_tendsto_average_norm_sub`: the averages along these balls tend
  to `v`.
* `MeasureTheory.Measure.ae_tendsto_average_ball_norm_sub`,
  `MeasureTheory.Measure.ae_tendsto_average_ball`: almost every point is a Lebesgue point of a
  locally integrable function along moving open balls.
* `MeasureTheory.Measure.ae_tendsto_average_ball_of_locallyIntegrableOn`: almost every point of an
  open set is a Lebesgue point, along centred open balls, of a function locally integrable there.

## References

* E. Stein, *Harmonic Analysis*, Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar, L. Weis, *Analysis in Banach Spaces, Volume I*,
  Section 2.3.
-/

public section

open Filter Metric MeasureTheory Module Set
open scoped Topology

namespace TauCeti

section PseudoMetricSpace

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] {f : X → F} {x : X}

/-- Along radii `r i → 0⁺` and centres with `x ∈ closedBall (c i) (K * r i)`, eventually the
radius is positive, `B(c i, r i) ⊆ B(x, κ r i)` for `κ = 1 + max K 0`, and `f` is integrable on
`B(x, κ r i)`. -/
private theorem eventually_ball_subset_ball_of_mem_closedBall {ι : Type*} {l : Filter ι}
    {c : ι → X} {r : ι → ℝ} {K : ℝ} (hr : Tendsto r l (𝓝[>] 0))
    (hc : ∀ᶠ i in l, x ∈ closedBall (c i) (K * r i)) (hf : IntegrableAtFilter f (𝓝 x) μ) :
    ∀ᶠ i in l, 0 < r i ∧ ball (c i) (r i) ⊆ ball x ((1 + max K 0) * r i) ∧
      IntegrableOn f (ball x ((1 + max K 0) * r i)) μ := by
  have hκr : Tendsto (fun i => (1 + max K 0) * r i) l (𝓝 0) := by
    simpa using (tendsto_nhds_of_tendsto_nhdsWithin hr).const_mul (1 + max K 0)
  filter_upwards [hc, hr.eventually self_mem_nhdsWithin,
    ((tendsto_closedBall_smallSets x).comp hκr).eventually hf.eventually] with i hci hri hfi
  refine ⟨hri, ball_subset_ball' ?_, hfi.mono_set ball_subset_closedBall⟩
  rw [mem_closedBall, dist_comm] at hci
  have hK := mul_le_mul_of_nonneg_right (le_max_left K 0) (le_of_lt hri)
  linarith

end PseudoMetricSpace

section Haar

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] {μ : Measure E} [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  {f : E → F} {x : E} {v : F} {ι : Type*} {l : Filter ι} {c : ι → E} {r : ι → ℝ} {K : ℝ}

/-- **Lebesgue points along moving open balls.** Let `μ` be an additive Haar measure and `f`
integrable near `x`, and suppose the mean oscillation `⨍_{B(x, r)} ‖f - v‖` tends to zero as
`r → 0⁺`. Then the mean oscillation of `f` about `v` over the balls `B(c i, r i)` tends to zero
whenever the radii `r i` tend to `0⁺` and `x ∈ closedBall (c i) (K * r i)` eventually. -/
theorem tendsto_average_ball_norm_sub_of_tendsto_average_norm_sub (hr : Tendsto r l (𝓝[>] 0))
    (hc : ∀ᶠ i in l, x ∈ closedBall (c i) (K * r i)) (hf : IntegrableAtFilter f (𝓝 x) μ)
    (hx : Tendsto (fun r => ⨍ y in ball x r, ‖f y - v‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun i => ⨍ y in ball (c i) (r i), ‖f y - v‖ ∂μ) l (𝓝 0) := by
  have hκ : 0 < 1 + max K 0 := add_pos_of_pos_of_nonneg one_pos (le_max_right K 0)
  have hκr : Tendsto (fun i => (1 + max K 0) * r i) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2
      ⟨by simpa using (tendsto_nhds_of_tendsto_nhdsWithin hr).const_mul (1 + max K 0),
        (hr.eventually self_mem_nhdsWithin).mono fun _ hi => mul_pos hκ hi⟩
  refine squeeze_zero' (.of_forall fun _ => average_nonneg fun _ => norm_nonneg _) ?_
    (by simpa using (hx.comp hκr).const_mul ((1 + max K 0) ^ finrank ℝ E))
  filter_upwards [eventually_ball_subset_ball_of_mem_closedBall hr hc hf] with i ⟨hri, hsub, hfi⟩
  -- The ball `B(x, κ r i)` contains `B(c i, r i)` and has `κⁿ` times its measure.
  have h := μ.setAverage_ball_le_div_pow_mul_setAverage_ball
    (.of_forall fun _ => norm_nonneg _) hri.le hsub
    (hfi.sub (integrableOn_const measure_ball_lt_top.ne)).norm
  rwa [mul_div_cancel_right₀ _ hri.ne'] at h

/-- **Averages along moving open balls tend to the Lebesgue value.** Let `μ` be an additive Haar
measure and `f` integrable near `x`, and suppose the mean oscillation `⨍_{B(x, r)} ‖f - v‖` tends
to zero as `r → 0⁺`. Then the averages of `f` over the balls `B(c i, r i)` tend to `v` whenever the
radii `r i` tend to `0⁺` and `x ∈ closedBall (c i) (K * r i)` eventually. -/
theorem tendsto_average_ball_of_tendsto_average_norm_sub [NormedSpace ℝ F] [CompleteSpace F]
    (hr : Tendsto r l (𝓝[>] 0)) (hc : ∀ᶠ i in l, x ∈ closedBall (c i) (K * r i))
    (hf : IntegrableAtFilter f (𝓝 x) μ)
    (hx : Tendsto (fun r => ⨍ y in ball x r, ‖f y - v‖ ∂μ) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun i => ⨍ y in ball (c i) (r i), f y ∂μ) l (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_average_ball_norm_sub_of_tendsto_average_norm_sub hr hc hf hx)
  filter_upwards [eventually_ball_subset_ball_of_mem_closedBall hr hc hf] with i ⟨hri, hsub, hfi⟩
  -- On a single ball, `‖⨍ f - v‖ ≤ ⨍ ‖f - v‖`.
  have h := norm_setAverage_sub_le_of_subset subset_rfl (measure_ball_pos μ (c i) hri).ne'
    measure_ball_lt_top.ne (hfi.mono_set hsub) v
  rwa [div_self (Metric.measureReal_ball_pos μ (c i) hri).ne', one_mul] at h

end Haar

end TauCeti

namespace MeasureTheory.Measure

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] (μ : Measure E) [μ.IsAddHaarMeasure] [NormedAddCommGroup F]
  {f : E → F}

/-- **Lebesgue differentiation theorem along moving open balls.** For an additive Haar measure
and a locally integrable `f`, almost every point `x` has the following property. Whenever radii
`r i` tend to `0⁺` and `x ∈ closedBall (c i) (K * r i)` eventually, the mean oscillation
`⨍_{B(c i, r i)} ‖f - f x‖` tends to zero. This is the open-ball form of
`IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub`. -/
theorem ae_tendsto_average_ball_norm_sub (hf : LocallyIntegrable f μ) (K : ℝ) :
    ∀ᵐ x ∂μ, ∀ {ι : Type*} {l : Filter ι} (c : ι → E) (r : ι → ℝ) (_ : Tendsto r l (𝓝[>] 0))
      (_ : ∀ᶠ i in l, x ∈ closedBall (c i) (K * r i)),
      Tendsto (fun i => ⨍ y in ball (c i) (r i), ‖f y - f x‖ ∂μ) l (𝓝 0) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average_norm_sub μ hf K]
    with x hx ι l c r hr hc
  -- At a positive radius the closed and the open ball differ by a null sphere.
  refine (hx c r hr hc).congr' ((hr.eventually self_mem_nhdsWithin).mono fun i hi => ?_)
  rw [μ.restrict_closedBall_eq_restrict_ball_of_ne_zero (c i) (ne_of_gt hi)]

/-- **Lebesgue differentiation theorem along moving open balls**, for the averages. For an
additive Haar measure and a locally integrable `f`, almost every point `x` has the following
property. Whenever radii `r i` tend to `0⁺` and `x ∈ closedBall (c i) (K * r i)` eventually, the
averages `⨍_{B(c i, r i)} f` tend to `f x`. This is the open-ball form of
`IsUnifLocDoublingMeasure.ae_tendsto_average`. -/
theorem ae_tendsto_average_ball [NormedSpace ℝ F] [CompleteSpace F] (hf : LocallyIntegrable f μ)
    (K : ℝ) :
    ∀ᵐ x ∂μ, ∀ {ι : Type*} {l : Filter ι} (c : ι → E) (r : ι → ℝ) (_ : Tendsto r l (𝓝[>] 0))
      (_ : ∀ᶠ i in l, x ∈ closedBall (c i) (K * r i)),
      Tendsto (fun i => ⨍ y in ball (c i) (r i), f y ∂μ) l (𝓝 (f x)) := by
  filter_upwards [μ.ae_tendsto_average_ball_norm_sub hf 0] with x hx ι l c r hr hc
  -- The centred balls `B(x, r)` are the case `K = 0` of the moving balls.
  exact TauCeti.tendsto_average_ball_of_tendsto_average_norm_sub hr hc (hf x)
    (hx (fun _ => x) id tendsto_id (.of_forall fun _ => by simp))

/-- **Lebesgue differentiation theorem on an open set.** For an additive Haar measure and a
function `f` locally integrable on an open set `U`, at almost every `x ∈ U` the averages of `f`
over the balls `B(x, r)` tend to `f x` as `r → 0⁺`. -/
theorem ae_tendsto_average_ball_of_locallyIntegrableOn [NormedSpace ℝ F] [CompleteSpace F]
    {U : Set E} (hU : IsOpen U) (hf : LocallyIntegrableOn f U μ) :
    ∀ᵐ x ∂μ, x ∈ U → Tendsto (fun r => ⨍ y in ball x r, f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  refine (TauCeti.ae_notMem_imp_of_forall_isCompact hU.isClosed_compl fun K hK hKU => ?_).mono
    fun x hx hxU => hx (not_not.2 hxU)
  rw [disjoint_compl_right_iff_subset] at hKU
  -- Replace `f` by its restriction to a compact neighbourhood `L` of `K` inside `U`.
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  set L := cthickening δ K
  have hg : Integrable (L.indicator f) μ :=
    (hf.integrableOn_compact_subset hδU hK.cthickening).integrable_indicator
      isClosed_cthickening.measurableSet
  filter_upwards [ae_restrict_of_ae (μ.ae_tendsto_average_ball hg.locallyIntegrable 0),
    ae_restrict_mem hK.measurableSet] with x hx hxK
  have h := hx (fun _ => x) id tendsto_id (.of_forall fun _ => by simp)
  rw [indicator_of_mem (self_subset_cthickening K hxK)] at h
  refine h.congr' ?_
  -- The balls of radius less than `δ` about `x ∈ K` lie in `L`.
  filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
  refine setAverage_congr_fun measurableSet_ball (.of_forall fun z hz => indicator_of_mem ?_ f)
  exact closedBall_subset_cthickening hxK δ
    (closedBall_subset_closedBall hr.2.le (ball_subset_closedBall hz))

end MeasureTheory.Measure
