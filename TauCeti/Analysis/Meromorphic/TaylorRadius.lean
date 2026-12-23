/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Analysis.Complex.Taylor.Basic
import TauCeti.Analysis.Meromorphic.Identity

/-!
# The radius of convergence of a meromorphic function is the distance to its nearest pole

Let `f` be meromorphic on `ℂ` and analytic at `c`, with power series `p` at `c`. The radius of
convergence of `p` is the distance from `c` to the set of poles of `f`, that is, to the set of
points where `f` has negative order. It is infinite when there are no poles. The values of `f` at
its poles and at removable singularities play no role.

The local form concerns a function meromorphic on an open disc about `c`, possibly of infinite
radius: the power series converges on that disc if and only if `f` has no poles there. One direction
continues the sum of the series to the whole disc by the identity principle. In the other, the
meromorphic normal form of `f` is analytic on the disc, so its Taylor series converges there.

## Main results

* `HasFPowerSeriesAt.le_radius_iff_forall_meromorphicOrderAt_nonneg`: the local form.
* `HasFPowerSeriesAt.radius_eq_infEDist_poles`: the radius of convergence is
  the distance to the nearest pole.
-/

public section

open Filter Metric Topology
open scoped ENNReal

namespace HasFPowerSeriesAt

/-- A meromorphic function has no poles in a disc on which its power series at the centre
converges. -/
theorem meromorphicOrderAt_nonneg_of_le_radius {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] {f : 𝕜 → E} {p : FormalMultilinearSeries 𝕜 𝕜 E} {c z : 𝕜}
    {r : ℝ≥0∞} (hp : HasFPowerSeriesAt f p c) (hf : MeromorphicOn f (eball c r))
    (hr : r ≤ p.radius) (hz : z ∈ eball c r) : 0 ≤ meromorphicOrderAt f z := by
  have hs : HasFPowerSeriesOnBall (fun w ↦ p.sum (w - c)) p c p.radius := by
    simpa using (p.hasFPowerSeriesOnBall hp.radius_pos).comp_sub c
  have han : AnalyticOnNhd 𝕜 (fun w ↦ p.sum (w - c)) (eball c r) :=
    hs.analyticOnNhd.mono (eball_subset_eball hr)
  have hfs : f =ᶠ[𝓝 c] fun w ↦ p.sum (w - c) := by
    obtain ⟨ρ, hρ⟩ := hp
    filter_upwards [eball_mem_nhds c hρ.r_pos] with w hw
    simpa using hρ.sum (y := w - c) (by simpa [eDist_eq_eNorm_sub] using hw)
  rw [meromorphicOrderAt_congr <| hf.eventuallyEq_of_isPreconnected
    (fun w hw ↦ (han w hw).meromorphicAt) isPreconnected_eball
    (mem_eball_self (pos_of_gt (mem_eball.mp hz))) hz (hfs.filter_mono nhdsWithin_le_nhds)]
  exact (han z hz).meromorphicOrderAt_nonneg

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℂ → E} {p : FormalMultilinearSeries ℂ ℂ E} {c : ℂ}

/-- If a function meromorphic on a complex disc has no poles there, its power series at the centre
converges on the disc. -/
theorem le_radius_of_forall_meromorphicOrderAt_nonneg {r : ℝ≥0∞} (hp : HasFPowerSeriesAt f p c)
    (hf : MeromorphicOn f (eball c r)) (h : ∀ z ∈ eball c r, 0 ≤ meromorphicOrderAt f z) :
    r ≤ p.radius := by
  rcases eq_zero_or_pos r with rfl | hr
  · exact zero_le
  have hc : c ∈ eball c r := mem_eball_self hr
  have han : DifferentiableOn ℂ (toMeromorphicNFOn f (eball c r)) (eball c r) := fun z hz ↦
    ((meromorphicNFOn_toMeromorphicNFOn f _ hz).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (by simpa [hf, hz] using h z hz)).differentiableAt.differentiableWithinAt
  have hq := han.hasFPowerSeriesOnBall_eball hr
  have heq : toMeromorphicNFOn f (eball c r) =ᶠ[𝓝 c] f := by
    simpa [toMeromorphicNFAt_eq_self.mpr hp.analyticAt.meromorphicNFAt] using
      toMeromorphicNFOn_eq_toMeromorphicNFAt_on_nhds hf hc
  rw [hp.eq_formalMultilinearSeries (hq.hasFPowerSeriesAt.congr heq)]
  exact hq.r_le

/-- The power series at `c` of a function meromorphic on a complex disc about `c` converges on the
disc if and only if the function has no poles there. -/
theorem le_radius_iff_forall_meromorphicOrderAt_nonneg {r : ℝ≥0∞} (hp : HasFPowerSeriesAt f p c)
    (hf : MeromorphicOn f (eball c r)) :
    r ≤ p.radius ↔ ∀ z ∈ eball c r, 0 ≤ meromorphicOrderAt f z :=
  ⟨fun hr _ ↦ hp.meromorphicOrderAt_nonneg_of_le_radius hf hr,
    hp.le_radius_of_forall_meromorphicOrderAt_nonneg hf⟩

/-- **The radius of convergence is the distance to the nearest pole.** If `f` is meromorphic on `ℂ`
and has the power series `p` at `c`, the radius of convergence of `p` is the distance from `c` to
the set of poles of `f`; it is `∞` if `f` has no poles. -/
theorem radius_eq_infEDist_poles (hp : HasFPowerSeriesAt f p c)
    (hf : Meromorphic f) : p.radius = infEDist c {z | meromorphicOrderAt f z < 0} := by
  refine eq_of_forall_le_iff fun r ↦ ?_
  rw [hp.le_radius_iff_forall_meromorphicOrderAt_nonneg fun z _ ↦ hf z, le_infEDist]
  refine forall_congr' fun z ↦ ?_
  rw [mem_eball, Set.mem_ofPred_eq, edist_comm, ← not_le, ← not_le]
  tauto

end HasFPowerSeriesAt
