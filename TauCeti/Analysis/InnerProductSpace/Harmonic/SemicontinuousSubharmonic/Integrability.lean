/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Mollification

/-!
# Local integrability and ball means of upper semicontinuous subharmonic functions

Let `E` be a finite-dimensional real inner product space with its volume measure, `U ⊆ E` open,
and `u : E → EReal` subharmonic on `U` in the sense of `TauCeti.ESubharmonicOn` (upper
semicontinuous, never `⊤`, with the sub-mean-value inequality on spheres). Suppose that `u` is
finite somewhere on each connected component of `U`; on a preconnected `U` this says that `u` is
not identically `⊥`. Then:

* `TauCeti.ESubharmonicOn.locallyIntegrableOn`: the real part of `u` is locally integrable on `U`;
* `TauCeti.ESubharmonicOn.ae_ne_bot`: the set `{u = ⊥}` is null in `U`;
* `TauCeti.ESubharmonicOn.erealIntegral_ball_eq_setIntegral_toReal`: the extended-real integral of
  `u` over a ball `B(x, r)` whose closure lies in `U` is the Lebesgue integral of its real part, so
  in particular it is finite;
* `TauCeti.ESubharmonicOn.le_setAverage_toReal`: `u x` is at most the Lebesgue average of `u` over
  every such ball (this one needs no hypothesis on the components), and
  `TauCeti.ESubharmonicOn.ae_toReal_le_setAverage_toReal` is the resulting sub-mean-value property
  of the real part of `u` almost everywhere;
* `TauCeti.ESubharmonicOn.setAverage_toReal_le_setAverage_toReal` and
  `TauCeti.ESubharmonicOn.monotoneOn_setAverage_toReal`: these averages are nondecreasing in the
  radius;
* `TauCeti.ESubharmonicOn.tendsto_setAverage_toReal`: they tend to `u x` as the radius tends to `0`,
  also when `u x = ⊥`.

All of these come from the superharmonic function `-u`
(`TauCeti.ESubharmonicOn.isSuperharmonicOn_neg`): local integrability, finiteness almost
everywhere and the limit of the ball means are those of `TauCeti.IsSuperharmonicOn`, and the
monotonicity of the means is that of functions with the sub-mean-value property almost everywhere
(`TauCeti.setAverage_ball_le_setAverage_ball_of_ae_le_setAverage_ball`), which applies to the real
part of `u` once `u` is known to be finite almost everywhere.

The hypothesis on the components cannot be dropped: the function equal to `0` on one ball and to
`⊥` on a disjoint one is subharmonic on their union, not `⊥` everywhere, and not finite almost
everywhere
(`TauCeti.Examples.DisjointBalls.eSubharmonicOn_and_ne_bot_and_not_ae_ne_bot_indicator_ball`).

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Theorem 4.17 (local
  integrability) and Theorem 4.18 (monotone means).
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → EReal} {U : Set E} {x : E} {r R : ℝ}

/-- **Local integrability.** A subharmonic function on an open set `U`, finite somewhere on each
connected component of `U`, has locally integrable real part on `U`. -/
theorem ESubharmonicOn.locallyIntegrableOn (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) :
    LocallyIntegrableOn (fun y ↦ (u y).toReal) U := by
  have h := ((hu.isSuperharmonicOn_neg hfin).locallyIntegrableOn hU).neg
  simp only [Pi.neg_apply, EReal.toReal_neg_eq] at h
  convert h using 2
  simp

/-- **Finiteness almost everywhere.** A subharmonic function on an open set `U`, finite somewhere
on each connected component of `U`, is finite at almost every point of `U`. -/
theorem ESubharmonicOn.ae_ne_bot (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) :
    ∀ᵐ y ∂(volume : Measure E).restrict U, u y ≠ ⊥ := by
  filter_upwards [(hu.isSuperharmonicOn_neg hfin).ae_ne_top hU] with y hy
  simpa [EReal.neg_eq_top_iff] using hy

/-- On a ball whose closure lies in `U`, the extended-real integral of a subharmonic function,
finite somewhere on each connected component of `U`, is the Lebesgue integral of its real part.
In particular it is finite. -/
theorem ESubharmonicOn.erealIntegral_ball_eq_setIntegral_toReal (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥)
    (hxr : closedBall x r ⊆ U) :
    erealIntegral ((volume : Measure E).restrict (ball x r)) u =
      ((∫ y in ball x r, (u y).toReal : ℝ) : EReal) := by
  have hint : IntegrableOn (fun y ↦ (u y).toReal) (ball x r) :=
    ((hu.locallyIntegrableOn hU hfin).integrableOn_compact_subset hxr
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  -- On the ball, `u` is never `⊤` and almost everywhere not `⊥`, so it is the coercion of its
  -- real part almost everywhere.
  have hae : u =ᵐ[(volume : Measure E).restrict (ball x r)] fun y ↦ ((u y).toReal : EReal) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (ball_subset_closedBall.trans hxr)
      (hu.ae_ne_bot hU hfin), ae_restrict_mem measurableSet_ball] with y hy hyB
    exact (EReal.coe_toReal (hu.ne_top y (hxr (ball_subset_closedBall hyB))) hy).symm
  rw [erealIntegral_congr_ae hae, erealIntegral_coe hint]

/-- **The sub-mean-value inequality for Lebesgue averages.** If `u` is subharmonic on the open set
`U`, then `u x` is at most the average of the real part of `u` over every ball `B(x, r)` whose
closure lies in `U`. -/
theorem ESubharmonicOn.le_setAverage_toReal (hu : ESubharmonicOn u U) (hU : IsOpen U) (hr : 0 < r)
    (hxr : closedBall x r ⊆ U) :
    u x ≤ ((⨍ y in ball x r, (u y).toReal : ℝ) : EReal) := by
  -- Work on the connected component `C` of `x` in `U`, which contains the closed ball.
  set C := connectedComponentIn U x
  have hxC : x ∈ C := mem_connectedComponentIn (hxr (mem_closedBall_self hr.le))
  have hxrC : closedBall x r ⊆ C :=
    (convex_closedBall x r).isPreconnected.subset_connectedComponentIn
      (mem_closedBall_self hr.le) hxr
  by_cases hC : ∃ y ∈ C, u y ≠ ⊥
  · have hfin : ∀ z ∈ C, ∃ y ∈ connectedComponentIn C z, u y ≠ ⊥ := fun z hz ↦ by
      rwa [isPreconnected_connectedComponentIn.connectedComponentIn hz]
    have h := ((hu.mono (connectedComponentIn_subset U x)).isSuperharmonicOn_neg
      hfin).setAverage_toReal_le hU.connectedComponentIn hr hxrC
    simp only [Pi.neg_apply, EReal.toReal_neg_eq, setAverage_eq, integral_neg, smul_neg,
      EReal.coe_neg, EReal.neg_le_neg_iff] at h
    rwa [setAverage_eq]
  · push Not at hC
    rw [hC x hxC]
    exact bot_le

/-- **The sub-mean-value property of the real part.** If `u` is subharmonic on the open set `U`
and finite somewhere on each connected component of `U`, then at almost every `x ∈ U` the real
part of `u` is at most its average over every ball `B(x, r)` whose closure lies in `U`. This is
the hypothesis under which `TauCeti.exists_regular_forall_integral_laplacian_smul_eq` makes the
distributional Laplacian a measure. -/
theorem ESubharmonicOn.ae_toReal_le_setAverage_toReal (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) :
    ∀ᵐ x ∂(volume : Measure E), x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U →
      (u x).toReal ≤ ⨍ y in ball x r, (u y).toReal := by
  filter_upwards [(ae_restrict_iff' hU.measurableSet).1 (hu.ae_ne_bot hU hfin)]
    with x hx hxU r hr hxr
  rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hu.ne_top x hxU) (hx hxU)]
  exact hu.le_setAverage_toReal hU hr hxr

/-- **Monotonicity of the ball means.** If `u` is subharmonic on the open set `U` and finite
somewhere on each connected component of `U`, then for `0 < r ≤ R` with `closedBall x R ⊆ U` the
average of the real part of `u` over `B(x, r)` is at most its average over `B(x, R)`. -/
theorem ESubharmonicOn.setAverage_toReal_le_setAverage_toReal (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) (hr : 0 < r)
    (hrR : r ≤ R) (hR : closedBall x R ⊆ U) :
    ⨍ y in ball x r, (u y).toReal ≤ ⨍ y in ball x R, (u y).toReal :=
  setAverage_ball_le_setAverage_ball_of_ae_le_setAverage_ball hU (hu.locallyIntegrableOn hU hfin)
    (hu.ae_toReal_le_setAverage_toReal hU hfin) hr hrR hR

/-- **Monotonicity of the ball means**, as `MonotoneOn`: if `closedBall x R ⊆ U`, the average of
the real part of `u` over `B(x, r)` is a nondecreasing function of `r ∈ (0, R]`. -/
theorem ESubharmonicOn.monotoneOn_setAverage_toReal (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) (hR : closedBall x R ⊆ U) :
    MonotoneOn (fun r ↦ ⨍ y in ball x r, (u y).toReal) (Ioc 0 R) :=
  fun _ hr _ hs hrs ↦ hu.setAverage_toReal_le_setAverage_toReal hU hfin hr.1 hrs
    ((closedBall_subset_closedBall hs.2).trans hR)

/-- **The ball means tend to the value at the centre.** If `u` is subharmonic on the open set `U`
and finite somewhere on each connected component of `U`, then at every `x ∈ U` the averages of
the real part of `u` over `B(x, r)` tend to `u x` as `r → 0⁺`, also when `u x = ⊥`. -/
theorem ESubharmonicOn.tendsto_setAverage_toReal (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) (hx : x ∈ U) :
    Tendsto (fun r ↦ ((⨍ y in ball x r, (u y).toReal : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (u x)) := by
  have hs := hu.isSuperharmonicOn_neg hfin
  have h := (continuous_neg.tendsto _).comp (hs.tendsto_ballMean (hU.mem_nhds hx))
  rw [Pi.neg_apply, neg_neg] at h
  refine h.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_closedBall_subset (hU.mem_nhds hx))]
    with s hsub
  rw [Function.comp_apply, hs.ballMean_eq_setAverage_toReal hU hsub]
  simp [EReal.toReal_neg_eq, setAverage_eq]

end TauCeti
