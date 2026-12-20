/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import TauCeti.Analysis.InnerProductSpace.Harmonic.SemicontinuousSubharmonic
import TauCeti.Analysis.InnerProductSpace.Harmonic.MeanValue.Mollification
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.HaarToSphere.Complex
import TauCeti.Topology.Instances.EReal

/-!
# Local integrability and ball means of upper semicontinuous subharmonic functions

Let `E` be a finite-dimensional real inner product space with its volume measure, `U ⊆ E` open,
and `u : E → EReal` subharmonic on `U` in the sense of `TauCeti.ESubharmonicOn` (upper
semicontinuous, never `⊤`, with the sub-mean-value inequality on spheres). Then:

* `TauCeti.ESubharmonicOn.locallyIntegrableOn`: the real part of `u` is locally integrable on `U`;
* `TauCeti.ESubharmonicOn.le_setAverage_toReal`: `u x` is at most the Lebesgue average of `u` over
  every ball `B(x, r)` whose closure lies in `U` (this one needs no hypothesis on `U`), and
  `TauCeti.ESubharmonicOn.ae_toReal_le_setAverage_toReal` is the resulting sub-mean-value property
  of the real part of `u` almost everywhere;
* `TauCeti.ESubharmonicOn.setAverage_toReal_le_setAverage_toReal` and
  `TauCeti.ESubharmonicOn.monotoneOn_setAverage_toReal`: these averages are nondecreasing in the
  radius.

Suppose moreover that `u` is finite somewhere on each connected component of `U`; on a
preconnected `U` this says that `u` is not identically `⊥`. Then:

* `TauCeti.ESubharmonicOn.ae_ne_bot`: the set `{u = ⊥}` is null in `U`. Without this hypothesis,
  `TauCeti.ESubharmonicOn.ae_ne_bot_of_exists_ne_bot` says the same of the union of the components
  where `u` is finite somewhere.

At a single point `x`, only the connected component of `x` in `U` matters: if `u` is finite
somewhere on it, then

* `TauCeti.ESubharmonicOn.erealIntegral_ball_eq_setIntegral_toReal`: the extended-real integral of
  `u` over a ball `B(x, r)` whose closure lies in `U` is the Lebesgue integral of its real part, so
  in particular it is finite;
* `TauCeti.ESubharmonicOn.tendsto_setAverage_toReal`: the ball averages tend to `u x` as the radius
  tends to `0`, also when `u x = ⊥`.
* `TauCeti.ESubharmonicOn.erealIntegral_toSphere_ne_bot`: the extended-real integral of `u` over a
  sphere `S(x, R)` whose closed ball lies in `U` is not `⊥`, and
  `TauCeti.ESubharmonicOn.erealIntegral_toSphere_eq_integral_toReal`,
  `TauCeti.ESubharmonicOn.ae_ne_bot_toSphere` and
  `TauCeti.ESubharmonicOn.integrable_toReal_toSphere`: so `u` is finite almost everywhere on the
  sphere, its real part is integrable there, and the sphere integral is the Lebesgue integral of
  that real part. This is what makes the Poisson integral of the values of `u` on a sphere
  meaningful.
* `TauCeti.ESubharmonicOn.ae_ne_bot_circleMap`, `TauCeti.ESubharmonicOn.circleIntegrable_toReal`:
  on a circle of `ℂ` whose closed disc lies in `U`, `u` is finite almost everywhere along the
  parametrization `θ ↦ circleMap c R θ`, and its real part is circle integrable. These come from
  the sphere statements through the identification of the surface measure of the unit circle with
  arc length (`TauCeti.erealIntegral_toSphere_eq_erealIntegral_circleMap`).

The sphere statements follow from those on the ball by integration in polar coordinates: the
sphere integrals are nondecreasing in the radius
(`TauCeti.ESubharmonicOn.erealIntegral_toSphere_le_erealIntegral_toSphere`), so if the one over
`S(x, R)` were `⊥`, so would be those over every smaller sphere about `x`, and the negative part of
`u` would have infinite integral over the ball `B(x, R)`.

All of the ball statements come from the superharmonic function `-u`
(`TauCeti.ESubharmonicOn.isSuperharmonicOn_neg`), applied on each connected component of `U`
where `u` is finite somewhere; on the other components `u` is `⊥` and its real part vanishes.
Local integrability, finiteness almost everywhere and the limit of the ball means are those of
`TauCeti.IsSuperharmonicOn`, and the monotonicity of the means is that of functions with the
sub-mean-value property almost everywhere
(`TauCeti.setAverage_ball_le_setAverage_ball_of_ae_le_setAverage_ball`), which applies to the real
part of `u`.

The hypotheses on the components cannot be dropped: the function equal to `0` on one ball and to
`⊥` on a disjoint one is subharmonic on their union, not `⊥` everywhere, and not finite almost
everywhere
(`TauCeti.Examples.DisjointBalls.eSubharmonicOn_and_ne_bot_and_not_ae_ne_bot_indicator_ball`);
at the centre of the second ball its ball integrals are `⊥` and its ball averages are `0`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter I, §4, Theorem 4.17 (local
  integrability) and Theorem 4.18 (monotone means).
-/

public section

namespace TauCeti

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {u : E → EReal} {U : Set E} {x : E} {r R : ℝ}

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- If `u` is finite somewhere on the connected component `C` of `x` in `U`, then it is finite
somewhere on the connected component in `C` of each point of `C`, which is `C` itself. -/
private theorem exists_ne_bot_connectedComponentIn_connectedComponentIn
    (h : ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) :
    ∀ z ∈ connectedComponentIn U x,
      ∃ y ∈ connectedComponentIn (connectedComponentIn U x) z, u y ≠ ⊥ := fun z hz ↦ by
  rwa [isPreconnected_connectedComponentIn.connectedComponentIn hz]

/-- Local integrability under the hypothesis that `u` is finite somewhere on each connected
component of `U`. -/
private theorem ESubharmonicOn.locallyIntegrableOn_of_exists_ne_bot (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) :
    LocallyIntegrableOn (fun y ↦ (u y).toReal) U := by
  have h := ((hu.isSuperharmonicOn_neg hfin).locallyIntegrableOn hU).neg
  simp only [Pi.neg_apply, EReal.toReal_neg_eq] at h
  convert h using 2
  simp

/-- **Local integrability.** A subharmonic function on an open set `U` has locally integrable real
part on `U`. On a connected component of `U` where `u` is finite somewhere this is
`TauCeti.IsSuperharmonicOn.locallyIntegrableOn` for `-u`; on the others the real part of `u`
vanishes. -/
theorem ESubharmonicOn.locallyIntegrableOn (hu : ESubharmonicOn u U) (hU : IsOpen U) :
    LocallyIntegrableOn (fun y ↦ (u y).toReal) U := by
  intro x hx
  set C := connectedComponentIn U x
  have hCo : IsOpen C := hU.connectedComponentIn
  refine IntegrableAtFilter.filter_mono nhdsWithin_le_nhds ?_
  rw [← hCo.nhdsWithin_eq (mem_connectedComponentIn hx)]
  by_cases hC : ∃ y ∈ C, u y ≠ ⊥
  · exact (hu.mono (connectedComponentIn_subset U x)).locallyIntegrableOn_of_exists_ne_bot hCo
      (exists_ne_bot_connectedComponentIn_connectedComponentIn hC) x
      (mem_connectedComponentIn hx)
  · push Not at hC
    exact ⟨C, self_mem_nhdsWithin, integrableOn_zero.congr_fun
      (fun y hy ↦ by simp [hC y hy]) hCo.measurableSet⟩

/-- **Finiteness almost everywhere, componentwise.** A subharmonic function on an open set `U` is
finite at almost every point of `U` whose connected component in `U` contains a point where it is
finite. -/
theorem ESubharmonicOn.ae_ne_bot_of_exists_ne_bot (hu : ESubharmonicOn u U) (hU : IsOpen U) :
    ∀ᵐ y ∂(volume : Measure E).restrict U, (∃ z ∈ connectedComponentIn U y, u z ≠ ⊥) → u y ≠ ⊥ := by
  -- The exceptional set is locally contained in the set where `u = ⊥` on a connected component
  -- of `U` where `u` is finite somewhere, which is null since `-u` is superharmonic there.
  set B := {x ∈ U | u x = ⊥ ∧ ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥}
  have hB : (volume : Measure E) B = 0 := by
    refine measure_null_of_locally_null B fun x hx ↦ ⟨B ∩ connectedComponentIn U x,
      inter_mem_nhdsWithin _ (hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx.1)),
      ?_⟩
    have h := (ae_restrict_iff' hU.connectedComponentIn.measurableSet).1
      (((hu.mono (connectedComponentIn_subset U x)).isSuperharmonicOn_neg
        (exists_ne_bot_connectedComponentIn_connectedComponentIn hx.2.2)).ae_ne_top
          hU.connectedComponentIn)
    refine measure_mono_null (fun y hy ↦ ?_) (ae_iff.1 h)
    simpa [EReal.neg_eq_top_iff] using ⟨hy.2, hy.1.2.1⟩
  filter_upwards [ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hB),
    ae_restrict_mem hU.measurableSet] with y hy hyU hfin hbot
  exact hy ⟨hyU, hbot, hfin⟩

/-- **Finiteness almost everywhere.** A subharmonic function on an open set `U`, finite somewhere
on each connected component of `U`, is finite at almost every point of `U`. -/
theorem ESubharmonicOn.ae_ne_bot (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∀ x ∈ U, ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) :
    ∀ᵐ y ∂(volume : Measure E).restrict U, u y ≠ ⊥ := by
  filter_upwards [hu.ae_ne_bot_of_exists_ne_bot hU, ae_restrict_mem hU.measurableSet] with y hy hyU
  exact hy (hfin y hyU)

/-- On a ball `B(x, r)` whose closure lies in `U`, the extended-real integral of a subharmonic
function, finite somewhere on the connected component of `x` in `U`, is the Lebesgue integral of
its real part. In particular it is finite. -/
theorem ESubharmonicOn.erealIntegral_ball_eq_setIntegral_toReal (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hfin : ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥)
    (hxr : closedBall x r ⊆ U) :
    erealIntegral ((volume : Measure E).restrict (ball x r)) u =
      ((∫ y in ball x r, (u y).toReal : ℝ) : EReal) := by
  have hint : IntegrableOn (fun y ↦ (u y).toReal) (ball x r) :=
    ((hu.locallyIntegrableOn hU).integrableOn_compact_subset hxr
      (isCompact_closedBall x r)).mono_set ball_subset_closedBall
  -- A nonempty ball lies in the connected component of its centre, where `u` is almost
  -- everywhere not `⊥`.
  have hbot : ∀ᵐ y ∂(volume : Measure E).restrict (ball x r), u y ≠ ⊥ := by
    rcases le_or_gt r 0 with hr | hr
    · simp [ball_eq_empty.2 hr]
    exact ae_restrict_of_ae_restrict_of_subset
      ((convex_ball x r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr)
        (ball_subset_closedBall.trans hxr))
      ((hu.mono (connectedComponentIn_subset U x)).ae_ne_bot hU.connectedComponentIn
        (exists_ne_bot_connectedComponentIn_connectedComponentIn hfin))
  -- On the ball, `u` is never `⊤` and almost everywhere not `⊥`, so it is the coercion of its
  -- real part almost everywhere.
  have hae : u =ᵐ[(volume : Measure E).restrict (ball x r)] fun y ↦ ((u y).toReal : EReal) := by
    filter_upwards [hbot, ae_restrict_mem measurableSet_ball] with y hy hyB
    exact (EReal.coe_toReal (hu.ne_top y (hxr (ball_subset_closedBall hyB))) hy).symm
  rw [erealIntegral_congr_ae hae, erealIntegral_coe hint]

/-- **The sub-mean-value inequality for Lebesgue averages.** If `u` is subharmonic on `U`, then
`u x` is at most the average of the real part of `u` over every ball `B(x, r)` whose closure lies
in `U`. -/
theorem ESubharmonicOn.le_setAverage_toReal (hu : ESubharmonicOn u U) (hr : 0 < r)
    (hxr : closedBall x r ⊆ U) :
    u x ≤ ((⨍ y in ball x r, (u y).toReal : ℝ) : EReal) := by
  rcases eq_or_ne (u x) ⊥ with hx | hx
  · simp [hx]
  -- The ball mean of `-u` is at most `-u x ≠ ⊤`, so it is the Lebesgue average of `-u`.
  have h := hu.ballMean_neg_le hr hxr
  rw [LowerSemicontinuousOn.ballMean_eq_setAverage_toReal
    (hu.upperSemicontinuousOn.ereal_neg.mono hxr)
    (fun y hy ↦ by simpa [EReal.neg_eq_bot_iff] using hu.ne_top y (hxr hy))
    (ne_top_of_le_ne_top (by simpa [EReal.neg_eq_top_iff] using hx) h)] at h
  simp only [Pi.neg_apply, EReal.toReal_neg_eq, setAverage_eq, integral_neg, smul_neg,
    EReal.coe_neg, EReal.neg_le_neg_iff] at h
  rwa [setAverage_eq]

/-- **The sub-mean-value property of the real part.** If `u` is subharmonic on the open set `U`,
then at almost every `x ∈ U` the real part of `u` is at most its average over every ball
`B(x, r)` whose closure lies in `U`. This is the hypothesis under which
`TauCeti.exists_regular_forall_integral_laplacian_smul_eq` makes the distributional Laplacian a
measure. -/
theorem ESubharmonicOn.ae_toReal_le_setAverage_toReal (hu : ESubharmonicOn u U) (hU : IsOpen U) :
    ∀ᵐ x ∂(volume : Measure E), x ∈ U → ∀ r, 0 < r → closedBall x r ⊆ U →
      (u x).toReal ≤ ⨍ y in ball x r, (u y).toReal := by
  -- The only possible exceptions are the points where `u = ⊥` on a connected component of `U`
  -- where `u` is finite somewhere, and these form a null set.
  filter_upwards [(ae_restrict_iff' hU.measurableSet).1 (hu.ae_ne_bot_of_exists_ne_bot hU)]
    with x hx hxU r hr hxr
  rcases eq_or_ne (u x) ⊥ with hbot | hbot
  · -- Here `u` is `⊥` on the whole connected component of `x`, which contains the ball.
    have hC : ∀ y ∈ connectedComponentIn U x, u y = ⊥ := by
      by_contra! h
      exact hx hxU h hbot
    have hsub : ball x r ⊆ connectedComponentIn U x :=
      (convex_ball x r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr)
        (ball_subset_closedBall.trans hxr)
    rw [hbot, setAverage_eq, setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      simp [hC y (hsub hy)], smul_zero, EReal.toReal_bot]
  · rw [← EReal.coe_le_coe_iff, EReal.coe_toReal (hu.ne_top x hxU) hbot]
    exact hu.le_setAverage_toReal hr hxr

/-- **Monotonicity of the ball means.** If `u` is subharmonic on the open set `U`, then for
`0 < r ≤ R` with `closedBall x R ⊆ U` the average of the real part of `u` over `B(x, r)` is at
most its average over `B(x, R)`. -/
theorem ESubharmonicOn.setAverage_toReal_le_setAverage_toReal (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hr : 0 < r) (hrR : r ≤ R) (hR : closedBall x R ⊆ U) :
    ⨍ y in ball x r, (u y).toReal ≤ ⨍ y in ball x R, (u y).toReal :=
  setAverage_ball_le_setAverage_ball_of_ae_le_setAverage_ball hU (hu.locallyIntegrableOn hU)
    (hu.ae_toReal_le_setAverage_toReal hU) hr hrR hR

/-- **Monotonicity of the ball means**, as `MonotoneOn`: if `closedBall x R ⊆ U`, the average of
the real part of `u` over `B(x, r)` is a nondecreasing function of `r ∈ (0, R]`. -/
theorem ESubharmonicOn.monotoneOn_setAverage_toReal (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hR : closedBall x R ⊆ U) :
    MonotoneOn (fun r ↦ ⨍ y in ball x r, (u y).toReal) (Ioc 0 R) :=
  fun _ hr _ hs hrs ↦ hu.setAverage_toReal_le_setAverage_toReal hU hr.1 hrs
    ((closedBall_subset_closedBall hs.2).trans hR)

/-- **The ball means tend to the value at the centre.** If `u` is subharmonic on the open set `U`
and finite somewhere on the connected component of `x` in `U` (which forces `x ∈ U`), then the
averages of the real part of `u` over `B(x, r)` tend to `u x` as `r → 0⁺`, also when `u x = ⊥`. -/
theorem ESubharmonicOn.tendsto_setAverage_toReal (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) :
    Tendsto (fun r ↦ ((⨍ y in ball x r, (u y).toReal : ℝ) : EReal)) (𝓝[>] 0) (𝓝 (u x)) := by
  -- Work on the connected component of `x` in `U`, which is open and contains `x`.
  have hx : x ∈ U := connectedComponentIn_nonempty_iff.1 (hfin.imp fun _ h ↦ h.1)
  have hC : connectedComponentIn U x ∈ 𝓝 x :=
    hU.connectedComponentIn.mem_nhds (mem_connectedComponentIn hx)
  have hs := (hu.mono (connectedComponentIn_subset U x)).isSuperharmonicOn_neg
    (exists_ne_bot_connectedComponentIn_connectedComponentIn hfin)
  have h := (continuous_neg.tendsto _).comp (hs.tendsto_ballMean hC)
  rw [Pi.neg_apply, neg_neg] at h
  refine h.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (eventually_closedBall_subset hC)] with s hsub
  rw [Function.comp_apply, hs.ballMean_eq_setAverage_toReal hU.connectedComponentIn hsub]
  simp [EReal.toReal_neg_eq, setAverage_eq]

/-! ### Integrability on spheres -/

/-- On the unit sphere, `θ ↦ u (x + R • θ)` is upper semicontinuous when `closedBall x R ⊆ U`. -/
private theorem ESubharmonicOn.upperSemicontinuous_comp_sphere (hu : ESubharmonicOn u U)
    (hR : 0 ≤ R) (hxR : closedBall x R ⊆ U) :
    UpperSemicontinuous fun θ : sphere (0 : E) 1 ↦ u (x + R • (θ : E)) :=
  upperSemicontinuousOn_univ_iff.1 ((hu.upperSemicontinuousOn.mono hxR).comp (by fun_prop)
    fun θ _ ↦ by simp [norm_smul, abs_of_nonneg hR])

/-- The integral of a subharmonic function over a sphere `S(x, R)` whose closed ball lies in `U` is
not `⊤`, since the function is bounded above on the closed ball. -/
private theorem ESubharmonicOn.erealIntegral_toSphere_ne_top (hu : ESubharmonicOn u U)
    (hR : 0 ≤ R) (hxR : closedBall x R ⊆ U) :
    erealIntegral (volume : Measure E).toSphere (fun θ ↦ u (x + R • (θ : E))) ≠ ⊤ := by
  obtain ⟨M, hM⟩ := (hu.upperSemicontinuousOn.mono hxR).exists_forall_le_coe
    (isCompact_closedBall x R) fun y hy ↦ hu.ne_top y (hxR hy)
  refine ne_top_of_le_ne_top ?_ (erealIntegral_mono (μ := (volume : Measure E).toSphere)
    fun θ ↦ hM _ (by simp [norm_smul, abs_of_nonneg hR]))
  rw [erealIntegral_const, ← EReal.coe_mul]
  exact EReal.coe_ne_top _

/-- **The sphere integrals are not `-∞`.** Let `u` be subharmonic on the open set `U` and finite
somewhere on the connected component of `x` in `U`. Then on every sphere `S(x, R)`, `0 < R`, whose
closed ball lies in `U`, the extended-real integral of `u` is not `⊥`: the negative part of `u` has
finite integral on the sphere. -/
theorem ESubharmonicOn.erealIntegral_toSphere_ne_bot (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) (hR : 0 < R)
    (hxR : closedBall x R ⊆ U) :
    erealIntegral (volume : Measure E).toSphere (fun θ ↦ u (x + R • (θ : E))) ≠ ⊥ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · simp [Measure.eq_zero_of_isEmpty]
  intro hbot
  -- The negative part of `u` has finite integral over the ball `B(x, R)`.
  have hball : ∫⁻ y in ball x R, (-u y).toENNReal ≠ ∞ := by
    rw [Ne, ← erealIntegral_eq_bot_iff, hu.erealIntegral_ball_eq_setIntegral_toReal hU hfin hxR]
    exact EReal.coe_ne_bot _
  -- The sphere integrals are nondecreasing in the radius, so the negative part of `u` also has
  -- infinite integral on every smaller sphere about `x`.
  have hr (r : ℝ) (hr : r ∈ Ioo 0 R) :
      ∫⁻ θ, (-u (x + r • (θ : E))).toENNReal ∂(volume : Measure E).toSphere = ∞ :=
    erealIntegral_eq_bot_iff.1 (le_bot_iff.1 (hbot ▸
      hu.erealIntegral_toSphere_le_erealIntegral_toSphere hr.1.le hr.2.le hxR))
  -- A measurable function equal to the negative part of `u` on the closed ball.
  classical
  let g : E → ℝ≥0∞ := fun y ↦ ((closedBall x R).piecewise (-u) ⊤ y).toENNReal
  have hg : Measurable g :=
    ((hu.upperSemicontinuousOn.mono hxR).ereal_neg.lowerSemicontinuous_piecewise_top
      isClosed_closedBall).measurable.ereal_toENNReal
  have hgK {y : E} (hy : y ∈ closedBall x R) : g y = (-u y).toENNReal := by
    simp [g, piecewise_eq_of_mem _ _ _ hy]
  have hf : Measurable ((ball x R).indicator g) := hg.indicator measurableSet_ball
  -- In polar coordinates about `x`, the integral over the ball is infinite.
  refine hball (eq_top_iff.2 ?_)
  rw [← lintegral_indicator measurableSet_ball,
    indicator_congr fun y hy ↦ (hgK (ball_subset_closedBall hy)).symm,
    ← lintegral_add_left_eq_self _ x,
    lintegral_eq_lintegral_toSphere_lintegral_Ioi (f := fun y ↦ (ball x R).indicator g (x + y))
      (hf.comp (measurable_const_add x))]
  calc ⊤ = ∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
        ∫⁻ θ, (-u (x + r • (θ : E))).toENNReal ∂(volume : Measure E).toSphere := by
        rw [setLIntegral_congr_fun measurableSet_Ioo fun r hr' ↦ by
          rw [hr r hr', ENNReal.mul_top (ENNReal.ofReal_pos.2 (pow_pos hr'.1 _)).ne'],
          setLIntegral_const, Real.volume_Ioo, ENNReal.top_mul (by simpa using hR)]
    _ = ∫⁻ r in Ioo 0 R, ∫⁻ θ, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          (ball x R).indicator g (x + r • (θ : E)) ∂(volume : Measure E).toSphere := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr' ↦ ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun θ ↦ ?_
        have hmem : x + r • (θ : E) ∈ ball x R := by
          simpa [norm_smul, abs_of_pos hr'.1] using hr'.2
        rw [indicator_of_mem hmem, hgK (ball_subset_closedBall hmem)]
    _ = ∫⁻ θ, (∫⁻ r in Ioo 0 R, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
          (ball x R).indicator g (x + r • (θ : E))) ∂(volume : Measure E).toSphere :=
        (lintegral_lintegral_swap (by fun_prop)).symm
    _ ≤ _ := lintegral_mono fun θ ↦ lintegral_mono_set Ioo_subset_Ioi_self

/-- **Sphere integrals of subharmonic functions are Lebesgue integrals.** Let `u` be subharmonic
on the open set `U` and finite somewhere on the connected component of `x` in `U`. On every sphere
`S(x, R)`, `0 < R`, whose closed ball lies in `U`, the extended-real integral of `u` is the Lebesgue
integral of its real part; in particular it is finite. -/
theorem ESubharmonicOn.erealIntegral_toSphere_eq_integral_toReal (hu : ESubharmonicOn u U)
    (hU : IsOpen U) (hfin : ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) (hR : 0 < R)
    (hxR : closedBall x R ⊆ U) :
    erealIntegral (volume : Measure E).toSphere (fun θ ↦ u (x + R • (θ : E))) =
      ((∫ θ, (u (x + R • (θ : E))).toReal ∂(volume : Measure E).toSphere : ℝ) : EReal) :=
  erealIntegral_eq_integral_toReal
    (hu.upperSemicontinuous_comp_sphere hR.le hxR).measurable.aemeasurable
    (hu.erealIntegral_toSphere_ne_bot hU hfin hR hxR) (hu.erealIntegral_toSphere_ne_top hR.le hxR)

/-- **A subharmonic function is finite almost everywhere on spheres.** Let `u` be subharmonic on
the open set `U` and finite somewhere on the connected component of `x` in `U`. On every sphere
`S(x, R)`, `0 < R`, whose closed ball lies in `U`, `u` is almost everywhere not `⊥`. -/
theorem ESubharmonicOn.ae_ne_bot_toSphere (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) (hR : 0 < R)
    (hxR : closedBall x R ⊆ U) :
    ∀ᵐ θ : sphere (0 : E) 1 ∂(volume : Measure E).toSphere, u (x + R • (θ : E)) ≠ ⊥ :=
  ae_ne_bot_of_erealIntegral_ne_bot
    (hu.upperSemicontinuous_comp_sphere hR.le hxR).measurable.aemeasurable
    (hu.erealIntegral_toSphere_ne_bot hU hfin hR hxR)

/-- **A subharmonic function is integrable on spheres.** Let `u` be subharmonic on the open set
`U` and finite somewhere on the connected component of `x` in `U`. On every sphere `S(x, R)`,
`0 < R`, whose closed ball lies in `U`, the real part of `u` is integrable for the surface
measure. -/
theorem ESubharmonicOn.integrable_toReal_toSphere (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∃ y ∈ connectedComponentIn U x, u y ≠ ⊥) (hR : 0 < R)
    (hxR : closedBall x R ⊆ U) :
    Integrable (fun θ : sphere (0 : E) 1 ↦ (u (x + R • (θ : E))).toReal)
      (volume : Measure E).toSphere :=
  integrable_toReal_of_erealIntegral_ne_bot_of_ne_top
    (hu.upperSemicontinuous_comp_sphere hR.le hxR).measurable.aemeasurable
    (hu.erealIntegral_toSphere_ne_bot hU hfin hR hxR) (hu.erealIntegral_toSphere_ne_top hR.le hxR)


/-! ### Integrability on circles of `ℂ` -/

section Circle

open Real

variable {u : ℂ → EReal} {U : Set ℂ} {c : ℂ}

/-- On the circle of radius `R > 0` about `c`, `θ ↦ u (circleMap c R θ)` is upper semicontinuous
when `closedBall c R ⊆ U`, hence measurable. -/
private theorem ESubharmonicOn.measurable_comp_circleMap (hu : ESubharmonicOn u U) (hR : 0 < R)
    (hcR : closedBall c R ⊆ U) : Measurable fun θ ↦ u (circleMap c R θ) :=
  (upperSemicontinuousOn_univ_iff.1 ((hu.upperSemicontinuousOn.mono hcR).comp
    (continuous_circleMap c R).continuousOn fun θ _ ↦
      sphere_subset_closedBall (circleMap_mem_sphere c hR.le θ))).measurable

/-- Along the parametrization `θ ↦ circleMap c R θ` of the circle over one period, the
extended-real integral of a subharmonic function is the integral of its real part over the unit
sphere; in particular it is finite. -/
private theorem ESubharmonicOn.erealIntegral_circleMap_eq (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∃ y ∈ connectedComponentIn U c, u y ≠ ⊥) (hR : 0 < R) (hcR : closedBall c R ⊆ U) :
    erealIntegral (volume.restrict (Ioc 0 (2 * π))) (fun θ ↦ u (circleMap c R θ)) =
      ((∫ θ, (u (c + R • (θ : ℂ))).toReal ∂(volume : Measure ℂ).toSphere : ℝ) : EReal) := by
  rw [← hu.erealIntegral_toSphere_eq_integral_toReal hU hfin hR hcR,
    erealIntegral_toSphere_eq_erealIntegral_circleMap fun z ↦ u (c + R • z)]
  simp [circleMap, Complex.real_smul]

/-- **A subharmonic function is finite almost everywhere on circles.** Let `u` be subharmonic on
an open `U ⊆ ℂ` and finite somewhere on the connected component of `c` in `U`. Then on every
circle of radius `R > 0` about `c` whose closed disc lies in `U`, `u (circleMap c R θ)` is not `⊥`
for almost every `θ ∈ (0, 2π]`. -/
theorem ESubharmonicOn.ae_ne_bot_circleMap (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∃ y ∈ connectedComponentIn U c, u y ≠ ⊥) (hR : 0 < R) (hcR : closedBall c R ⊆ U) :
    ∀ᵐ θ ∂volume.restrict (Ioc 0 (2 * π)), u (circleMap c R θ) ≠ ⊥ :=
  ae_ne_bot_of_erealIntegral_ne_bot (hu.measurable_comp_circleMap hR hcR).aemeasurable
    (hu.erealIntegral_circleMap_eq hU hfin hR hcR ▸ EReal.coe_ne_bot _)

/-- **A subharmonic function is integrable on circles.** Let `u` be subharmonic on an open
`U ⊆ ℂ` and finite somewhere on the connected component of `c` in `U`. Then on every circle of
radius `R > 0` about `c` whose closed disc lies in `U`, the real part of `u` is circle
integrable. -/
theorem ESubharmonicOn.circleIntegrable_toReal (hu : ESubharmonicOn u U) (hU : IsOpen U)
    (hfin : ∃ y ∈ connectedComponentIn U c, u y ≠ ⊥) (hR : 0 < R) (hcR : closedBall c R ⊆ U) :
    CircleIntegrable (fun z ↦ (u z).toReal) c R := by
  have h := hu.erealIntegral_circleMap_eq hU hfin hR hcR
  rw [circleIntegrable_def, intervalIntegrable_iff_integrableOn_Ioc_of_le two_pi_pos.le]
  exact integrable_toReal_of_erealIntegral_ne_bot_of_ne_top
    (hu.measurable_comp_circleMap hR hcR).aemeasurable (h ▸ EReal.coe_ne_bot _)
    (h ▸ EReal.coe_ne_top _)

end Circle

end TauCeti
