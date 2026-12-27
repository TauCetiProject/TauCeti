/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import TauCeti.Analysis.ODE.Linear
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.VectorField.Chart.Derivative
import TauCeti.Analysis.ODE.ExponentialDichotomy
import TauCeti.Analysis.ODE.ExponentialDichotomy.Hyperbolic
import TauCeti.Analysis.ODE.LyapunovPerron.Global
import TauCeti.Dynamics.Flow.Stable
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Slice
import TauCeti.Geometry.Manifold.VectorField.Chart.IntegralCurve
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.Topology.UniformSpace.UniformConvergence.Limit

/-!
# The global stable manifold of a hyperbolic zero of a vector field

Let `V` be a complete `Cⁿ` vector field on a manifold `M` without boundary, `1 ≤ n ≤ ∞`, with a zero
`p`, and let `A` be the derivative of `V` at `p` in a chart. If `A` has no purely imaginary
eigenvalue, the set of points whose trajectory converges to `p` as `t → ∞` is the image of an
injective `Cⁿ` immersion of the stable subspace of `A`
(`TauCeti.exists_isImmersion_range_eq_setOf_tendsto_flowOf`). It need not be an embedding, since a
homoclinic orbit lies in the image and accumulates at `p` in backward time. The unstable manifold is
the stable manifold of `-V`.

The flow of `V` preserves the stable set, and it restricts along the immersion to a continuous flow
of the stable subspace, all of whose trajectories converge to `0`. This is part of the statement: a
trajectory of the stable set converges to `p` in the topology of the stable subspace, and not only
in that of `M`. With a continuous function that is monotone along the trajectories of the stable set
and has a strict extremum there at `p`, it shows that the immersion is an embedding
(`Flow.isEmbedding_of_semiconj_of_antitone`).

`TauCeti.Geometry.Manifold.VectorField.HyperbolicZero.Global` covers the same set by the images of
one immersed ball under the time maps of the flow. Here a single immersion parametrizes all of it.

In a chart at `p`, the field agrees near `p` with a globally Lipschitz `Cⁿ` field `W`, whose stable
set is parametrized by the stable subspace of `A` through orbits `S v` of `W`
(`ContinuousLinearMap.exists_lipschitzWith_eventuallyEq_stableCurves`). The orbit `S v` ends in the
ball where `W` is the coordinate field of `V`, so from some time on it is the coordinate expression
of a trajectory of `V`. Following this trajectory back to time `0` gives the point `f v`. This point
does not depend on the time at which the two orbits are compared, and the time can be chosen locally
uniform in `v`, which makes `f` a `Cⁿ` map. Going the other way recovers `v` from `f v` by a
differentiable map, which makes `f` an immersion.

Since the orbits `S v` depend differentiably on `v` in the sup norm over all `t ≥ 0`, the derivative
of the time `t` flow along the stable manifold stays bounded as `t → ∞`. This is part of the
statement. For a field whose flow multiplies a differential form by a factor tending to infinity,
such as `e^t`, it shows that the form vanishes on the stable manifold.

## Main results

* `TauCeti.exists_isImmersion_range_eq_setOf_tendsto_flowOf`: the stable set of a hyperbolic zero of
  a complete vector field is an injectively immersed copy of the stable subspace.

## References

* C. Chicone, *Ordinary Differential Equations with Applications*, 2nd ed., Springer, 2006,
  Section 4.3 (the stable manifold theorem at a hyperbolic rest point).
* M. Audin, M. Damian, *Morse Theory and Floer Homology*, Universitext, Springer, 2014, §2.1 (the
  global stable manifold, swept out from a local one by the flow).
-/

public section

open Filter Function Metric Set VectorField
open scoped BoundedContinuousFunction Manifold NNReal Topology ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 1 M]
  {V : (x : M) → TangentSpace I x} {p : M}

section Model

variable (hV : ContMDiff I I.tangent 1 (fun y ↦ (V y : TangentBundle I M)))
  {W : E → E} {L : ℝ≥0} (hW : LipschitzWith L W) {r : ℝ}
  (hrt : ∀ z ∈ ball (0 : E) r, extChartAt I p p + z ∈ (extChartAt I p).target)
  (hWr : ∀ z ∈ ball (0 : E) r,
    W z = mpullback 𝓘(ℝ, E) I (extChartAt I p).symm V (extChartAt I p p + z))
include hV hrt hWr

/-- Let `W` be a globally Lipschitz field agreeing on `ball 0 r` with the coordinate field of `V`
in displacement coordinates around the chart image of `p`. An orbit of `W` staying in this ball is
carried by the inverse chart to a trajectory of `V`. -/
private theorem flowOf_extChartAt_symm_add {τ : ℝ} {z : E}
    (hz : ∀ s ∈ uIcc 0 τ, flowOfLipschitz W hW s z ∈ ball 0 r) :
    flowOf V τ ((extChartAt I p).symm (extChartAt I p p + z)) =
      (extChartAt I p).symm (extChartAt I p p + flowOfLipschitz W hW τ z) := by
  refine ((IsIntegralCurveOn.isMIntegralCurveOn_extChartAt_symm_comp (x := p)
    (y := fun s ↦ extChartAt I p p + flowOfLipschitz W hW s z) (s := uIcc 0 τ) (fun s hs ↦ ?_)
    fun s hs ↦ hrt _ (hz s hs)).mem_flowDomain_and_flowOf_eq hV (by simp)).2
  have h := (hasDerivAt_flowOfLipschitz hW z s).const_add (extChartAt I p p)
  rw [hWr _ (hz s hs)] at h
  exact h.hasDerivWithinAt

omit hrt in
/-- A trajectory of `V` which stays from time `T` on in the part of the chart where the coordinate
field of `V` is `W` is read there as an orbit of `W`. -/
private theorem extChartAt_flowOf_sub_eq (hc : IsCompleteVectorField V) {y : M} {T : ℝ}
    (hy : ∀ t, T ≤ t → flowOf V t y ∈ (extChartAt I p).source ∧
      extChartAt I p (flowOf V t y) - extChartAt I p p ∈ ball (0 : E) r) {t : ℝ} (ht : 0 ≤ t) :
    extChartAt I p (flowOf V (t + T) y) - extChartAt I p p =
      flowOfLipschitz W hW t (extChartAt I p (flowOf V T y) - extChartAt I p p) := by
  have hγ := (((hc.isMIntegralCurve_flowOf hV y).comp_add T).isMIntegralCurveOn (Ici 0)
    ).isIntegralCurveOn_extChartAt_comp (x := p) fun s hs ↦ (hy (s + T) (by simpa using hs)).1
  have h := eq_flowOfLipschitz_of_isIntegralCurveOn hW (s := Ici 0) (t := t)
    (γ := fun s ↦ extChartAt I p (flowOf V (s + T) y) - extChartAt I p p) (fun s hs ↦ ?_)
    (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)
  · simpa using h
  · have h := (hγ s hs).sub_const (extChartAt I p p)
    beta_reduce
    rw [hWr _ (hy (s + T) (by simpa using hs)).2, add_sub_cancel]
    exact h

/-- Curves `S v` which are orbits of `W` tending to `0` give points `F v` of the manifold whose
trajectories under `V` are, from the time on at which `S v` stays in the ball where `W` is the
coordinate field of `V`, the images of `S v` under the inverse chart. -/
private theorem exists_forall_flowOf_eq_extChartAt_symm (hr : 0 < r) (hc : IsCompleteVectorField V)
    {S : E → ℝ≥0 →ᵇ E} (hS : ∀ v (t : ℝ≥0), S v t = flowOfLipschitz W hW t (S v 0))
    (hS0 : ∀ v, Tendsto (S v) atTop (𝓝 0)) :
    ∃ F : E → M, ∀ v (T : ℝ≥0), (∀ t, T ≤ t → S v t ∈ ball 0 r) →
      flowOf V T (F v) = (extChartAt I p).symm (extChartAt I p p + S v T) := by
  -- Between two times after which `S v` stays in the ball, the flow of `V` follows `S v`.
  have hflow (v : E) {T t : ℝ≥0} (hT : ∀ t, T ≤ t → S v t ∈ ball 0 r) (hTt : T ≤ t) :
      flowOf V (t - T) ((extChartAt I p).symm (extChartAt I p p + S v T)) =
        (extChartAt I p).symm (extChartAt I p p + S v t) := by
    have hadd (s : ℝ≥0) : flowOfLipschitz W hW s (S v T) = S v (s + T) := by
      rw [hS v T, ← Flow.map_add, hS v (s + T), NNReal.coe_add]
    have ht : (t : ℝ) - T = ((t - T : ℝ≥0) : ℝ) := (NNReal.coe_sub hTt).symm
    rw [ht, flowOf_extChartAt_symm_add hV hW hrt hWr fun s hs ↦ ?_, hadd, tsub_add_cancel_of_le hTt]
    rw [uIcc_of_le (NNReal.coe_nonneg _)] at hs
    lift s to ℝ≥0 using hs.1
    exact hadd s ▸ hT _ le_add_self
  have hex (v : E) : ∃ T : ℝ≥0, ∀ t, T ≤ t → S v t ∈ ball 0 r :=
    eventually_atTop.1 ((hS0 v).eventually (ball_mem_nhds 0 hr))
  choose T₀ hT₀ using hex
  refine ⟨fun v ↦ flowOf V (-(T₀ v)) ((extChartAt I p).symm (extChartAt I p p + S v (T₀ v))),
    fun v T hT ↦ ?_⟩
  -- Compare `T` and `T₀ v` with their maximum.
  have h := (hflow v (hT₀ v) (le_max_left _ T)).trans (hflow v hT (le_max_right (T₀ v) T)).symm
  have h' := congrArg (flowOf V (-(((max (T₀ v) T : ℝ≥0) : ℝ) - T))) h
  rw [flowOf_flowOf hV hc, flowOf_flowOf hV hc, neg_add_cancel, flowOf_zero] at h'
  rw [flowOf_flowOf hV hc, ← h']
  congr 1
  ring

end Model

section StableSet

variable {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
  (hV : ContMDiff I I.tangent n (fun y ↦ (V y : TangentBundle I M)))
  (hc : IsCompleteVectorField V) {W : E → E} {L : ℝ≥0} (hW : LipschitzWith L W) {r : ℝ}
  (hr : 0 < r) (hrt : ∀ z ∈ ball (0 : E) r, extChartAt I p p + z ∈ (extChartAt I p).target)
  {S : E → ℝ≥0 →ᵇ E} (hS0 : ∀ v, Tendsto (S v) atTop (𝓝 0)) (hSn : ContDiff ℝ n S) {F : E → M}
  (hF : ∀ v (T : ℝ≥0), (∀ t, T ≤ t → S v t ∈ ball 0 r) →
    flowOf V T (F v) = (extChartAt I p).symm (extChartAt I p p + S v T))

include hn hV hc hr hrt hS0 hSn hF in
/-- The points `F v` depend `C^n` on `v`. -/
private theorem contMDiff_of_flowOf_eq : ContMDiff 𝓘(ℝ, E) I n F := by
  have hV1 := hV.of_le (show (1 : WithTop ℕ∞) ≤ n by exact_mod_cast hn)
  intro v
  obtain ⟨T, hT⟩ :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      (hSn.continuous.tendsto v)).exists_eventually_forall_ge_mem (hS0 v) (ball_mem_nhds 0 hr)
  have hST : ContDiffAt ℝ n (fun w ↦ S w T) v :=
    ((BoundedContinuousFunction.evalCLM ℝ T : (ℝ≥0 →ᵇ E) →L[ℝ] E).contDiff.comp hSn).contDiffAt
  have hchart : ContMDiffAt 𝓘(ℝ, E) I n (fun z ↦ (extChartAt I p).symm (extChartAt I p p + z))
      (S v T) :=
    (contMDiffOn_extChartAt_symm_add p (.id ℝ E)).contMDiffAt
      ((isOpen_setOf_extChartAt_add_mem_target p (.id ℝ E)).mem_nhds
        (hrt _ (hT.self_of_nhds T le_rfl)))
  refine (contMDiffAt_flowOf_comp hn hV (τ := fun _ : E ↦ -(T : ℝ)) contMDiffAt_const
    (hchart.comp v hST.contMDiffAt) (hc.mem_flowDomain _ _)).congr_of_eventuallyEq ?_
  filter_upwards [hT] with w hw
  rw [Function.comp_apply, ← hF w T hw, flowOf_neg_flowOf hV1 (hc.mem_flowDomain _ _)]

include hr hrt hS0 hF in
omit [I.Boundaryless] [T2Space M] [IsManifold I 1 M] in
/-- The point `F v` determines the starting point of `S v`. -/
private theorem apply_zero_eq_of_flowOf_eq
    (hS : ∀ v (t : ℝ≥0), S v t = flowOfLipschitz W hW t (S v 0)) {v w : E} (h : F v = F w) :
    S v 0 = S w 0 := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (((hS0 v).eventually (ball_mem_nhds 0 hr)).and
    ((hS0 w).eventually (ball_mem_nhds 0 hr)))
  have hvw : S v T = S w T := by
    have h' := (hF v T fun t ht ↦ (hT t ht).1).symm.trans
      ((congrArg _ h).trans (hF w T fun t ht ↦ (hT t ht).2))
    exact add_left_cancel ((extChartAt I p).symm.injOn (hrt _ (hT T le_rfl).1)
      (hrt _ (hT T le_rfl).2) h')
  rw [hS v, hS w] at hvw
  exact ((flowOfLipschitz W hW).toHomeomorph T).injective hvw

include hn hV hc hr hS0 hF in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I n M] in
/-- The point `F v` depends only on the curve `S v`. -/
private theorem apply_map_eq_of_flowOf_eq {P : E → E} (hSP : ∀ v, S (P v) = S v) (v : E) :
    F (P v) = F v := by
  have hV1 := hV.of_le (show (1 : WithTop ℕ∞) ≤ n by exact_mod_cast hn)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hS0 v).eventually (ball_mem_nhds 0 hr))
  have h : flowOf V T (F (P v)) = flowOf V T (F v) := by
    rw [hF v T hT, hF (P v) T (by rwa [hSP]), hSP]
  rw [← flowOf_neg_flowOf hV1 (hc.mem_flowDomain T (F (P v))), h,
    flowOf_neg_flowOf hV1 (hc.mem_flowDomain _ _)]

include hn hV hc hr hrt hS0 hSn hF in
omit [IsManifold I n M] in
/-- There is a map, differentiable at `F v`, which recovers the starting point of `S w` from `F w`
for `w` near `v`. -/
private theorem exists_mdifferentiableAt_eventually_apply_eq (hWn : ContDiff ℝ n W)
    (hS : ∀ v (t : ℝ≥0), S v t = flowOfLipschitz W hW t (S v 0)) (v : E) :
    ∃ g : M → E, MDifferentiableAt I 𝓘(ℝ, E) g (F v) ∧ ∀ᶠ w in 𝓝 v, g (F w) = S w 0 := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hV1 := hV.of_le hn1
  obtain ⟨T, hT⟩ :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      (hSn.continuous.tendsto v)).exists_eventually_forall_ge_mem (hS0 v) (ball_mem_nhds 0 hr)
  have hread {w : E} (hw : ∀ t, T ≤ t → S w t ∈ ball 0 r) :
      flowOf V T (F w) ∈ (extChartAt I p).source ∧
        extChartAt I p (flowOf V T (F w)) - extChartAt I p p = S w T := by
    have ht := hrt _ (hw T le_rfl)
    rw [hF w T hw]
    exact ⟨(extChartAt I p).map_target ht,
      by rw [(extChartAt I p).right_inv ht, add_sub_cancel_left]⟩
  refine ⟨fun y ↦ flowOfLipschitz W hW (-T) (extChartAt I p (flowOf V T y) - extChartAt I p p),
    ?_, hT.mono fun w hw ↦ ?_⟩
  · have h1 := mdifferentiableAt_flowOf_apply hV1 (hc.mem_flowDomain T (F v))
    have h2 : MDifferentiableAt I 𝓘(ℝ, E) (extChartAt I p) (flowOf V T (F v)) :=
      mdifferentiableAt_extChartAt (by simpa using (hread hT.self_of_nhds).1)
    have h3 : Differentiable ℝ fun z ↦ flowOfLipschitz W hW (-T) (z - extChartAt I p p) :=
      ((contDiff_flowOfLipschitz_apply 1 W hW (by exact_mod_cast hWn.of_le hn1) _).differentiable
        (by simp)).comp (differentiable_id.sub_const _)
    exact (h3 _).mdifferentiableAt.comp _ (h2.comp _ h1)
  · beta_reduce
    rw [(hread hw).2, hS w T, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

include hr hS0 hF in
omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 1 M] [IsManifold I n M]
  [I.Boundaryless] in
/-- The trajectory of `F v` converges to the zero. -/
private theorem tendsto_flowOf_of_flowOf_eq (v : E) :
    Tendsto (fun t ↦ flowOf V t (F v)) atTop (𝓝 p) := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hS0 v).eventually (ball_mem_nhds 0 hr))
  have hlim : Tendsto (fun t : ℝ ↦ extChartAt I p p + S v t.toNNReal) atTop
      (𝓝 (extChartAt I p p)) := by
    simpa using ((hS0 v).comp Real.tendsto_toNNReal_atTop).const_add (extChartAt I p p)
  have h := (continuousAt_extChartAt_symm (I := I) p).tendsto.comp hlim
  rw [extChartAt_to_inv] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (T : ℝ)] with t ht
  lift t to ℝ≥0 using T.coe_nonneg.trans ht
  simpa using (hF v t fun t' ht' ↦ hT t' ((NNReal.coe_le_coe.1 ht).trans ht')).symm

include hV hc hr hF in
omit [IsManifold I n M] in
/-- Every trajectory converging to the zero starts at some `F v`. -/
private theorem exists_eq_of_tendsto_flowOf (hn : 1 ≤ n)
    (hWr : ∀ z ∈ ball (0 : E) r,
      W z = mpullback 𝓘(ℝ, E) I (extChartAt I p).symm V (extChartAt I p p + z))
    (hS : ∀ v (t : ℝ≥0), S v t = flowOfLipschitz W hW t (S v 0))
    (hSz : ∀ z, Tendsto (fun t ↦ flowOfLipschitz W hW t z) atTop (𝓝 0) → S z 0 = z) {y : M}
    (hy : Tendsto (fun t ↦ flowOf V t y) atTop (𝓝 p)) : ∃ v, F v = y := by
  have hV1 := hV.of_le (show (1 : WithTop ℕ∞) ≤ n by exact_mod_cast hn)
  have hlim : Tendsto (fun t ↦ extChartAt I p (flowOf V t y) - extChartAt I p p) atTop (𝓝 0) := by
    simpa using ((continuousAt_extChartAt (I := I) p).tendsto.comp hy).sub_const (extChartAt I p p)
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hy.eventually (extChartAt_source_mem_nhds (I := I) p)).and
    (hlim.eventually (ball_mem_nhds 0 hr)))
  replace hT (t : ℝ) (ht : (T.toNNReal : ℝ) ≤ t) := hT t ((Real.le_coe_toNNReal T).trans ht)
  set T₁ := T.toNNReal
  -- In the chart the trajectory is an orbit of `W` from time `T₁` on; follow it back to time `0`.
  set z := extChartAt I p (flowOf V T₁ y) - extChartAt I p p
  have hz {t : ℝ} (ht : (T₁ : ℝ) ≤ t) : flowOfLipschitz W hW t (flowOfLipschitz W hW (-T₁) z) =
      extChartAt I p (flowOf V t y) - extChartAt I p p := by
    rw [← Flow.map_add, ← sub_eq_add_neg,
      ← extChartAt_flowOf_sub_eq hV1 hW hWr hc hT (sub_nonneg.2 ht), sub_add_cancel]
  set v := flowOfLipschitz W hW (-T₁) z
  have hv : S v 0 = v := hSz v <| hlim.congr' <|
    (eventually_ge_atTop (T₁ : ℝ)).mono fun t ht ↦ (hz ht).symm
  have hSv (t : ℝ≥0) (ht : T₁ ≤ t) :
      S v t = extChartAt I p (flowOf V t y) - extChartAt I p p := by
    rw [hS, hv, hz (by exact_mod_cast ht)]
  have h := hF v T₁ fun t ht ↦ by
    rw [hSv t ht]
    exact (hT t (by exact_mod_cast ht)).2
  rw [hSv T₁ le_rfl, add_sub_cancel, (extChartAt I p).left_inv (hT T₁ le_rfl).1] at h
  refine ⟨v, ?_⟩
  rw [← flowOf_neg_flowOf hV1 (hc.mem_flowDomain T₁ (F v)), h,
    flowOf_neg_flowOf hV1 (hc.mem_flowDomain _ _)]

include hS0 in
/-- The orbit of `W` along `S v` tends to `0`. -/
private theorem tendsto_flowOfLipschitz_apply_zero
    (hS : ∀ v (t : ℝ≥0), S v t = flowOfLipschitz W hW t (S v 0)) (v : E) :
    Tendsto (fun t ↦ flowOfLipschitz W hW t (S v 0)) atTop (𝓝 0) := by
  refine ((hS0 v).comp Real.tendsto_toNNReal_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [Function.comp_apply, hS, Real.coe_toNNReal t ht]

include hn hV hc hr hS0 hF in
omit [I.Boundaryless] [IsManifold I n M] in
/-- The flow of `V` moves `F v` as the flow of `W` moves the starting point of `S v`. -/
private theorem apply_flowOfLipschitz_eq_flowOf
    (hS : ∀ v (t : ℝ≥0), S v t = flowOfLipschitz W hW t (S v 0))
    (hSz : ∀ z, Tendsto (fun t ↦ flowOfLipschitz W hW t z) atTop (𝓝 0) → S z 0 = z) (v : E)
    (t : ℝ) : F (flowOfLipschitz W hW t (S v 0)) = flowOf V t (F v) := by
  have hV1 := hV.of_le (show (1 : WithTop ℕ∞) ≤ n by exact_mod_cast hn)
  set z := flowOfLipschitz W hW t (S v 0)
  have hz : S z 0 = z := hSz z <| Flow.mem_stableSet.1 <| (Flow.apply_mem_stableSet_iff _ t).2 <|
    Flow.mem_stableSet.2 (tendsto_flowOfLipschitz_apply_zero hW hS0 hS v)
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 ((hS0 v).eventually (ball_mem_nhds 0 hr))
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.1 ((hS0 z).eventually (ball_mem_nhds 0 hr))
  -- Compare the two points after a time `T` from which on both orbits of `W` stay in the ball.
  set T := max T₂ (T₁ - t).toNNReal
  have hT₁T : (T₁ : ℝ) ≤ T + t := by
    linarith [(Real.le_coe_toNNReal (T₁ - t)).trans (NNReal.coe_le_coe.2 (le_max_right T₂ _))]
  obtain ⟨T', hT'⟩ : ∃ T' : ℝ≥0, (T' : ℝ) = T + t :=
    ⟨⟨T + t, T₁.coe_nonneg.trans hT₁T⟩, rfl⟩
  have hST : S z T = S v T' := by rw [hS, hz, hS v, hT', Flow.map_add]
  have h : flowOf V T (F z) = flowOf V T (flowOf V t (F v)) := by
    rw [hF z T fun s hs ↦ hT₂ s ((le_max_left _ _).trans hs), hST, flowOf_flowOf hV1 hc, ← hT',
      hF v T' fun s hs ↦ hT₁ s ((NNReal.coe_le_coe.1 (hT' ▸ hT₁T)).trans hs)]
  rw [← flowOf_neg_flowOf hV1 (hc.mem_flowDomain T (F z)), h,
    flowOf_neg_flowOf hV1 (hc.mem_flowDomain _ _)]

include hn hV hc hr hS0 hSn hF in
omit [I.Boundaryless] [IsManifold I n M] in
/-- If `F` is injective on a subspace `N` and invariant under a projection `P` to `N`, the flow of
`V` restricts along `F` to a continuous flow of `N`, all of whose trajectories converge to `0`: it
moves the starting points of the curves `S v` by the flow of `W` and projects them back to `N`. -/
private theorem exists_flow_semiconj
    (hS : ∀ v (t : ℝ≥0), S v t = flowOfLipschitz W hW t (S v 0))
    (hSz : ∀ z, Tendsto (fun t ↦ flowOfLipschitz W hW t z) atTop (𝓝 0) → S z 0 = z)
    {N : Submodule ℝ E} {P : E →L[ℝ] E} (hP : ∀ v, P v ∈ N) (hFP : ∀ v, F (P v) = F v)
    (hinj : Injective fun v : N ↦ F v) :
    ∃ θ : Flow ℝ N, (∀ t, Semiconj (fun v : N ↦ F v) (θ t) (flowOf V t)) ∧
      ∀ v, Tendsto (fun t ↦ θ t v) atTop (𝓝 0) := by
  have hV1 := hV.of_le (show (1 : WithTop ℕ∞) ≤ n by exact_mod_cast hn)
  let θ (t : ℝ) (v : N) : N := P.codRestrict N hP (flowOfLipschitz W hW t (S v 0))
  have hθ (t : ℝ) (v : N) : F (θ t v) = flowOf V t (F v) :=
    (hFP _).trans (apply_flowOfLipschitz_eq_flowOf hn hV hc hW hr hS0 hF hS hSz v t)
  have hS0c : Continuous fun v : E ↦ S v 0 :=
    (BoundedContinuousFunction.evalCLM ℝ (0 : ℝ≥0)).continuous.comp hSn.continuous
  refine ⟨⟨θ, ?_, fun t₁ t₂ v ↦ hinj ?_, fun v ↦ hinj ?_⟩, hθ, fun v ↦ ?_⟩
  · exact (P.codRestrict N hP).continuous.comp ((flowOfLipschitz W hW).continuous continuous_fst
      (hS0c.comp (continuous_subtypeVal.comp continuous_snd)))
  · simp only [hθ, flowOf_flowOf hV1 hc]
  · simp only [hθ, flowOf_zero]
  · have h := ((P.codRestrict N hP).continuous.tendsto 0).comp
      (tendsto_flowOfLipschitz_apply_zero hW hS0 hS (v : E))
    rwa [map_zero (P.codRestrict N hP)] at h

include hr hrt hS0 hSn hF in
omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I 1 M] [IsManifold I n M]
  [I.Boundaryless] in
/-- Read in the chart, the flow of `V` along the points `F w` has derivatives in `w` which are
bounded uniformly for large times. -/
private theorem exists_eventually_hasFDerivAt_flowOf (hn : 1 ≤ n) (v : E) :
    ∃ C, ∀ᶠ t in atTop, flowOf V t (F v) ∈ (extChartAt I p).source ∧ ∃ D : E →L[ℝ] E, ‖D‖ ≤ C ∧
      HasFDerivAt (fun w ↦ extChartAt I p (flowOf V t (F w))) D v := by
  obtain ⟨T, hT⟩ :=
    (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.1
      (hSn.continuous.tendsto v)).exists_eventually_forall_ge_mem (hS0 v) (ball_mem_nhds 0 hr)
  refine ⟨‖fderiv ℝ S v‖, (eventually_ge_atTop (T : ℝ)).mono fun t ht ↦ ?_⟩
  lift t to ℝ≥0 using T.coe_nonneg.trans ht
  have hflow {w : E} (hw : ∀ t, T ≤ t → S w t ∈ ball 0 r) :
      flowOf V t (F w) = (extChartAt I p).symm (extChartAt I p p + S w t) :=
    hF w t fun t' ht' ↦ hw t' ((NNReal.coe_le_coe.1 ht).trans ht')
  have hmem {w : E} (hw : ∀ t, T ≤ t → S w t ∈ ball 0 r) :=
    hrt _ (hw t (NNReal.coe_le_coe.1 ht))
  let ev : (ℝ≥0 →ᵇ E) →L[ℝ] E := BoundedContinuousFunction.evalCLM ℝ t
  have hev : ‖ev‖ ≤ 1 := ev.opNorm_le_bound zero_le_one fun g ↦ by
    simpa [ev] using g.norm_coe_le_norm t
  refine ⟨hflow hT.self_of_nhds ▸ (extChartAt I p).map_target (hmem hT.self_of_nhds),
    ev ∘L fderiv ℝ S v, ?_, ?_⟩
  · exact (ev.opNorm_comp_le _).trans (mul_le_of_le_one_left (norm_nonneg _) hev)
  · have hSd := (hSn.differentiable (zero_lt_one.trans_le (by exact_mod_cast hn)).ne' v).hasFDerivAt
    refine ((ev.hasFDerivAt.comp v hSd).const_add (extChartAt I p p)).congr_of_eventuallyEq ?_
    filter_upwards [hT] with w hw
    rw [hflow hw, (extChartAt I p).right_inv (hmem hw)]
    simp [ev]

end StableSet

omit [T2Space M] in
/-- The input of the construction at a hyperbolic zero `p` of `V`: a globally Lipschitz model `W` of
the coordinate field of `V` on a ball around the image of `p`, and the `C^n` family `S` of its
orbits tending to `0`, parametrized by a projection `P` onto the stable subspace of the
linearization. -/
private theorem exists_stableCurves {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I (n + 1) M]
    (hV : ContMDiff I I.tangent n (fun y ↦ (V y : TangentBundle I M))) (hp : V p = 0)
    {A : E →L[ℝ] E} (hA : (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative I V p)
    (hAim : ∀ (θ : ℝ) (v w : E), A v = -θ • w → A w = θ • v → v = 0 ∧ w = 0) :
    ∃ P : E →L[ℝ] E, IsIdempotentElem P ∧ P.range = A.stableSubspace ∧
      ∃ (W : E → E) (L : ℝ≥0) (hW : LipschitzWith L W) (r : ℝ) (S : E → ℝ≥0 →ᵇ E),
        ContDiff ℝ n W ∧ W 0 = 0 ∧ 0 < r ∧
        (∀ z ∈ ball (0 : E) r,
          W z = mpullback 𝓘(ℝ, E) I (extChartAt I p).symm V (extChartAt I p p + z)) ∧
        (∀ z ∈ ball (0 : E) r, extChartAt I p p + z ∈ (extChartAt I p).target) ∧
        ContDiff ℝ n S ∧ (∀ v (t : ℝ≥0), S v t = flowOfLipschitz W hW t (S v 0)) ∧
        (∀ v, Tendsto (S v) atTop (𝓝 0)) ∧ (∀ v, S (P v) = S v) ∧ (∀ v, P (S v 0) = P v) ∧
        ∀ z, Tendsto (fun t ↦ flowOfLipschitz W hW t z) atTop (𝓝 0) → S z 0 = z := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  set U : E → E := mpullback 𝓘(ℝ, E) I (extChartAt I p).symm V
  have hUn : ContDiffOn ℝ n U (extChartAt I p).target := by
    have h := (hV.contMDiffOn (s := univ)).contDiffOn_mpullback_extChartAt_symm (x := p) le_rfl
    rwa [(isOpen_extChartAt_target p).interior_eq, preimage_univ, inter_univ] at h
  have hU0 : U (extChartAt I p p) = 0 :=
    mpullback_extChartAt_symm_apply_eq_zero (mem_extChartAt_source p) hp
  have hUA : HasFDerivAt U A (extChartAt I p p) :=
    hasFDerivAt_mpullback_extChartAt_symm_of_coe_eq
      (hV.mdifferentiable (zero_lt_one.trans_le hn1).ne' p) hA
  obtain ⟨P, hP, hAP, K, α, -, hα, hs, hu⟩ := A.exists_projection_exponential_bounds hAim
  have hPA : P.range = A.stableSubspace :=
    ContinuousLinearMap.range_eq_stableSubspace_of_exponential_bounds (by exact_mod_cast hα) hP
      hAP hs hu
  obtain ⟨W, L, hW, S, hWn, hWU, hSn, hS, hS0, hSP, hPS, hSz⟩ :=
    A.exists_lipschitzWith_eventuallyEq_stableCurves P hs hu hα hP hAP hn hUn
      (extChartAt_target_mem_nhds p) hU0 hUA
  -- On a small ball around `0` the model `W` is the coordinate field of `V`.
  obtain ⟨r, hr, hball⟩ := eventually_nhds_iff_ball.1
    (hWU.and (eventually_extChartAt_add_mem_target (I := I) (p := p)
      (BoundarylessManifold.isInteriorPoint' p)))
  refine ⟨P, hP, hPA, W, L, hW, r, S, hWn, ?_, hr, fun z hz ↦ (hball z hz).1,
    fun z hz ↦ (hball z hz).2, hSn, hS, hS0, hSP, hPS, hSz⟩
  simpa only [add_zero, hU0] using hWU.self_of_nhds

/-- **The global stable manifold theorem.** Let `V` be a complete `Cⁿ` vector field, `1 ≤ n ≤ ∞`, on
a manifold without boundary, and let `p` be a zero of `V` at which the derivative `A` of `V` has no
purely imaginary eigenvalue, stated over `ℝ` in `hAim`. Then there is an injective `Cⁿ` immersion
`f` of the stable subspace of `A` into the manifold, with `f 0 = p`, whose image is the set of
points whose trajectory converges to `p` as `t → ∞`. The flow `ψ` of `V` restricts along `f` to a
continuous flow `θ` of the stable subspace, all of whose trajectories converge to `0`. Moreover, for
each `v` the derivative at `v` of `w ↦ ψₜ (f w)`, read in the chart at `p`, is bounded for large
`t`. -/
theorem exists_isImmersion_range_eq_setOf_tendsto_flowOf {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I (n + 1) M] (hV : ContMDiff I I.tangent n (fun y ↦ (V y : TangentBundle I M)))
    (hc : IsCompleteVectorField V) (hp : V p = 0) {A : E →L[ℝ] E}
    (hA : (A : E →ₗ[ℝ] E) = vectorFieldChartDerivative I V p)
    (hAim : ∀ (θ : ℝ) (v w : E), A v = -θ • w → A w = θ • v → v = 0 ∧ w = 0) :
    ∃ f : A.stableSubspace → M, Manifold.IsImmersion 𝓘(ℝ, A.stableSubspace) I n f ∧
      Injective f ∧ f 0 = p ∧ range f = {x | Tendsto (fun t ↦ flowOf V t x) atTop (𝓝 p)} ∧
      (∃ θ : Flow ℝ A.stableSubspace, (∀ t, Semiconj f (θ t) (flowOf V t)) ∧
        ∀ v, Tendsto (fun t ↦ θ t v) atTop (𝓝 0)) ∧
      ∀ v, ∃ C, ∀ᶠ t in atTop, flowOf V t (f v) ∈ (extChartAt I p).source ∧
        ‖fderiv ℝ (fun w ↦ extChartAt I p (flowOf V t (f w))) v‖ ≤ C := by
  have hn1 : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hV1 := hV.of_le hn1
  have : IsManifold I n M := .of_le (n := n + 1) le_self_add
  obtain ⟨P, hP, hPA, W, L, hW, r, S, hWn, hW0, hr, hWr, hrt, hSn, hS, hS0, hSP, hPS, hSz⟩ :=
    exists_stableCurves hn hV hp hA hAim
  obtain ⟨F, hF⟩ := exists_forall_flowOf_eq_extChartAt_symm hV1 hW hrt hWr hr hc hS hS0
  -- `F` depends only on the stable component, which it determines.
  have hFinj {v w : E} (h : F v = F w) : P v = P w := by
    rw [← hPS v, ← hPS w, apply_zero_eq_of_flowOf_eq hW hr hrt hS0 hF hS h]
  have hFP := apply_map_eq_of_flowOf_eq hn hV hc hr hS0 hF hSP
  have hPmem (v : E) : P v ∈ A.stableSubspace := hPA ▸ LinearMap.mem_range_self _ v
  have hPv (v : A.stableSubspace) : P v = v :=
    (LinearMap.IsIdempotentElem.mem_range_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hP)).1
      ((SetLike.ext_iff.1 hPA (v : E)).2 v.property)
  have hFn : ContMDiff 𝓘(ℝ, E) I n F := contMDiff_of_flowOf_eq hn hV hc hr hrt hS0 hSn hF
  have hinj : Injective fun v : A.stableSubspace ↦ F v := fun v w h ↦
    Subtype.ext (by rw [← hPv v, ← hPv w, hFinj h])
  refine ⟨fun v ↦ F v, ?_, hinj, ?_, ?_, ?_, fun v ↦ ?_⟩
  · refine isImmersion_iff_forall_isImmersionAt.2 fun v ↦ ?_
    obtain ⟨g, hg, hgF⟩ :=
      exists_mdifferentiableAt_eventually_apply_eq hn hV hc hW hr hrt hS0 hSn hF hWn hS v
    refine (hFn.comp A.stableSubspace.subtypeL.contDiff.contMDiff).contMDiffOn
      |>.isImmersionAt_of_comp_eventuallyEq_id isOpen_univ (mem_univ v) hn1
      (g := fun y ↦ P.codRestrict A.stableSubspace hPmem (g y))
      ((ContinuousLinearMap.differentiableAt _).mdifferentiableAt.comp _ hg) ?_
    filter_upwards [A.stableSubspace.subtypeL.continuous.continuousAt.eventually hgF] with w hw
    refine Subtype.ext ?_
    simpa [hPS, hPv] using congrArg P hw
  · -- The curve `S 0` is constant, since `W` vanishes at `0`.
    have hW0' := (forall_flowOfLipschitz_eq_self_iff hW 0).2 hW0
    have h0 (t : ℝ≥0) : S 0 t = 0 := by
      rw [hS, hSz 0 (by simp only [hW0', tendsto_const_nhds_iff]), hW0']
    simpa [h0, hr] using hF 0 0
  · ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨v, rfl⟩
      exact tendsto_flowOf_of_flowOf_eq hr hS0 hF v
    · obtain ⟨v, rfl⟩ := exists_eq_of_tendsto_flowOf hV hc hW hr hF hn hWr hS hSz hy
      exact ⟨⟨P v, hPmem v⟩, hFP v⟩
  · exact exists_flow_semiconj hn hV hc hW hr hS0 hSn hF hS hSz hPmem hFP hinj
  · obtain ⟨C, hC⟩ := exists_eventually_hasFDerivAt_flowOf hr hrt hS0 hSn hF hn (v : E)
    refine ⟨C, hC.mono fun t ht ↦ ⟨ht.1, ?_⟩⟩
    obtain ⟨-, D, hD, hDF⟩ := ht
    have h := hDF.comp v A.stableSubspace.subtypeL.hasFDerivAt
    simp only [Function.comp_def] at h
    rw [h.fderiv]
    exact ((D.opNorm_comp_le _).trans
      (mul_le_of_le_one_right (norm_nonneg _) A.stableSubspace.norm_subtypeL_le)).trans hD

end TauCeti
