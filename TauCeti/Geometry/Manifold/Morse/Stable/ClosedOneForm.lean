/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Stable.OrbitIntegral
public import TauCeti.Geometry.Manifold.Morse.Stable.Transversality
import TauCeti.Analysis.Normed.Module.Connected
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.Basic
import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Trapping
import TauCeti.Geometry.Manifold.Morse.Stable.Frame
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Germ

/-!
# Primitives of closed one-forms along a Morse–Smale pseudo-gradient

Let `X` be a Morse–Smale pseudo-gradient adapted to a Morse function `f` on a compact manifold, with
flow `Φ`, and `φ` a closed `1`-form. This file shows that the integrals of `φ` along the
trajectories from critical points of index `1` to critical points of index `0` decide whether `φ` is
exact. More precisely, let values `a q` be given at the critical points `q` of index `0`. If, for
every critical point `p` of index `1`, integrating `φ` backwards from the ends of the two
trajectories leaving `p` gives the same value at `p`, then `φ` has a primitive with the values `a`
at the critical points of index `0`
(`IsMorseSmale.exists_mextDerivₗ_eq_of_forall_sub_orbitIntegral_eq`). In topological terms, the
closures of the unstable lines of the critical points of index `1` carry all the periods of `φ`; the
proof uses no homology and no general position argument.

A primitive `G` of `φ` with values `v q` at the critical points is determined by `v`: at a point `y`
of the stable manifold `W^s(q)` its value is `v q - ∫_0^∞ φ(Φ_s y)(X(Φ_s y)) ds`. The proof takes
this formula as the definition of `G` and finds values `v` for which `G` is a primitive.

* **Along the flow.** If `G` is a primitive of `φ` near one point of an orbit, it is one near every
  point of the orbit, since `φ` has local primitives and `G` changes along the orbits by the
  integral of `φ`. As every point flows to a critical point, it is enough that `G` is a primitive
  near each critical point.
* **Over a critical point `p`.** Suppose that `G` is a primitive near the critical points below
  `p`. The points close to `p` off `W^s(p)` flow to those points, so there `G` differs from a
  primitive `h` of `φ` near `p` by a locally constant function. In a Morse chart, `W^s(p)` is a
  subspace of codimension the index `k` of `p`. If `k ≥ 2`, its complement in a ball is connected,
  so `G - h` is constant off `W^s(p)`, and this constant fixes the value `v p`. If `k = 1`, the
  complement has two halves, each containing points of one of the two trajectories leaving `p`,
  and the assumption at `p` says that the two constants agree. If `k = 0`, there are no points off
  `W^s(p)` close to `p`, and `v p = a p` can be prescribed.
* **Level by level.** The values `v` are found by induction on the number of critical points below a
  level.

The Morse–Smale condition is used only to know that the trajectories leaving a critical point of
index `1` end at critical points of index `0`.

## Main result

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `IsMorseSmale.exists_mextDerivₗ_eq_of_forall_sub_orbitIntegral_eq`: a closed `1`-form whose
  integrals along the trajectories leaving the critical points of index `1` are compatible with
  values `a` at the critical points of index `0` is the differential of a function with these
  values.

## References

* J. Milnor, *Morse Theory*, Annals of Mathematics Studies 51, 1963, §3 (attaching a cell of
  dimension `k` at a critical point of index `k`; only cells of dimension at most `1` create
  one-dimensional periods).
* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Section 2.1 (stable and unstable manifolds) and Section 2.2 (the Morse–Smale condition).
* M. Farber, *Topology of Closed One-Forms*, Section 1.1 (periods of closed one-forms).
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff Manifold Topology

namespace TauCeti

namespace IsAdaptedPseudoGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M] {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
  {hX : IsAdaptedPseudoGradient f X} {φ : SmoothForm 𝓘(ℝ, E) M ℝ 1}

/-! ### Primitives along an orbit -/

/-- Along an orbit inside an open set on which `φ` has a primitive `g`, the derivative of `g` is
the orbit integrand of `φ`. -/
private theorem hasDerivAt_comp_flow_of_isPrimitiveOn {g : M → ℝ} {U : Set M}
    (hg : IsPrimitiveOn φ.val g U) {y : M} {s : ℝ} (hs : hX.flow s y ∈ U) :
    HasDerivAt (fun s ↦ g (hX.flow s y)) (hX.orbitIntegrand φ y s) s := by
  have h := Manifold.hasDerivAt_comp_curve (γ := fun s ↦ hX.flow s y)
    ((hg.mdifferentiableOn _ hs).mdifferentiableAt (hg.isOpen.mem_nhds hs))
    (hX.isMIntegralCurve_flow y s)
  rwa [orbitIntegrand_apply, ← hg.mextDeriv_eq _ hs, mextDeriv_ofFunction]

/-- Between two times during which an orbit stays where `φ` has a primitive `g`, the integral of
`φ` along the orbit is the change of `g`. -/
private theorem intervalIntegral_orbitIntegrand_of_isPrimitiveOn {g : M → ℝ} {U : Set M}
    (hg : IsPrimitiveOn φ.val g U) {y : M} {a b : ℝ} (hU : ∀ s ∈ uIcc a b, hX.flow s y ∈ U) :
    ∫ s in a..b, hX.orbitIntegrand φ y s = g (hX.flow b y) - g (hX.flow a y) :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hasDerivAt_comp_flow_of_isPrimitiveOn hg (hU s hs))
    ((continuous_orbitIntegrand φ y).intervalIntegrable a b)

/-- If the forward orbit of a point `y` of `W^s(q)` stays where `φ` has a primitive `g`, the
integral of `φ` along it is `g(q) - g(y)`. -/
private theorem integral_Ioi_orbitIntegrand_of_isPrimitiveOn (hf : IsMorse 𝓘(ℝ, E) f) {g : M → ℝ}
    {U : Set M} (hg : IsPrimitiveOn φ.val g U) {q y : M} (hq : q ∈ U)
    (hy : y ∈ hX.flow.stableSet q) (hU : ∀ s, 0 ≤ s → hX.flow s y ∈ U) :
    ∫ s in Ioi 0, hX.orbitIntegrand φ y s = g q - g y := by
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun s (hs : 0 ≤ s) ↦ hasDerivAt_comp_flow_of_isPrimitiveOn hg (hU s hs))
    (integrable_orbitIntegrand hf φ y).integrableOn
    (((hg.mdifferentiableOn _ hq).mdifferentiableAt
      (hg.isOpen.mem_nhds hq)).continuousAt.tendsto.comp (Flow.mem_stableSet.1 hy))
  simpa only [Flow.map_zero_apply] using h

/-- If the backward orbit of a point `y` of `W^u(p)` stays where `φ` has a primitive `g`, the
integral of `φ` along it is `g(y) - g(p)`. -/
private theorem integral_Iic_orbitIntegrand_of_isPrimitiveOn (hf : IsMorse 𝓘(ℝ, E) f) {g : M → ℝ}
    {U : Set M} (hg : IsPrimitiveOn φ.val g U) {p y : M} (hp : p ∈ U)
    (hy : y ∈ hX.flow.unstableSet p) (hU : ∀ s, s ≤ 0 → hX.flow s y ∈ U) :
    ∫ s in Iic 0, hX.orbitIntegrand φ y s = g y - g p := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto'
    (fun s (hs : s ≤ 0) ↦ hasDerivAt_comp_flow_of_isPrimitiveOn hg (hU s hs))
    (integrable_orbitIntegrand hf φ y).integrableOn
    (((hg.mdifferentiableOn _ hp).mdifferentiableAt
      (hg.isOpen.mem_nhds hp)).continuousAt.tendsto.comp (Flow.mem_unstableSet.1 hy))
  simpa only [Flow.map_zero_apply] using h

/-! ### The candidate primitive -/

/-- The function whose value at a point `y` of `W^s(q)` is `v q` minus the integral of `φ` along
the forward orbit of `y`. It is the only possible primitive of `φ` with values `v` at the critical
points. -/
private def flowPrimitive (hX : IsAdaptedPseudoGradient f X) (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1)
    (v : M → ℝ) (y : M) : ℝ :=
  v (hX.exists_mem_stableSet y).choose - ∫ s in Ioi 0, hX.orbitIntegrand φ y s

private theorem flowPrimitive_of_mem_stableSet {v : M → ℝ} {q y : M}
    (hy : y ∈ hX.flow.stableSet q) :
    hX.flowPrimitive φ v y = v q - ∫ s in Ioi 0, hX.orbitIntegrand φ y s := by
  rw [flowPrimitive, tendsto_nhds_unique
    (Flow.mem_stableSet.1 (hX.exists_mem_stableSet y).choose_spec.2) (Flow.mem_stableSet.1 hy)]

/-- Following the orbit of `y` for the time `t` changes the candidate primitive by the integral of
`φ` along the orbit. -/
private theorem flowPrimitive_flow (hf : IsMorse 𝓘(ℝ, E) f) (v : M → ℝ) (t : ℝ) (y : M) :
    hX.flowPrimitive φ v (hX.flow t y) =
      hX.flowPrimitive φ v y + ∫ s in 0..t, hX.orbitIntegrand φ y s := by
  obtain ⟨q, -, hq⟩ := hX.exists_mem_stableSet y
  have hint := integrable_orbitIntegrand (hX := hX) hf φ y
  have hshift : ∫ s in Ioi 0, hX.orbitIntegrand φ (hX.flow t y) s =
      ∫ s in Ioi t, hX.orbitIntegrand φ y s := by
    have h := (measurePreserving_add_right volume t).setIntegral_preimage_emb
      (measurableEmbedding_addRight t) (hX.orbitIntegrand φ y) (Ioi t)
    simpa only [preimage_add_const_Ioi, sub_self, orbitIntegrand_flow] using h
  rw [flowPrimitive_of_mem_stableSet hq,
    flowPrimitive_of_mem_stableSet ((Flow.apply_mem_stableSet_iff _ t).2 hq), hshift,
    ← intervalIntegral.integral_interval_add_Ioi (a := 0) (b := t) hint.integrableOn
      hint.integrableOn]
  ring

/-- The candidate primitives of two functions `v` and `w` agree near `x` when `v` and `w` agree at
the critical points where `f` is less than `c`, for some `c > f x`. -/
private theorem flowPrimitive_eventuallyEq {v w : M → ℝ} {c : ℝ}
    (hvw : ∀ q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → f q < c → v q = w q) {x : M} (hx : f x < c) :
    hX.flowPrimitive φ v =ᶠ[𝓝 x] hX.flowPrimitive φ w := by
  have hfc := hX.mdifferentiable.continuous
  filter_upwards [hfc.continuousAt.eventually_lt continuousAt_const hx] with y hy
  obtain ⟨q, hq, hyq⟩ := hX.exists_mem_stableSet y
  rw [flowPrimitive_of_mem_stableSet hyq, flowPrimitive_of_mem_stableSet hyq, hvw q hq
    ((Flow.le_of_mem_stableSet_of_antitone hyq hfc.continuousAt (hX.antitone_flow y)).trans_lt hy)]

/-! ### Being a primitive near a point -/

/-- The function `g` is a primitive of `φ` near `x`. -/
private def IsPrimitiveNear (φ : SmoothForm 𝓘(ℝ, E) M ℝ 1) (g : M → ℝ) (x : M) : Prop :=
  ∃ U, x ∈ U ∧ IsPrimitiveOn φ.val g U

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
private theorem isOpen_setOf_isPrimitiveNear (g : M → ℝ) : IsOpen {x | IsPrimitiveNear φ g x} :=
  isOpen_iff_forall_mem_open.2 fun _ ⟨U, hx, hU⟩ ↦ ⟨U, fun _ hy ↦ ⟨U, hy, hU⟩, hU.isOpen, hx⟩

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- Near a point where `φ` has a primitive `h`, a function is a primitive of `φ` exactly when it
differs from `h` by a constant. -/
private theorem isPrimitiveNear_iff {g h : M → ℝ} {U : Set M} (hh : IsPrimitiveOn φ.val h U)
    {x : M} (hx : x ∈ U) : IsPrimitiveNear φ g x ↔ ∃ c, ∀ᶠ y in 𝓝 x, g y = h y + c := by
  constructor
  · rintro ⟨V, hxV, hV⟩
    have : IsManifold 𝓘(ℝ, E) 1 M := .of_le (n := ∞) (by simp)
    exact ⟨_, hV.eventuallyEq_add_const hh hxV hx⟩
  · rintro ⟨c, hc⟩
    obtain ⟨V, hV, hVo, hxV⟩ := eventually_nhds_iff.1 (hc.and (hh.isOpen.mem_nhds hx))
    exact ⟨V, hxV, isPrimitiveOn_of_forall_eventuallyEq_add_const hVo fun y hy ↦
      ⟨h, U, (hV y hy).2, hh, c, eventually_of_mem (hVo.mem_nhds hy) fun z hz ↦ (hV z hz).1⟩⟩

omit [FiniteDimensional ℝ E] [CompactSpace M] [T2Space M] in
/-- On a connected set near whose points both `g` and `h` are primitives of `φ`, the two differ by a
constant. -/
private theorem sub_eq_sub_of_isPreconnected {g h : M → ℝ} {U C : Set M}
    (hh : IsPrimitiveOn φ.val h U) (hC : IsPreconnected C) (hCU : C ⊆ U)
    (hg : ∀ y ∈ C, IsPrimitiveNear φ g y) {y y' : M} (hy : y ∈ C) (hy' : y' ∈ C) :
    g y - h y = g y' - h y' := by
  refine eq_of_germ_isConstant_on (f := fun y ↦ g y - h y) (fun u hu ↦ ?_) hC hy hy'
  obtain ⟨c, hc⟩ := (isPrimitiveNear_iff hh (hCU hu)).1 (hg u hu)
  exact ⟨c, hc.mono fun y hy ↦ by simp [hy]⟩

/-- **Primitives spread along the flow.** For a closed form `φ`, if the candidate primitive is a
primitive of `φ` near a point of an orbit, it is one near every point of the orbit. -/
private theorem isPrimitiveNear_of_flow (hf : IsMorse 𝓘(ℝ, E) f) (hφ : mextDeriv φ.val = 0)
    {v : M → ℝ} {x : M} {t : ℝ}
    (ht : IsPrimitiveNear φ (hX.flowPrimitive φ v) (hX.flow t x)) :
    IsPrimitiveNear φ (hX.flowPrimitive φ v) x := by
  have hflow : Continuous fun p : ℝ × M ↦ hX.flow p.1 p.2 :=
    hX.flow.continuous continuous_fst continuous_snd
  -- A primitive near a point of the orbit gives one near all earlier and later points close by.
  have key (z : M) : ∀ᶠ s in 𝓝 (0 : ℝ), IsPrimitiveNear φ (hX.flowPrimitive φ v) (hX.flow s z) →
      IsPrimitiveNear φ (hX.flowPrimitive φ v) z := by
    obtain ⟨h, U, hzU, hh⟩ := forall_exists_isPrimitiveOn le_rfl
      (φ.isSmoothForm.of_le (by simp)) hφ z
    have hU : ∀ᶠ p : ℝ × M in 𝓝 0 ×ˢ 𝓝 z, hX.flow p.1 p.2 ∈ U := by
      rw [← nhds_prod_eq]
      exact hflow.continuousAt.eventually_mem (hh.isOpen.mem_nhds (by simpa using hzU))
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hU
    obtain ⟨δ, hδ, hδP⟩ := Metric.eventually_nhds_iff_ball.1 hP
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with s hs hsz
    have hPs (u : ℝ) (hu : u ∈ uIcc 0 s) : P u :=
      hδP u ((convex_ball (0 : ℝ) δ).ordConnected.uIcc_subset (Metric.mem_ball_self hδ) hs hu)
    obtain ⟨c, hc⟩ := (isPrimitiveNear_iff hh (hPQ (hPs s right_mem_uIcc) hQ.self_of_nhds)).1 hsz
    refine (isPrimitiveNear_iff hh hzU).2 ⟨c, ?_⟩
    filter_upwards [hQ, (hX.flow.continuous_toFun s).continuousAt.eventually hc] with y hy hyc
    rw [flowPrimitive_flow hf, intervalIntegral_orbitIntegrand_of_isPrimitiveOn hh
      fun u hu ↦ hPQ (hPs u hu) hy, Flow.map_zero_apply] at hyc
    linarith
  -- So the times at which it is a primitive form an open and closed set.
  set T := {s | IsPrimitiveNear φ (hX.flowPrimitive φ v) (hX.flow s x)}
  have hTo : IsOpen T := (isOpen_setOf_isPrimitiveNear _).preimage
    (hX.flow.continuous continuous_id continuous_const)
  have hTc : IsClosed T := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun s hs ↦ ?_)
    have h : ∀ᶠ u in 𝓝 s, _ :=
      ((continuous_sub_right s).tendsto' s 0 (sub_self s)).eventually (key (hX.flow s x))
    filter_upwards [h] with u hu huT
    refine hs (hu ?_)
    rw [← Flow.map_add, sub_add_cancel]
    exact huT
  have h0 : (0 : ℝ) ∈ T := by
    rw [IsClopen.eq_univ ⟨hTc, hTo⟩ ⟨t, ht⟩]
    exact mem_univ 0
  simpa [T] using h0

/-! ### Extending the primitive over a critical point -/

/-- Every neighbourhood `N` of a critical point `p` contains the forward orbits of the points of
`W^s(p)` close to `p`, and the other points close to `p` flow to critical points below `p`. -/
private theorem eventually_forall_flow_mem_and_exists_mem_stableSet (hf : IsMorse 𝓘(ℝ, E) f) {p : M}
    (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∀ᶠ y in 𝓝 p, (y ∈ hX.flow.stableSet p → ∀ s, 0 ≤ s → hX.flow s y ∈ N) ∧
      (y ∉ hX.flow.stableSet p →
        ∃ q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 ∧ f q < f p ∧ y ∈ hX.flow.stableSet q) := by
  have hfc := hX.mdifferentiable.continuous
  have hfin := hf.finite_setOf_mfderiv_eq_zero
  -- A closed neighbourhood of `p` inside `N` without other critical points.
  obtain ⟨K, hK, hKc, hKN⟩ := exists_mem_nhds_isClosed_subset (Filter.inter_mem hN
    ((hfin.sdiff (t := {p})).isClosed.compl_mem_nhds fun h ↦ h.2 rfl))
  obtain ⟨V, hV, hVK⟩ := hX.exists_mem_nhds_forall_flow_mem_of_le hp hK
  have hgap : ∀ᶠ y in 𝓝 p, ∀ q ∈ {q | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0}, f p < f q → f y < f q := by
    refine (eventually_all_finite hfin).2 fun q _ ↦ ?_
    by_cases h : f p < f q
    · filter_upwards [hfc.continuousAt.eventually_lt continuousAt_const h] with y hy _ using hy
    · exact Eventually.of_forall fun _ h' ↦ absurd h' h
  filter_upwards [hV, hgap] with y hyV hy
  have hle {q : M} (hq : y ∈ hX.flow.stableSet q) (s : ℝ) : f q ≤ f (hX.flow s y) :=
    Flow.le_of_mem_stableSet_of_antitone ((Flow.apply_mem_stableSet_iff _ s).2 hq)
      hfc.continuousAt (hX.antitone_flow _)
  refine ⟨fun hys s hs ↦ (hKN (hVK y hyV s hs (hle hys s))).1, fun hys ↦ ?_⟩
  obtain ⟨q, hq, hyq⟩ := hX.exists_mem_stableSet y
  refine ⟨q, hq, lt_of_le_of_ne (not_lt.1 fun h ↦ ?_) fun h ↦ ?_, hyq⟩
  · exact (hy q hq h).not_ge (by simpa using hle hyq 0)
  · -- An orbit ending at another critical point on the level of `p` would stay in `K`.
    have hqK : q ∈ K := hKc.mem_of_tendsto (Flow.mem_stableSet.1 hyq)
      (eventually_atTop.2 ⟨0, fun s hs ↦ hVK y hyV s hs (h ▸ hle hyq s)⟩)
    exact (hKN hqK).2 ⟨hq, fun h' ↦ hys (h' ▸ hyq)⟩

/-- In a Morse chart at `p`, the points with all coordinates of negative weight equal to a small
number `a` and the other coordinates zero lie on `W^u(p)`, close to `p`. -/
private theorem eventually_negativeExtend_const {p : M} (φp : MorseChart E f p)
    (hφp : ∀ y ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    {r : ℝ} (hr : 0 < r) {W : Set M} (hW : W ∈ 𝓝 p) :
    ∀ᶠ a in 𝓝 (0 : ℝ), ‖φp.coord (φp.negativeExtend fun _ ↦ a)‖ < r ∧
      φp.toChart.symm (φp.negativeExtend fun _ ↦ a) ∈ W ∧
      φp.negativeExtend (fun _ ↦ a) ∈ φp.toChart.target ∧
      φp.toChart.symm (φp.negativeExtend fun _ ↦ a) ∈ hX.flow.unstableSet p := by
  have hcont : Continuous fun a : ℝ ↦ φp.coord (φp.negativeExtend fun _ ↦ a) :=
    (φp.coord.toLinearMap.comp φp.negativeExtend).continuous_of_finiteDimensional.comp
      (continuous_pi fun _ ↦ continuous_id)
  have h0 : φp.coord (φp.negativeExtend fun _ ↦ (0 : ℝ)) = 0 :=
    (φp.coord.toLinearMap.comp φp.negativeExtend).map_zero
  have hc : Tendsto (fun a : ℝ ↦ φp.coord (φp.negativeExtend fun _ ↦ a)) (𝓝 0) (𝓝 0) :=
    hcont.tendsto' _ _ h0
  have h1 := (φp.tendsto_toChart_symm_coord_symm_nhds_zero.comp hc).eventually_mem hW
  have h2 := ((continuous_pi fun _ ↦ continuous_id).tendsto' (0 : ℝ)
    (0 : {i // φp.weight i < 0} → ℝ) rfl).eventually
      (eventually_mem_unstableSet_and_unstableFrame_eq (hX := hX) hφp)
  filter_upwards [hc.norm.eventually (gt_mem_nhds (by simpa using hr)), h1, h2] with a ha h1 h2
  exact ⟨ha, by simpa using h1, h2.1, h2.2.1⟩

/-- In a Morse chart at `p` with one negative weight, the points of a small coordinate ball off
`W^s(p)` form two convex halves, each of which meets `W^u(p)` arbitrarily close to `p`. So a
function locally constant off `W^s(p)` is constant there once its values at the points of `W^u(p)`
close to `p` agree. -/
private theorem exists_forall_eq_of_manifoldMorseIndex_eq_one {p : M} (φp : MorseChart E f p)
    (hφp : ∀ y ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i))
    (hind : manifoldMorseIndex 𝓘(ℝ, E) f p = 1) {r : ℝ} (hr : 0 < r) {d : M → ℝ}
    (hd : ∀ S : Set (Fin (Module.finrank ℝ E) → ℝ), IsPreconnected S →
      (∀ z ∈ S, ‖z‖ < r ∧ ¬∀ i, φp.weight i < 0 → z i = 0) → ∀ z ∈ S, ∀ z' ∈ S,
        d (φp.toChart.symm (φp.coord.symm z)) = d (φp.toChart.symm (φp.coord.symm z')))
    {W : Set M} (hW : W ∈ 𝓝 p)
    (hdW : ∀ y₁ ∈ W, ∀ y₂ ∈ W, y₁ ∈ hX.flow.unstableSet p → y₂ ∈ hX.flow.unstableSet p →
      y₁ ≠ p → y₂ ≠ p → d y₁ = d y₂) :
    ∃ c, ∀ z : Fin (Module.finrank ℝ E) → ℝ, ‖z‖ < r → (¬∀ i, φp.weight i < 0 → z i = 0) →
      d (φp.toChart.symm (φp.coord.symm z)) = c := by
  have hcard : Fintype.card {i // φp.weight i < 0} = 1 := by
    rw [← hind, ← φp.finrank_negativeWeight_fun, Module.finrank_fintype_fun_eq_card]
  obtain ⟨⟨i, hi⟩, huniq⟩ := Fintype.card_eq_one_iff.1 hcard
  have hne {z : Fin (Module.finrank ℝ E) → ℝ} : (¬∀ j, φp.weight j < 0 → z j = 0) ↔ z i ≠ 0 :=
    not_congr ⟨fun h ↦ h i hi, fun h j hj ↦ by
      rwa [show j = i from congrArg Subtype.val (huniq ⟨j, hj⟩)]⟩
  -- A point of `W^u(p)` close to `p` in each of the two directions.
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_negativeExtend_const (hX := hX) φp hφp hr hW)
  have hpt {a : ℝ} (ha : a ∈ Metric.ball (0 : ℝ) δ) := hball a ha
  have hcoord (a : ℝ) : φp.coord (φp.negativeExtend fun _ ↦ a) i = a :=
    φp.coord_negativeExtend_of_weight_neg (fun _ ↦ a) ⟨i, hi⟩
  have hp1 : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (by positivity)]; linarith
  have hp2 : -(δ / 2) ∈ Metric.ball (0 : ℝ) δ := by simpa using hp1
  have hnep {a : ℝ} (ha : a ∈ Metric.ball (0 : ℝ) δ) (ha0 : a ≠ 0) :
      φp.toChart.symm (φp.negativeExtend fun _ ↦ a) ≠ p :=
    φp.toChart_symm_negativeExtend_ne (fun h ↦ ha0 (congrFun h ⟨i, hi⟩)) (hpt ha).2.2.1
  have hhalf := hdW _ (hpt hp1).2.1 _ (hpt hp2).2.1 (hpt hp1).2.2.2 (hpt hp2).2.2.2
    (hnep hp1 (by positivity)) (hnep hp2 (neg_ne_zero.2 (by positivity)))
  have hproj : IsLinearMap ℝ fun z : Fin (Module.finrank ℝ E) → ℝ ↦ z i :=
    (LinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i).isLinear
  refine ⟨d (φp.toChart.symm (φp.negativeExtend fun _ ↦ δ / 2)), fun z hz hzi ↦ ?_⟩
  rcases (hne.1 hzi).lt_or_gt with hneg | hpos
  · rw [hhalf, ← φp.coord.symm_apply_apply (φp.negativeExtend fun _ ↦ -(δ / 2))]
    refine hd (Metric.ball 0 r ∩ {z | z i < 0})
      ((convex_ball _ _).inter (convex_halfSpace_lt hproj 0)).isPreconnected
      (fun z hz ↦ ⟨mem_ball_zero_iff.1 hz.1, hne.2 (ne_of_lt hz.2)⟩) z
      ⟨mem_ball_zero_iff.2 hz, hneg⟩ _ ⟨mem_ball_zero_iff.2 (hpt hp2).1, ?_⟩
    rw [mem_ofPred_eq, hcoord]
    linarith
  · rw [← φp.coord.symm_apply_apply (φp.negativeExtend fun _ ↦ δ / 2)]
    refine hd (Metric.ball 0 r ∩ {z | 0 < z i})
      ((convex_ball _ _).inter (convex_halfSpace_gt hproj 0)).isPreconnected
      (fun z hz ↦ ⟨mem_ball_zero_iff.1 hz.1, hne.2 (ne_of_gt hz.2)⟩) z
      ⟨mem_ball_zero_iff.2 hz, hpos⟩ _ ⟨mem_ball_zero_iff.2 (hpt hp1).1, ?_⟩
    rw [mem_ofPred_eq, hcoord]
    linarith

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [CompactSpace M] [T2Space M] in
/-- In a Morse chart at `p` with at least two negative weights, the points of a coordinate ball off
`W^s(p)` form a connected set. So a function locally constant off `W^s(p)` is constant there. -/
private theorem exists_forall_eq_of_one_lt_manifoldMorseIndex {p : M} (φp : MorseChart E f p)
    (hind : 1 < manifoldMorseIndex 𝓘(ℝ, E) f p) {r : ℝ} (hr : 0 < r) {d : M → ℝ}
    (hd : ∀ S : Set (Fin (Module.finrank ℝ E) → ℝ), IsPreconnected S →
      (∀ z ∈ S, ‖z‖ < r ∧ ¬∀ i, φp.weight i < 0 → z i = 0) → ∀ z ∈ S, ∀ z' ∈ S,
        d (φp.toChart.symm (φp.coord.symm z)) = d (φp.toChart.symm (φp.coord.symm z'))) :
    ∃ c, ∀ z : Fin (Module.finrank ℝ E) → ℝ, ‖z‖ < r → (¬∀ i, φp.weight i < 0 → z i = 0) →
      d (φp.toChart.symm (φp.coord.symm z)) = c := by
  -- The coordinates of negative weight are a surjection onto a space of dimension the index.
  set L : (Fin (Module.finrank ℝ E) → ℝ) →ₗ[ℝ] ({i // φp.weight i < 0} → ℝ) :=
    LinearMap.funLeft ℝ ℝ Subtype.val
  have hL {z : Fin (Module.finrank ℝ E) → ℝ} :
      z ∈ LinearMap.ker L ↔ ∀ i, φp.weight i < 0 → z i = 0 := by
    simp [L, funext_iff, LinearMap.funLeft_apply]
  have hrank : Module.finrank ℝ ((Fin (Module.finrank ℝ E) → ℝ) ⧸ LinearMap.ker L) =
      manifoldMorseIndex 𝓘(ℝ, E) f p := by
    rw [← φp.finrank_negativeWeight_fun]
    exact (L.quotKerEquivOfSurjective
      (LinearMap.funLeft_surjective_of_injective ℝ ℝ _ Subtype.val_injective)).finrank_eq
  have hpath := Submodule.isPathConnected_ball_zero_sdiff_of_one_lt_codim (F := LinearMap.ker L)
    (by rw [← Module.finrank_eq_rank, hrank]; exact_mod_cast hind) hr
  obtain ⟨z₀, hz₀⟩ := hpath.nonempty
  exact ⟨_, fun z hz hzi ↦ hd _ hpath.isConnected.isPreconnected
    (fun z hz ↦ ⟨mem_ball_zero_iff.1 hz.1, fun h ↦ hz.2 (hL.2 h)⟩) z
    ⟨mem_ball_zero_iff.2 hz, fun h ↦ hzi (hL.1 h)⟩ z₀ hz₀⟩

/-- Points `y` of `W^u(p)` close to `p`, on a trajectory from `p` to `q`: the candidate primitive
differs there from a local primitive `h` of `φ` by `v q - ∫ φ - h p`, with `∫ φ` the orbit integral
of the trajectory. -/
private theorem flowPrimitive_sub_eq (hf : IsMorse 𝓘(ℝ, E) f) {h v : M → ℝ} {N : Set M}
    (hh : IsPrimitiveOn φ.val h N) {p q y : M} (hpN : p ∈ N)
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q)
    (hyN : ∀ s, s ≤ 0 → hX.flow s y ∈ N) :
    hX.flowPrimitive φ v y - h y = v q - hX.orbitIntegral φ y - h p := by
  have hint := integrable_orbitIntegrand (hX := hX) hf φ y
  rw [flowPrimitive_of_mem_stableSet hy.2, orbitIntegral_def,
    ← intervalIntegral.integral_Iic_add_Ioi (b := 0) hint.integrableOn hint.integrableOn,
    integral_Iic_orbitIntegrand_of_isPrimitiveOn hf hh hpN hy.1 hyN]
  ring

/-- A property holding near a critical point `p` holds on a coordinate ball of a Morse chart at `p`,
on which `W^s(p)` is where the coordinates of negative weight vanish. -/
private theorem exists_pos_forall_norm_lt {p : M} (φp : MorseChart E f p)
    (hφp : ∀ y ∈ φp.toChart.source, φp.coord (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φp.toChart y (X y)) =
      fun i ↦ -(φp.weight i * φp.coord (φp.toChart y) i)) {P : M → Prop} (hP : ∀ᶠ y in 𝓝 p, P y) :
    ∃ r > 0, ∀ z : Fin (Module.finrank ℝ E) → ℝ, ‖z‖ < r →
      φp.coord.symm z ∈ φp.toChart.target ∧
      (φp.toChart.symm (φp.coord.symm z) ∈ hX.flow.stableSet p ↔
        ∀ i, φp.weight i < 0 → z i = 0) ∧
      P (φp.toChart.symm (φp.coord.symm z)) := by
  obtain ⟨ε, hε, hstab⟩ := hX.exists_forall_mem_stableSet_iff φp hφp
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((φp.isOpen_preimage_coord_symm_target.eventually_mem
      φp.zero_mem_preimage_coord_symm_target).and
        (φp.tendsto_toChart_symm_coord_symm_nhds_zero.eventually hP))
  refine ⟨min r ε, lt_min hr hε, fun z hz ↦ ?_⟩
  obtain ⟨hzT, hzP⟩ := hball z (mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _)))
  have hcoord : φp.coord (φp.toChart (φp.toChart.symm (φp.coord.symm z))) = z := by
    rw [φp.toChart.right_inv hzT, φp.coord.apply_symm_apply]
  have h := hstab _ (φp.toChart.map_target hzT) (by
    rw [hcoord]
    exact hz.trans_le (min_le_right _ _))
  rw [hcoord] at h
  exact ⟨hzT, h, hzP⟩

/-- Close to a critical point `p` of index `1`, if the values at `p` obtained by integrating
backwards along the trajectories leaving `p` agree, the candidate primitive differs from a local
primitive `h` of `φ` by the same constant at all points of `W^u(p)` other than `p`. -/
private theorem exists_mem_nhds_forall_flowPrimitive_sub_eq (hf : IsMorse 𝓘(ℝ, E) f) {p : M}
    (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) {h v : M → ℝ} {N : Set M} (hh : IsPrimitiveOn φ.val h N)
    (hpN : p ∈ N)
    (hv : ∀ q₁ q₂, ∀ y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁,
      ∀ y₂ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₂, y₁ ≠ p → y₂ ≠ p →
        v q₁ - hX.orbitIntegral φ y₁ = v q₂ - hX.orbitIntegral φ y₂) :
    ∃ V ∈ 𝓝 p, ∀ y₁ ∈ V, ∀ y₂ ∈ V, y₁ ∈ hX.flow.unstableSet p → y₂ ∈ hX.flow.unstableSet p →
      y₁ ≠ p → y₂ ≠ p →
        hX.flowPrimitive φ v y₁ - h y₁ = hX.flowPrimitive φ v y₂ - h y₂ := by
  obtain ⟨V, hV, hVN⟩ :=
    hX.exists_mem_nhds_forall_flow_neg_mem_of_le hf hp (hh.isOpen.mem_nhds hpN)
  have hback {y : M} (hy : y ∈ V) (hyu : y ∈ hX.flow.unstableSet p) (s : ℝ) (hs : s ≤ 0) :
      hX.flow s y ∈ N := by
    simpa using hVN y hy (-s) (neg_nonneg.2 hs) (Flow.le_of_mem_unstableSet_of_antitone
      ((Flow.apply_mem_unstableSet_iff _ _).2 hyu) hX.mdifferentiable.continuous.continuousAt
      (hX.antitone_flow _))
  refine ⟨V, hV, fun y₁ hy₁ y₂ hy₂ hu₁ hu₂ hne₁ hne₂ ↦ ?_⟩
  obtain ⟨q₁, -, hq₁⟩ := hX.exists_mem_stableSet y₁
  obtain ⟨q₂, -, hq₂⟩ := hX.exists_mem_stableSet y₂
  rw [flowPrimitive_sub_eq hf hh hpN ⟨hu₁, hq₁⟩ (hback hy₁ hu₁),
    flowPrimitive_sub_eq hf hh hpN ⟨hu₂, hq₂⟩ (hback hy₂ hu₂),
    hv q₁ q₂ y₁ ⟨hu₁, hq₁⟩ y₂ ⟨hu₂, hq₂⟩ hne₁ hne₂]

/-- Near a critical point `p`, let the candidate primitive be a primitive of `φ` near the points off
`W^s(p)`, and let `h` be a primitive of `φ` near `p`. Then the two differ by a constant off
`W^s(p)`; at index `1`, this uses that they differ by the same constant along the two trajectories
leaving `p`. At index `0` there are no points off `W^s(p)`, and any constant `c₀` will do. -/
private theorem exists_eventually_flowPrimitive_eq_add_const (hf : IsMorse 𝓘(ℝ, E) f) {p : M}
    (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) {h v : M → ℝ} {N : Set M} (hh : IsPrimitiveOn φ.val h N)
    (hpN : p ∈ N)
    (hv : ∀ᶠ y in 𝓝 p, y ∉ hX.flow.stableSet p → IsPrimitiveNear φ (hX.flowPrimitive φ v) y)
    (hv1 : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 → ∀ q₁ q₂,
      ∀ y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁,
      ∀ y₂ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₂, y₁ ≠ p → y₂ ≠ p →
        v q₁ - hX.orbitIntegral φ y₁ = v q₂ - hX.orbitIntegral φ y₂) (c₀ : ℝ) :
    ∃ c, (manifoldMorseIndex 𝓘(ℝ, E) f p = 0 → c = c₀) ∧
      ∀ᶠ y in 𝓝 p, y ∉ hX.flow.stableSet p → hX.flowPrimitive φ v y = h y + c := by
  obtain ⟨φp, hφp⟩ := hX.exists_morseChart p hp
  obtain ⟨r, hr, hball⟩ :=
    exists_pos_forall_norm_lt (hX := hX) φp hφp (hv.and (hh.isOpen.mem_nhds hpN))
  set d : M → ℝ := fun y ↦ hX.flowPrimitive φ v y - h y with hdef
  -- The difference is constant on the image of every connected set of coordinates off `W^s(p)`.
  have hd (S : Set (Fin (Module.finrank ℝ E) → ℝ)) (hS : IsPreconnected S)
      (hSr : ∀ z ∈ S, ‖z‖ < r ∧ ¬∀ i, φp.weight i < 0 → z i = 0) (z) (hz : z ∈ S)
      (z') (hz' : z' ∈ S) :
      d (φp.toChart.symm (φp.coord.symm z)) = d (φp.toChart.symm (φp.coord.symm z')) := by
    refine sub_eq_sub_of_isPreconnected hh (hS.image (fun z ↦ φp.toChart.symm (φp.coord.symm z))
      (φp.toChart.continuousOn_symm.comp
        φp.coord.symm.toLinearMap.continuous_of_finiteDimensional.continuousOn
        fun z hz ↦ (hball z (hSr z hz).1).1)) ?_ ?_ (mem_image_of_mem _ hz) (mem_image_of_mem _ hz')
    · rintro _ ⟨u, hu, rfl⟩
      exact (hball u (hSr u hu).1).2.2.2
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨-, hs, hn, -⟩ := hball u (hSr u hu).1
      exact hn fun h ↦ (hSr u hu).2 (hs.1 h)
  -- So it is constant on all of the ball off `W^s(p)`.
  obtain ⟨c, hc0, hc⟩ : ∃ c, (manifoldMorseIndex 𝓘(ℝ, E) f p = 0 → c = c₀) ∧
      ∀ z : Fin (Module.finrank ℝ E) → ℝ, ‖z‖ < r → (¬∀ i, φp.weight i < 0 → z i = 0) →
        d (φp.toChart.symm (φp.coord.symm z)) = c := by
    rcases Nat.lt_trichotomy (manifoldMorseIndex 𝓘(ℝ, E) f p) 1 with h0 | h1 | h2
    · refine ⟨c₀, fun _ ↦ rfl, fun z _ hz ↦ absurd (fun i hi ↦ ?_) hz⟩
      rw [φp.manifoldMorseIndex_eq_ncard_weight_neg, Nat.lt_one_iff,
        ncard_eq_zero (toFinite _)] at h0
      exact absurd (h0 ▸ hi : i ∈ (∅ : Set _)) (notMem_empty i)
    · obtain ⟨V, hV, hVd⟩ :=
        exists_mem_nhds_forall_flowPrimitive_sub_eq hf hp hh hpN (hv1 h1)
      obtain ⟨c, hc⟩ := exists_forall_eq_of_manifoldMorseIndex_eq_one φp hφp h1 hr hd hV hVd
      exact ⟨c, fun h0 ↦ by omega, hc⟩
    · obtain ⟨c, hc⟩ := exists_forall_eq_of_one_lt_manifoldMorseIndex φp h2 hr hd
      exact ⟨c, fun h0 ↦ by omega, hc⟩
  refine ⟨c, hc0, ?_⟩
  filter_upwards [φp.eventually_mem_source_norm_coord_lt hr] with y ⟨hy, hyr⟩ hys
  have hyz : φp.toChart.symm (φp.coord.symm (φp.coord (φp.toChart y))) = y := by
    rw [φp.coord.symm_apply_apply, φp.toChart.left_inv hy]
  have hcy := hc _ hyr fun hi ↦ hys (hyz ▸ (hball _ hyr).2.1.2 hi)
  rw [hyz, hdef, sub_eq_iff_eq_add'] at hcy
  exact hcy

/-- **Extending the primitive over a critical point.** Let `φ` be a closed `1`-form, `p` a critical
point, and suppose that the candidate primitive with values `v` is a primitive of `φ` near the
critical points below `p`. If `p` has index `1`, suppose also that the values at `p` obtained by
integrating backwards along the two trajectories leaving `p` agree. Then there is a value `κ` at
`p` for which the candidate primitive is a primitive of `φ` near `p`. If `p` has index `0`, any
value will do. -/
private theorem exists_forall_isPrimitiveNear (hf : IsMorse 𝓘(ℝ, E) f) (hφ : mextDeriv φ.val = 0)
    {p : M} (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) {v : M → ℝ}
    (hv : ∀ q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → f q < f p →
      IsPrimitiveNear φ (hX.flowPrimitive φ v) q)
    (hv1 : manifoldMorseIndex 𝓘(ℝ, E) f p = 1 → ∀ q₁ q₂,
      ∀ y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁,
      ∀ y₂ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₂, y₁ ≠ p → y₂ ≠ p →
        v q₁ - hX.orbitIntegral φ y₁ = v q₂ - hX.orbitIntegral φ y₂) :
    ∃ κ, (manifoldMorseIndex 𝓘(ℝ, E) f p = 0 → κ = v p) ∧
      ∀ w : M → ℝ, (∀ q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → f q < f p → w q = v q) → w p = κ →
        IsPrimitiveNear φ (hX.flowPrimitive φ w) p := by
  obtain ⟨h, N, hpN, hh⟩ := forall_exists_isPrimitiveOn le_rfl
    (φ.isSmoothForm.of_le (by simp)) hφ p
  have hN := hh.isOpen.mem_nhds hpN
  have hloc := eventually_forall_flow_mem_and_exists_mem_stableSet (hX := hX) hf hp hN
  -- The points close to `p` off `W^s(p)` flow to critical points below `p`.
  have hoff : ∀ᶠ y in 𝓝 p, y ∉ hX.flow.stableSet p →
      IsPrimitiveNear φ (hX.flowPrimitive φ v) y := hloc.mono fun y hy hys ↦ by
    obtain ⟨q, hq, hqp, hyq⟩ := hy.2 hys
    obtain ⟨t, ht⟩ := ((Flow.mem_stableSet.1 hyq).eventually_mem
      ((isOpen_setOf_isPrimitiveNear _).mem_nhds (hv q hq hqp))).exists
    exact isPrimitiveNear_of_flow hf hφ ht
  obtain ⟨c, hc0, hc⟩ :=
    exists_eventually_flowPrimitive_eq_add_const hf hp hh hpN hoff hv1 (v p - h p)
  refine ⟨h p + c, fun h0 ↦ by rw [hc0 h0]; ring, fun w hwv hwp ↦
    (isPrimitiveNear_iff hh hpN).2 ⟨c, ?_⟩⟩
  filter_upwards [hloc, hc] with y hy hyc
  by_cases hys : y ∈ hX.flow.stableSet p
  · rw [flowPrimitive_of_mem_stableSet hys, hwp,
      integral_Ioi_orbitIntegrand_of_isPrimitiveOn hf hh hpN hys (hy.1 hys)]
    ring
  · obtain ⟨q, hq, hqp, hyq⟩ := hy.2 hys
    rw [← hyc hys, flowPrimitive_of_mem_stableSet hyq, flowPrimitive_of_mem_stableSet hyq,
      hwv q hq hqp]

/-! ### Closed forms with prescribed integrals -/

/-- Under the Morse–Smale condition, the trajectories leaving a critical point of index `1` end at
critical points of index `0`. -/
private theorem IsMorseSmale.manifoldMorseIndex_eq_zero_of_mem (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) {p q y : M} (hp : manifoldMorseIndex 𝓘(ℝ, E) f p = 1)
    (hy : y ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q) (hyp : y ≠ p) :
    manifoldMorseIndex 𝓘(ℝ, E) f q = 0 := by
  have hpq : p ≠ q := fun he ↦ hyp (hX.eq_of_mem_unstableSet_inter_stableSet (he ▸ hy))
  have := h.manifoldMorseIndex_lt hf hpq ⟨y, hy⟩
  omega

/-- **Extending the primitive level by level.** If the values `a` at the critical points of index
`0` are compatible with the integrals of the closed form `φ` along the trajectories leaving the
critical points of index `1`, then for every level `c` there are values `v`, equal to `a` at index
`0`, for which the candidate primitive is a primitive of `φ` near the critical points below `c`. -/
private theorem exists_forall_isPrimitiveNear_of_lt (h : hX.IsMorseSmale) (hf : IsMorse 𝓘(ℝ, E) f)
    (hφ : mextDeriv φ.val = 0) {a : M → ℝ}
    (ha : ∀ p q₁ q₂, manifoldMorseIndex 𝓘(ℝ, E) f p = 1 → manifoldMorseIndex 𝓘(ℝ, E) f q₁ = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f q₂ = 0 →
      ∀ y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁,
      ∀ y₂ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₂,
        a q₁ - hX.orbitIntegral φ y₁ = a q₂ - hX.orbitIntegral φ y₂) (n : ℕ) :
    ∀ c, {q | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 ∧ f q < c}.ncard ≤ n →
      ∃ v : M → ℝ, (∀ q, manifoldMorseIndex 𝓘(ℝ, E) f q = 0 → v q = a q) ∧
        ∀ q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → f q < c →
          IsPrimitiveNear φ (hX.flowPrimitive φ v) q := by
  classical
  have hfin (c : ℝ) : {q | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 ∧ f q < c}.Finite :=
    hf.finite_setOf_mfderiv_eq_zero.subset fun q hq ↦ hq.1
  induction n with
  | zero =>
    intro c hc
    have hempty := (ncard_eq_zero (hfin c)).1 (Nat.le_zero.1 hc)
    exact ⟨a, fun _ _ ↦ rfl, fun q hq hqc ↦
      absurd (hempty ▸ ⟨hq, hqc⟩ : q ∈ (∅ : Set M)) (notMem_empty q)⟩
  | succ n ih =>
    intro c hc
    rcases {q | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 ∧ f q < c}.eq_empty_or_nonempty with he | hne
    · exact ih c (by simp [he])
    -- Let `m` be a highest critical point below `c`, and take values for the ones below `m`.
    obtain ⟨m, hm, hmax⟩ := (hfin c).exists_maximalFor f _ hne
    replace hmax {q : M} (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0) (hqc : f q < c) : f q ≤ f m :=
      not_lt.1 fun hlt ↦ (hmax ⟨hq, hqc⟩ hlt.le).not_gt hlt
    have hsub : {q | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 ∧ f q < f m} ⊆
        {q | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 ∧ f q < c} := fun q hq ↦ ⟨hq.1, hq.2.trans hm.2⟩
    obtain ⟨v, hva, hv⟩ := ih (f m)
      (Nat.lt_succ_iff.1 ((ncard_lt_ncard (hsub.ssubset_of_mem_notMem hm fun h' ↦ h'.2.false)
        (hfin c)).trans_le hc))
    have hstep (p : M) (hp : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f p = 0) (hpm : f p = f m) :=
      exists_forall_isPrimitiveNear hf hφ hp (fun q hq hqp ↦ hv q hq (hpm ▸ hqp))
        fun hp1 q₁ q₂ y₁ hy₁ y₂ hy₂ hne₁ hne₂ ↦ by
          have hq₁ := h.manifoldMorseIndex_eq_zero_of_mem hf hp1 hy₁ hne₁
          have hq₂ := h.manifoldMorseIndex_eq_zero_of_mem hf hp1 hy₂ hne₂
          rw [hva _ hq₁, hva _ hq₂]
          exact ha p q₁ q₂ hp1 hq₁ hq₂ y₁ hy₁ y₂ hy₂
    choose κ hκ0 hκ using hstep
    refine ⟨fun q ↦ if hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 ∧ f q = f m then κ q hq.1 hq.2 else v q,
      fun q hq0 ↦ ?_, fun q hq hqc ↦ ?_⟩
    · dsimp only
      split_ifs with hq
      · rw [hκ0 q hq.1 hq.2 hq0, hva q hq0]
      · exact hva q hq0
    · have hagree (q' : M) (hq' : f q' < f m) :
          (if hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q' = 0 ∧ f q' = f m then κ q' hq.1 hq.2 else v q') =
            v q' := dite_eq_right fun h' ↦ hq'.ne h'.2
      rcases (hmax hq hqc).lt_or_eq with hlt | heq
      · obtain ⟨U, hqU, hU⟩ := hv q hq hlt
        refine (isPrimitiveNear_iff hU hqU).2 ⟨0, ?_⟩
        exact (flowPrimitive_eventuallyEq (hX := hX) (fun q' _ hq' ↦ hagree q' hq') hlt).mono
          fun y hy ↦ hy.trans (add_zero _).symm
      · exact hκ q hq heq _ (fun q' _ hq' ↦ hagree q' (heq ▸ hq')) (dite_eq_left ⟨hq, heq⟩)

/-- **Index-one trajectories decide the exactness of closed `1`-forms.** Let `X` be a
Morse–Smale pseudo-gradient adapted to a Morse function on a compact manifold, `φ` a closed
`1`-form and `a` a function on the critical points of index `0`. Suppose that, for every critical
point `p` of index `1` and any two trajectories leaving `p`, ending at `q₁` and `q₂`, the values
`a q₁ - ∫ φ` and `a q₂ - ∫ φ` obtained by integrating back to `p` agree. Then `φ` is the
differential of a function with values `a` at the critical points of index `0`. -/
theorem IsMorseSmale.exists_mextDerivₗ_eq_of_forall_sub_orbitIntegral_eq (h : hX.IsMorseSmale)
    (hf : IsMorse 𝓘(ℝ, E) f) (hφ : mextDerivₗ 𝓘(ℝ, E) 1 φ = 0) {a : M → ℝ}
    (ha : ∀ p q₁ q₂, manifoldMorseIndex 𝓘(ℝ, E) f p = 1 → manifoldMorseIndex 𝓘(ℝ, E) f q₁ = 0 →
      manifoldMorseIndex 𝓘(ℝ, E) f q₂ = 0 →
      ∀ y₁ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₁,
      ∀ y₂ ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q₂,
        a q₁ - hX.orbitIntegral φ y₁ = a q₂ - hX.orbitIntegral φ y₂) :
    ∃ ψ : SmoothForm 𝓘(ℝ, E) M ℝ 0, mextDerivₗ 𝓘(ℝ, E) 0 ψ = φ ∧
      ∀ q, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0 → manifoldMorseIndex 𝓘(ℝ, E) f q = 0 →
        ψ.val q 0 = a q := by
  have hφ' : mextDeriv φ.val = 0 := by
    rw [← mextDerivₗ_apply, hφ, Submodule.coe_zero]
  obtain ⟨c, hc⟩ := (hf.finite_setOf_mfderiv_eq_zero.image f).bddAbove
  obtain ⟨v, hva, hv⟩ := exists_forall_isPrimitiveNear_of_lt h hf hφ' ha _ (c + 1) le_rfl
  have hcrit (q : M) (hq : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f q = 0) :
      IsPrimitiveNear φ (hX.flowPrimitive φ v) q :=
    hv q hq ((hc (mem_image_of_mem f hq)).trans_lt (lt_add_one c))
  -- Every point flows to a critical point, so the candidate is a primitive everywhere.
  have hnear (x : M) : IsPrimitiveNear φ (hX.flowPrimitive φ v) x := by
    obtain ⟨q, hq, hxq⟩ := hX.exists_mem_stableSet x
    obtain ⟨t, ht⟩ := ((Flow.mem_stableSet.1 hxq).eventually_mem
      ((isOpen_setOf_isPrimitiveNear _).mem_nhds (hcrit q hq))).exists
    exact isPrimitiveNear_of_flow hf hφ' ht
  have hsmooth : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (hX.flowPrimitive φ v) := fun x ↦ by
    obtain ⟨g, hg, U, hxU, hU⟩ :=
      exists_contMDiff_isPrimitiveOn (r := ⊤) le_top φ.isSmoothForm hφ' x
    obtain ⟨c, hc⟩ := (isPrimitiveNear_iff hU hxU).1 (hnear x)
    exact ((hg x).add contMDiffAt_const).congr_of_eventuallyEq hc
  let G : C^∞⟮𝓘(ℝ, E), M; ℝ⟯ := ⟨_, hsmooth⟩
  refine ⟨SmoothForm.ofFunction G, Subtype.ext (funext fun x ↦ ?_), fun q hq hq0 ↦ ?_⟩
  · obtain ⟨U, hxU, hU⟩ := hnear x
    rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction]
    exact hU.mextDeriv_eq x hxU
  · -- At a critical point the integral over the constant orbit vanishes.
    obtain ⟨U, hqU, hU⟩ := hcrit q hq
    have hqs := hX.mem_stableSet_self (mem_criticalPoints_iff_mfderiv_eq_zero.2 hq)
    have h0 := integral_Ioi_orbitIntegrand_of_isPrimitiveOn (hX := hX) hf hU hqU hqs
      fun s _ ↦ by rwa [hX.flow_apply_of_mfderiv_eq_zero hq]
    rw [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply]
    exact (flowPrimitive_of_mem_stableSet hqs).trans (by rw [h0, sub_self, sub_zero, hva q hq0])

end IsAdaptedPseudoGradient

end TauCeti
