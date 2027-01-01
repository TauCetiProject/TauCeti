/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.PseudoGradient.Existence
public import TauCeti.Geometry.Manifold.Morse.Bott.Flow
public import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
public import TauCeti.Dynamics.Flow.Stable
import TauCeti.Dynamics.Flow.ConnectingOrbit
import TauCeti.Dynamics.Flow.Lyapunov
import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.Morse.CriticalPoints
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# The flow of an adapted pseudo-gradient

Let `f` be a Morse function on a compact boundaryless manifold and `X` a pseudo-gradient field
adapted to `f`. The flow of `X` decreases `f` along every non-constant orbit, its rest points are
the critical points of `f`, and every orbit converges to a critical point both forward and backward
in time. Consequently the manifold is the disjoint union of the stable sets `W^s(x)` of the
critical points `x`, and also of their unstable sets `W^u(x)`.

## Main declarations

* `TauCeti.IsAdaptedPseudoGradient.flow`: the flow of an adapted pseudo-gradient on a compact
  manifold, which is its flow as a pseudo-gradient adapted in the Morse–Bott sense
  (`TauCeti.IsAdaptedPseudoGradient.isBottAdaptedPseudoGradient_flow`).
* `TauCeti.IsAdaptedPseudoGradient.contMDiff_flow_uncurry`,
  `TauCeti.IsAdaptedPseudoGradient.contMDiff_flow_neg_fst` and
  `TauCeti.IsAdaptedPseudoGradient.flowDiffeomorph`: the flow and the backward flow are smooth in
  time and space, and the time-`t` map is a diffeomorphism.
* `TauCeti.IsAdaptedPseudoGradient.neg_flow`: the flow of `-X` is the reversed flow, so the unstable
  sets of `X` are the stable sets of `-X` and conversely, and the two flows have the same orbits
  (`TauCeti.IsAdaptedPseudoGradient.exists_neg_flow_eq_iff`).
* `TauCeti.IsAdaptedPseudoGradient.hasDerivAt_comp_flow`: the derivative of `f` along an orbit is
  `df(X)`.
* `TauCeti.IsAdaptedPseudoGradient.apply_flow_eq_sub`: where `df(X) = -1`, the flow lowers `f` at
  unit speed.
* `TauCeti.IsAdaptedPseudoGradient.joinedIn_flow`: a point is joined to its forward orbit within
  its sublevel.
* `TauCeti.IsAdaptedPseudoGradient.apply_le_apply_flow_neg`: moving a point back along the flow
  does not lower `f`.
* `TauCeti.IsAdaptedPseudoGradient.apply_le_of_mem_stableSet` and
  `TauCeti.IsAdaptedPseudoGradient.apply_le_of_mem_unstableSet`: a point of a stable set `W^s(z)`
  lies at or above the level of `z`, and a point of an unstable set `W^u(z)` at or below it.
* `TauCeti.IsAdaptedPseudoGradient.flow_apply_of_mfderiv_eq_zero`: critical points are rest points.
* `TauCeti.IsAdaptedPseudoGradient.mfderiv_flow_ne_zero`: so the orbit of a regular point consists
  of regular points.
* `TauCeti.IsAdaptedPseudoGradient.strictAnti_flow_of_mfderiv_ne_zero` and
  `TauCeti.IsAdaptedPseudoGradient.apply_flow_lt_of_isRegularValue`: `f` strictly decreases along
  the orbit of a regular point, so an orbit through a regular level lies below it at positive times.
* `TauCeti.IsAdaptedPseudoGradient.flow_eq_self_of_apply_flow_eq`: so a point of an orbit on the
  level of its start is the start; `TauCeti.IsAdaptedPseudoGradient.apply_flow_lt_of_flow_ne`: so
  `f` is a strict Lyapunov function of the flow.
* `TauCeti.IsAdaptedPseudoGradient.flow_apply_eq_of_isMIntegralCurve`: every integral curve is an
  orbit, and `TauCeti.IsAdaptedPseudoGradient.eqOn_flow_of_isMIntegralCurveOn`: so is every
  integral curve on an open interval, on that interval;
  `TauCeti.IsAdaptedPseudoGradient.eqOn_flow_of_isMIntegralCurveOn_Iio` and
  `TauCeti.IsAdaptedPseudoGradient.eqOn_flow_of_isMIntegralCurveOn_Ioi` are the versions for
  open half-lines.
* `TauCeti.IsAdaptedPseudoGradient.isMIntegralCurve_flow_mul` and
  `TauCeti.IsAdaptedPseudoGradient.flow_mul_eq_of_isMIntegralCurve`: the integral curves of a
  constant multiple `a • X` are the orbits of `X` run at speed `a`.
* `TauCeti.IsAdaptedPseudoGradient.mem_unstableSet_inter_stableSet_of_isMIntegralCurve`: an
  integral curve from `p` to `q` is the orbit of a point of `W^u(p) ∩ W^s(q)`.
* `TauCeti.IsAdaptedPseudoGradient.exists_tendsto_atTop` and
  `TauCeti.IsAdaptedPseudoGradient.exists_tendsto_atBot`: every orbit converges to a critical point
  forward, respectively backward, in time.
* `TauCeti.IsAdaptedPseudoGradient.eventually_atBot_eqOn_flow_of_tendsto_snd`,
  `TauCeti.IsAdaptedPseudoGradient.eventually_atTop_eqOn_flow_of_tendsto_snd`,
  `TauCeti.IsAdaptedPseudoGradient.exists_tendsto_atBot_of_tendsto_snd` and
  `TauCeti.IsAdaptedPseudoGradient.exists_tendsto_atTop_of_tendsto_snd`: for an integral curve of a
  field on a product `M × F'` whose base component converges to a point `v`, near which the space
  component of the field is `X`, the space component near `∓∞` is an orbit of `X`, and the curve
  tends to `(p, v)` for a critical point `p` of `f`.
* `TauCeti.IsAdaptedPseudoGradient.exists_mem_unstableSet_inter_stableSet_of_apply_flow_lt`: a point
  of `W^u(p)` whose orbit passes below a level `c ≤ f p` lies on a trajectory from `p` to a
  critical point below `c`.
* `TauCeti.IsAdaptedPseudoGradient.mem_stableSet_of_forall_mem` and
  `TauCeti.IsAdaptedPseudoGradient.mem_unstableSet_of_forall_mem`: an orbit trapped in a closed set
  whose only critical point is `x` converges to `x`.
* `TauCeti.IsAdaptedPseudoGradient.eq_of_mem_unstableSet_inter_stableSet`: an orbit converging to
  the same point in both directions of time is that point.
* `TauCeti.IsAdaptedPseudoGradient.apply_lt_of_mem_unstableSet_inter_stableSet`: for
  pseudo-gradients `X₀` and `X₁` of `f` and `g`, a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)` at which
  `f` and `g` agree forces `g q < f p`, unless it is `p = q`.
* `TauCeti.IsAdaptedPseudoGradient.exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet` and
  `TauCeti.IsAdaptedPseudoGradient.exists_mem_unstableSet_inter_stableSet_of_mem_stableSet`: a point
  of `W^u(p)` other than `p` lies on a trajectory from `p`, and a point of `W^s(r)` other than `r`
  on a trajectory to `r`.
* `TauCeti.IsAdaptedPseudoGradient.iUnion_stableSet` and
  `TauCeti.IsAdaptedPseudoGradient.iUnion_unstableSet`: the stable sets of the critical points
  cover the manifold, and so do their unstable sets. Together with
  `Flow.disjoint_stableSet` and `Flow.disjoint_unstableSet`, these are the
  partitions `M = ⊔ₓ W^s(x) = ⊔ₓ W^u(x)` over the critical points.
* `TauCeti.IsAdaptedPseudoGradient.exists_mem_stableSet` and
  `TauCeti.IsAdaptedPseudoGradient.exists_mem_unstableSet`: every point lies on the stable set of a
  critical point, and on the unstable set of one.
* `TauCeti.IsAdaptedPseudoGradient.mem_closure_orbit_iff`: the critical points in the closure of a
  trajectory are its two limits.
* `TauCeti.IsAdaptedPseudoGradient.stableSet_eq_singleton_of_lt` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_singleton_of_lt`: the stable set of a strict
  maximum, and the unstable set of a strict minimum, is a point.
* `TauCeti.IsAdaptedPseudoGradient.stableSet_eq_compl_of_critical_eq_or_eq` and
  `TauCeti.IsAdaptedPseudoGradient.unstableSet_eq_compl_of_critical_eq_or_eq`: with at most two
  critical points, one of which has a trivial stable (respectively unstable) set, the stable
  (respectively unstable) set of the other is the rest of the manifold.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Proposition 2.1.6 and Section 2.1.
-/

public section

open Filter Function Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T2Space M]
  {f : M → ℝ} {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}

namespace IsAdaptedPseudoGradient

omit [FiniteDimensional ℝ E] in
/-- An adapted pseudo-gradient on a compact boundaryless manifold is complete. -/
theorem isCompleteVectorField (hX : IsAdaptedPseudoGradient f X) :
    IsCompleteVectorField X :=
  hX.isBottAdaptedPseudoGradient.isCompleteVectorField

/-- The flow of an adapted pseudo-gradient on a compact boundaryless manifold. -/
noncomputable def flow (hX : IsAdaptedPseudoGradient f X) : Flow ℝ M :=
  globalFlow X (hX.contMDiff.of_le (by simp)) hX.isCompleteVectorField

variable (hX : IsAdaptedPseudoGradient f X)

/-- The flow at time `t` is the maximal integral curve of the pseudo-gradient at time `t`. -/
theorem flow_apply (t : ℝ) (y : M) : hX.flow t y = maximalIntegralCurve X y t := by
  rw [flow, globalFlow_apply]

/-- The flow of an adapted pseudo-gradient is the maximal flow of the field. -/
theorem flowOf_eq_flow (t : ℝ) (y : M) : flowOf X t y = hX.flow t y := by
  rw [flowOf_apply, hX.flow_apply]

/-- The flow of a pseudo-gradient adapted to a Morse function is its flow as a pseudo-gradient
adapted in the Morse–Bott sense. -/
@[simp]
theorem isBottAdaptedPseudoGradient_flow : hX.isBottAdaptedPseudoGradient.flow = hX.flow := by
  ext t y
  rw [hX.flow_apply, IsBottAdaptedPseudoGradient.flow_apply]

/-- The orbits of the flow are integral curves of the pseudo-gradient. -/
theorem isMIntegralCurve_flow (y : M) : IsMIntegralCurve (fun t ↦ hX.flow t y) X :=
  hX.isBottAdaptedPseudoGradient_flow ▸ hX.isBottAdaptedPseudoGradient.isMIntegralCurve_flow y

/-- The flow of an adapted pseudo-gradient is smooth in time and space. -/
theorem contMDiff_flow_uncurry :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M ↦ hX.flow p.1 p.2 :=
  contMDiff_globalFlow_uncurry hX.isCompleteVectorField (n := ⊤) le_top
    hX.contMDiff

/-- The backward flow `(t, y) ↦ Φ^{-t}(y)` of an adapted pseudo-gradient is smooth in time and
space. -/
theorem contMDiff_flow_neg_fst :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × M ↦ hX.flow (-p.1) p.2 :=
  hX.contMDiff_flow_uncurry.comp (contMDiff_fst.neg.prodMk contMDiff_snd)

/-- For a fixed time `t`, the time-`t` map of the flow is smooth. -/
theorem contMDiff_flow_apply (t : ℝ) : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (hX.flow t) :=
  hX.isBottAdaptedPseudoGradient_flow ▸ hX.isBottAdaptedPseudoGradient.contMDiff_flow_apply t

/-- The time-`t` map of the flow of an adapted pseudo-gradient, as a diffeomorphism. Its inverse
is the time-`(-t)` map. -/
noncomputable def flowDiffeomorph (t : ℝ) :
    M ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ M :=
  hX.isBottAdaptedPseudoGradient.flowDiffeomorph t

/-- The time-`t` diffeomorphism of the flow is the one of the flow as a pseudo-gradient adapted in
the Morse–Bott sense. -/
@[simp]
theorem isBottAdaptedPseudoGradient_flowDiffeomorph (t : ℝ) :
    hX.isBottAdaptedPseudoGradient.flowDiffeomorph t = hX.flowDiffeomorph t := by
  rw [flowDiffeomorph]

/-- The diffeomorphism `flowDiffeomorph t` is the time-`t` map of the flow. -/
@[simp]
theorem flowDiffeomorph_apply (t : ℝ) (y : M) : hX.flowDiffeomorph t y = hX.flow t y := by
  rw [flowDiffeomorph, IsBottAdaptedPseudoGradient.flowDiffeomorph_apply,
    isBottAdaptedPseudoGradient_flow]

/-- The inverse of `flowDiffeomorph t` is the time-`(-t)` map of the flow. -/
@[simp]
theorem flowDiffeomorph_symm_apply (t : ℝ) (y : M) :
    (hX.flowDiffeomorph t).symm y = hX.flow (-t) y := by
  rw [flowDiffeomorph, IsBottAdaptedPseudoGradient.flowDiffeomorph_symm_apply,
    isBottAdaptedPseudoGradient_flow]

/-- **The flow preserves the pseudo-gradient.** The derivative of the time-`t` map of the flow
carries `X y` to `X` at the image of `y`. -/
theorem mfderiv_flow_apply_self (t : ℝ) (y : M) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (hX.flow t) y (X y) = X (hX.flow t y) :=
  mfderiv_globalFlow_apply_self _ hX.isCompleteVectorField t y

/-- The derivative of `f` along an orbit of the flow is `df(X)`. -/
theorem hasDerivAt_comp_flow (y : M) (t : ℝ) :
    HasDerivAt (fun s ↦ f (hX.flow s y)) (mvfderiv 𝓘(ℝ, E) f (hX.flow t y) (X (hX.flow t y))) t :=
  Manifold.hasDerivAt_comp_curve (γ := fun s ↦ hX.flow s y) (hX.mdifferentiable _)
    (hX.isMIntegralCurve_flow y t)

/-- `f` is antitone along every orbit of the flow. -/
theorem antitone_flow (y : M) : Antitone fun t ↦ f (hX.flow t y) :=
  hX.isBottAdaptedPseudoGradient_flow ▸ hX.isBottAdaptedPseudoGradient.antitone_flow y

/-- A point is joined to the points of its forward orbit within its sublevel. -/
theorem joinedIn_flow (x : M) {t : ℝ} (ht : 0 ≤ t) :
    JoinedIn {y | f y ≤ f x} x (hX.flow t x) := by
  refine JoinedIn.ofLine (f := fun s ↦ hX.flow (s * t) x) ?_ ?_ ?_ ?_
  · exact (hX.flow.continuous (continuous_id.mul continuous_const) continuous_const).continuousOn
  · simp
  · simp
  · rintro _ ⟨s, hs, rfl⟩
    simpa using hX.antitone_flow x (mul_nonneg hs.1 ht)

/-- **Unit-speed descent along the flow.** Let `df(X) = -1` at the points whose value lies in an
open interval `s`. If `f x` and `f x - t` lie in `s`, for `t` of either sign, then the flow for the
time `t` lowers the value of `x` by `t`. -/
theorem apply_flow_eq_sub {s : Set ℝ} (hs : IsOpen s) [hsc : s.OrdConnected]
    (hunit : ∀ x, f x ∈ s → mvfderiv 𝓘(ℝ, E) f x (X x) = -1) {x : M} {t : ℝ} (hx : f x ∈ s)
    (ht : f x - t ∈ s) : f (hX.flow t x) = f x - t := by
  have hf : Continuous f := hX.mdifferentiable.continuous
  have hsub : uIcc (f x) (f x - t) ⊆ s := hsc.uIcc_subset hx ht
  have h := (globalFlow_mem_and_apply_eq_sub (hX.contMDiff.of_le (by simp)) hX.isCompleteVectorField
    isOpen_univ (hs.preimage hf) (isClosed_univ.inter (isClosed_Icc.preimage hf))
    (fun y hy ↦ hsub hy.2) hunit ⟨mem_univ x, left_mem_uIcc⟩ right_mem_uIcc t right_mem_uIcc).2
  rwa [globalFlow_apply, ← hX.flow_apply] at h

/-- For `t ≥ 0`, moving a point back along the flow for the time `t` does not lower `f`. -/
theorem apply_le_apply_flow_neg {t : ℝ} (ht : 0 ≤ t) (y : M) : f y ≤ f (hX.flow (-t) y) := by
  simpa only [Flow.map_zero_apply] using hX.antitone_flow y (neg_nonpos.2 ht)

/-- A point of the stable set `W^s(z)` lies at or above the level of `z`, since `f` decreases along
its orbit, which converges to `z`. -/
theorem apply_le_of_mem_stableSet {y z : M} (hy : y ∈ hX.flow.stableSet z) : f z ≤ f y :=
  hX.isBottAdaptedPseudoGradient.apply_le_of_mem_stableSet
    (hX.isBottAdaptedPseudoGradient_flow.symm ▸ hy)

/-- A point of the unstable set `W^u(z)` lies at or below the level of `z`, since `f` decreases
along its orbit, which converges to `z` backward in time. -/
theorem apply_le_of_mem_unstableSet {y z : M} (hy : y ∈ hX.flow.unstableSet z) : f y ≤ f z :=
  hX.isBottAdaptedPseudoGradient.apply_le_of_mem_unstableSet
    (hX.isBottAdaptedPseudoGradient_flow.symm ▸ hy)

/-- Critical points of `f` are rest points of the flow. -/
theorem flow_apply_of_mfderiv_eq_zero {x : M} (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) (t : ℝ) :
    hX.flow t x = x :=
  hX.isBottAdaptedPseudoGradient_flow ▸
    hX.isBottAdaptedPseudoGradient.flow_apply_of_mfderiv_eq_zero hx t

/-- The orbit of a regular point consists of regular points: critical points are rest points. -/
theorem mfderiv_flow_ne_zero {y : M} (hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) (t : ℝ) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f (hX.flow t y) ≠ 0 :=
  hX.isBottAdaptedPseudoGradient_flow ▸ hX.isBottAdaptedPseudoGradient.mfderiv_flow_ne_zero hy t

/-- **`f` strictly decreases along the orbit of a regular point.** The orbit of a regular point
of `f` consists of regular points, along which `f` strictly decreases. -/
theorem strictAnti_flow_of_mfderiv_ne_zero {y : M} (hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y ≠ 0) :
    StrictAnti fun t ↦ f (hX.flow t y) :=
  hX.isBottAdaptedPseudoGradient_flow ▸
    hX.isBottAdaptedPseudoGradient.strictAnti_flow_of_mfderiv_ne_zero hy

/-- **A point of an orbit on the level of its start is the start.** If the orbit of `y` returns to
the level of `y` at the time `t`, then `flow t y = y`: the orbit is constant at a critical point,
and `f` strictly decreases along it otherwise. -/
theorem flow_eq_self_of_apply_flow_eq {y : M} {t : ℝ} (h : f (hX.flow t y) = f y) :
    hX.flow t y = y := by
  by_cases hy : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0
  · rw [hX.flow_apply_of_mfderiv_eq_zero hy]
  · have h0 : t = 0 := (hX.strictAnti_flow_of_mfderiv_ne_zero hy).injective
      (by rw [h, Flow.map_zero_apply])
    rw [h0, Flow.map_zero_apply]

/-- **`f` is a strict Lyapunov function**: it decreases in positive time along the orbit of every
point that is moved. -/
theorem apply_flow_lt_of_flow_ne (y : M) (t : ℝ) (ht : 0 < t) (hy : hX.flow t y ≠ y) :
    f (hX.flow t y) < f y :=
  (by simpa only [Flow.map_zero_apply] using hX.antitone_flow y ht.le :
    f (hX.flow t y) ≤ f y).lt_of_ne fun h ↦ hy (hX.flow_eq_self_of_apply_flow_eq h)

/-- The orbit of a point on a regular level `f⁻¹(c)` lies strictly below that level at every
positive time. -/
theorem apply_flow_lt_of_isRegularValue {c : ℝ} (hc : IsRegularValue 𝓘(ℝ, E) 𝓘(ℝ) f c) (y : M)
    (hy : f y = c) (t : ℝ) (ht : 0 < t) : f (hX.flow t y) < c := by
  simpa [Flow.map_zero_apply, hy] using
    hX.strictAnti_flow_of_mfderiv_ne_zero (hc.mfderiv_ne_zero hy) ht

/-- **Integral curves are orbits.** Every integral curve of an adapted pseudo-gradient on a compact
boundaryless manifold is the orbit of its value at time `0`. -/
theorem flow_apply_eq_of_isMIntegralCurve {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) (t : ℝ) :
    hX.flow t (γ 0) = γ t :=
  globalFlow_eq_of_isMIntegralCurve _ hX.isCompleteVectorField hγ t

/-- **Integral curves on an open interval are orbits.** An integral curve of an adapted
pseudo-gradient on an open interval is, on that interval, the orbit of its value at any time
`t₀` of the interval, shifted by `t₀`. -/
theorem eqOn_flow_of_isMIntegralCurveOn {γ : ℝ → M} {a b t₀ : ℝ}
    (hγ : IsMIntegralCurveOn γ X (Ioo a b)) (ht₀ : t₀ ∈ Ioo a b) :
    EqOn γ (fun t ↦ hX.flow (t - t₀) (γ t₀)) (Ioo a b) :=
  isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless ht₀ (hX.contMDiff.of_le (by simp)) hγ
    ((((hX.isMIntegralCurve_flow (γ t₀)).comp_add (-t₀)).isMIntegralCurveOn _).congr fun t _ ↦ by
      simp [sub_eq_add_neg]) (by simp)

/-- **Integral curves on a left half-line are orbits up to any earlier time.** An integral curve of
an adapted pseudo-gradient on `(-∞, b)` is, up to any time `a < b`, the orbit of its value at `a`,
shifted by `a`. -/
theorem eqOn_flow_of_isMIntegralCurveOn_Iio {γ : ℝ → M} {a b : ℝ}
    (hγ : IsMIntegralCurveOn γ X (Iio b)) (hab : a < b) :
    EqOn γ (fun t ↦ hX.flow (t - a) (γ a)) (Iic a) := fun t (ht : t ≤ a) ↦
  hX.eqOn_flow_of_isMIntegralCurveOn (hγ.mono Ioo_subset_Iio_self) (a := t - 1)
    ⟨(sub_one_lt t).trans_le ht, hab⟩ ⟨sub_one_lt t, ht.trans_lt hab⟩

/-- **Integral curves on a right half-line are orbits from any later time on.** An integral curve
of an adapted pseudo-gradient on `(a, ∞)` is, from any time `b > a` on, the orbit of its value at
`b`, shifted by `b`. -/
theorem eqOn_flow_of_isMIntegralCurveOn_Ioi {γ : ℝ → M} {a b : ℝ}
    (hγ : IsMIntegralCurveOn γ X (Ioi a)) (hab : a < b) :
    EqOn γ (fun t ↦ hX.flow (t - b) (γ b)) (Ici b) := fun t (ht : b ≤ t) ↦
  hX.eqOn_flow_of_isMIntegralCurveOn (hγ.mono Ioo_subset_Ioi_self) (b := t + 1)
    ⟨hab, ht.trans_lt (lt_add_one t)⟩ ⟨hab.trans_le ht, lt_add_one t⟩

/-- **Rescaling time rescales the field.** For every `a : ℝ`, the orbit `t ↦ φ_{a t}(y)` run at
speed `a` is an integral curve of `a • X`. -/
theorem isMIntegralCurve_flow_mul (a : ℝ) (y : M) :
    IsMIntegralCurve (fun t ↦ hX.flow (a * t) y) (a • X) := by
  simpa only [Function.comp_def, mul_comm] using (hX.isMIntegralCurve_flow y).comp_mul a

/-- **Integral curves of a rescaled field are orbits run at the rescaled speed.** Every integral
curve `γ` of `a • X` satisfies `γ t = φ_{a t}(γ 0)`, where `φ` is the flow of `X`. For `a = 0`
both sides are constant. -/
theorem flow_mul_eq_of_isMIntegralCurve {a : ℝ} {γ : ℝ → M} (hγ : IsMIntegralCurve γ (a • X))
    (t : ℝ) : hX.flow (a * t) (γ 0) = γ t := by
  have hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent 1
      (fun x ↦ (⟨x, (a • X) x⟩ : TangentBundle 𝓘(ℝ, E) M)) :=
    (ContMDiff.const_smul_section (a := a) hX.contMDiff).of_le (by simp)
  have h := isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0) hv
    (hX.isMIntegralCurve_flow_mul a (γ 0)) hγ (by simp [hX.flow_apply])
  exact congrFun h t

/-- An integral curve of an adapted pseudo-gradient from `p` to `q` is the orbit of a point of
`W^u(p) ∩ W^s(q)`. -/
theorem mem_unstableSet_inter_stableSet_of_isMIntegralCurve {γ : ℝ → M} {p q : M}
    (hγ : IsMIntegralCurve γ X) (hp : Tendsto γ atBot (𝓝 p)) (hq : Tendsto γ atTop (𝓝 q)) :
    γ 0 ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet q ∧ γ = fun s ↦ hX.flow s (γ 0) := by
  have hflow : γ = fun s ↦ hX.flow s (γ 0) := funext fun s ↦
    (hX.flow_apply_eq_of_isMIntegralCurve hγ s).symm
  rw [hflow] at hp hq
  exact ⟨⟨Flow.mem_unstableSet.2 hp, Flow.mem_stableSet.2 hq⟩, hflow⟩

/-- A point along whose orbit `f` is constant is a critical point of `f`. -/
theorem mfderiv_eq_zero_of_forall_eq {z : M}
    (hz : ∀ t, f (hX.flow t z) = f z) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 :=
  hX.isBottAdaptedPseudoGradient.mfderiv_eq_zero_of_forall_eq fun t ↦ by
    rw [hX.isBottAdaptedPseudoGradient_flow]
    exact hz t

/-- A point with a nonempty stable set is a critical point of `f`: it is fixed by the flow. -/
theorem mfderiv_eq_zero_of_mem_stableSet {a y : M} (hy : y ∈ hX.flow.stableSet a) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 :=
  hX.isBottAdaptedPseudoGradient.mfderiv_eq_zero_of_mem_stableSet
    (hX.isBottAdaptedPseudoGradient_flow ▸ hy)

/-- A point with a nonempty unstable set is a critical point of `f`: it is fixed by the flow. -/
theorem mfderiv_eq_zero_of_mem_unstableSet {a y : M} (hy : y ∈ hX.flow.unstableSet a) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f a = 0 :=
  hX.isBottAdaptedPseudoGradient.mfderiv_eq_zero_of_mem_unstableSet
    (hX.isBottAdaptedPseudoGradient_flow ▸ hy)

/-- The target of an orbit is a critical point of `f`. -/
theorem mem_criticalPoints_of_mem_stableSet {a y : M} (hy : y ∈ hX.flow.stableSet a) :
    a ∈ criticalPoints 𝓘(ℝ, E) f :=
  mem_criticalPoints_iff_mfderiv_eq_zero.2 (hX.mfderiv_eq_zero_of_mem_stableSet hy)

/-- The source of an orbit is a critical point of `f`. -/
theorem mem_criticalPoints_of_mem_unstableSet {a y : M} (hy : y ∈ hX.flow.unstableSet a) :
    a ∈ criticalPoints 𝓘(ℝ, E) f :=
  mem_criticalPoints_iff_mfderiv_eq_zero.2 (hX.mfderiv_eq_zero_of_mem_unstableSet hy)

/-- **Every orbit converges forward in time to a critical point**, a special case of
`TauCeti.IsBottAdaptedPseudoGradient.exists_tendsto_atTop`. -/
theorem exists_tendsto_atTop (y : M) :
    ∃ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧ Tendsto (fun t ↦ hX.flow t y) atTop (𝓝 x) :=
  hX.isBottAdaptedPseudoGradient_flow ▸ hX.isBottAdaptedPseudoGradient.exists_tendsto_atTop y

/-- **Every orbit converges backward in time to a critical point**, a special case of
`TauCeti.IsBottAdaptedPseudoGradient.exists_tendsto_atBot`. -/
theorem exists_tendsto_atBot (y : M) :
    ∃ x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0 ∧ Tendsto (fun t ↦ hX.flow t y) atBot (𝓝 x) :=
  hX.isBottAdaptedPseudoGradient_flow ▸ hX.isBottAdaptedPseudoGradient.exists_tendsto_atBot y

section Prod

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {W : (z : M × F') → TangentSpace (𝓘(ℝ, E).prod 𝓘(ℝ, F')) z} {γ : ℝ → M × F'} {S : Set F'}
  {v : F'}

/-- **Near `-∞` a trajectory converging in the base follows the pseudo-gradient.** Let `γ` be an
integral curve of a vector field `W` on `M × F'` whose base component tends to `v` within a set `S`
at `-∞`. If near `v` in `S` the space component of `W` is `X`, then for every sufficiently negative
time `a` the space component of `γ` is, up to time `a`, the orbit of `(γ a).1` under the flow of
`X`. -/
theorem eventually_atBot_eqOn_flow_of_tendsto_snd
    (hWv : ∀ᶠ b in 𝓝[S] v, ∀ x, (W (x, b) : E × F').1 = X x) (hγ : IsMIntegralCurve γ W)
    (hv : Tendsto (fun s ↦ (γ s).2) atBot (𝓝[S] v)) :
    ∀ᶠ a in atBot, EqOn (fun s ↦ (γ s).1) (fun s ↦ hX.flow (s - a) (γ a).1) (Iic a) := by
  obtain ⟨b, hb⟩ := eventually_atBot.1 (hv.eventually hWv)
  have hc : IsMIntegralCurveOn (fun s ↦ (γ s).1) X (Iio b) :=
    (hγ.isMIntegralCurveOn _).map_of_mfderiv_eq (f := Prod.fst) (fun _ _ ↦ mdifferentiableAt_fst)
      fun s hs ↦ by rw [mfderiv_fst]; exact hb s (le_of_lt hs) (γ s).1
  filter_upwards [eventually_lt_atBot b] with a hab
  exact hX.eqOn_flow_of_isMIntegralCurveOn_Iio hc hab

/-- **Near `+∞` a trajectory converging in the base follows the pseudo-gradient.** Let `γ` be an
integral curve of a vector field `W` on `M × F'` whose base component tends to `v` within a set `S`
at `+∞`. If near `v` in `S` the space component of `W` is `X`, then for every sufficiently large
time `b` the space component of `γ` is, from time `b` on, the orbit of `(γ b).1` under the flow of
`X`. -/
theorem eventually_atTop_eqOn_flow_of_tendsto_snd
    (hWv : ∀ᶠ b in 𝓝[S] v, ∀ x, (W (x, b) : E × F').1 = X x) (hγ : IsMIntegralCurve γ W)
    (hv : Tendsto (fun s ↦ (γ s).2) atTop (𝓝[S] v)) :
    ∀ᶠ b in atTop, EqOn (fun s ↦ (γ s).1) (fun s ↦ hX.flow (s - b) (γ b).1) (Ici b) := by
  obtain ⟨a, ha⟩ := eventually_atTop.1 (hv.eventually hWv)
  have hc : IsMIntegralCurveOn (fun s ↦ (γ s).1) X (Ioi a) :=
    (hγ.isMIntegralCurveOn _).map_of_mfderiv_eq (f := Prod.fst) (fun _ _ ↦ mdifferentiableAt_fst)
      fun s hs ↦ by rw [mfderiv_fst]; exact ha s (le_of_lt hs) (γ s).1
  filter_upwards [eventually_gt_atTop a] with b hab
  exact hX.eqOn_flow_of_isMIntegralCurveOn_Ioi hc hab

include hX in
/-- **The backward limit of a trajectory converging in the base.** Let `γ` be an integral curve of
a vector field `W` on `M × F'` whose base component tends to `v` within a set `S` at `-∞`. If near
`v` in `S` the space component of `W` is a pseudo-gradient `X` adapted to `f`, then `γ` tends at
`-∞` to `(p, v)` for a critical point `p` of `f`. -/
theorem exists_tendsto_atBot_of_tendsto_snd
    (hWv : ∀ᶠ b in 𝓝[S] v, ∀ x, (W (x, b) : E × F').1 = X x) (hγ : IsMIntegralCurve γ W)
    (hv : Tendsto (fun s ↦ (γ s).2) atBot (𝓝[S] v)) :
    ∃ p ∈ criticalPoints 𝓘(ℝ, E) f, Tendsto γ atBot (𝓝 (p, v)) := by
  obtain ⟨a, ha⟩ := (hX.eventually_atBot_eqOn_flow_of_tendsto_snd hWv hγ hv).exists
  obtain ⟨p, hp, hlim⟩ := hX.exists_tendsto_atBot (γ a).1
  refine ⟨p, mem_criticalPoints_iff_mfderiv_eq_zero.2 hp, ?_⟩
  -- Up to time `a`, the space component runs along the orbit of `(γ a).1`, which tends to `p`.
  have hspace : Tendsto (fun s ↦ (γ s).1) atBot (𝓝 p) :=
    (hlim.comp (tendsto_atBot_add_const_right _ (-a) tendsto_id)).congr'
      ((eventually_le_atBot a).mono fun s hs ↦ (ha hs).symm)
  exact hspace.prodMk_nhds (hv.mono_right nhdsWithin_le_nhds)

include hX in
/-- **The forward limit of a trajectory converging in the base.** Let `γ` be an integral curve of
a vector field `W` on `M × F'` whose base component tends to `v` within a set `S` at `+∞`. If near
`v` in `S` the space component of `W` is a pseudo-gradient `X` adapted to `f`, then `γ` tends at
`+∞` to `(q, v)` for a critical point `q` of `f`. -/
theorem exists_tendsto_atTop_of_tendsto_snd
    (hWv : ∀ᶠ b in 𝓝[S] v, ∀ x, (W (x, b) : E × F').1 = X x) (hγ : IsMIntegralCurve γ W)
    (hv : Tendsto (fun s ↦ (γ s).2) atTop (𝓝[S] v)) :
    ∃ q ∈ criticalPoints 𝓘(ℝ, E) f, Tendsto γ atTop (𝓝 (q, v)) := by
  obtain ⟨b, hb⟩ := (hX.eventually_atTop_eqOn_flow_of_tendsto_snd hWv hγ hv).exists
  obtain ⟨q, hq, hlim⟩ := hX.exists_tendsto_atTop (γ b).1
  refine ⟨q, mem_criticalPoints_iff_mfderiv_eq_zero.2 hq, ?_⟩
  -- From time `b` on, the space component runs along the orbit of `(γ b).1`, which tends to `q`.
  have hspace : Tendsto (fun s ↦ (γ s).1) atTop (𝓝 q) :=
    (hlim.comp (tendsto_atTop_add_const_right _ (-b) tendsto_id)).congr'
      ((eventually_ge_atTop b).mono fun s hs ↦ (hb hs).symm)
  exact hspace.prodMk_nhds (hv.mono_right nhdsWithin_le_nhds)

end Prod

/-- A point of `W^u(p)` whose orbit passes below a level `c ≤ f p` lies on a trajectory from `p`
to a critical point `b ≠ p` below `c`. -/
theorem exists_mem_unstableSet_inter_stableSet_of_apply_flow_lt {p w : M}
    (hw : w ∈ hX.flow.unstableSet p) {t c : ℝ} (ht : f (hX.flow t w) < c)
    (hcp : c ≤ f p) :
    ∃ b, p ≠ b ∧ w ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet b ∧ f b < c := by
  obtain ⟨b, -, hb⟩ := hX.exists_tendsto_atTop w
  have hb : w ∈ hX.flow.stableSet b := Flow.mem_stableSet.2 hb
  have hfb : f b ≤ f (hX.flow t w) :=
    Flow.le_of_mem_stableSet_of_antitone ((Flow.apply_mem_stableSet_iff _ t).2 hb)
      hX.mdifferentiable.continuous.continuousAt (hX.antitone_flow _)
  exact ⟨b, by rintro rfl; linarith, ⟨hw, hb⟩, hfb.trans_lt ht⟩

/-- **An orbit trapped near a critical point converges to it.** If the forward orbit of `w` stays
in a closed set `K` whose only critical point of `f` is `x`, then the orbit
converges to `x`. -/
theorem mem_stableSet_of_forall_mem {x : M} {K : Set M} (hK : IsClosed K)
    (hKx : ∀ z ∈ K, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 → z = x) {w : M}
    (hw : ∀ t, 0 ≤ t → hX.flow t w ∈ K) : w ∈ hX.flow.stableSet x := by
  obtain ⟨z, hz, hlim⟩ := hX.exists_tendsto_atTop w
  rw [hKx z (hK.mem_of_tendsto hlim (eventually_atTop.2 ⟨0, hw⟩)) hz] at hlim
  exact Flow.mem_stableSet.2 hlim

/-- **An orbit trapped near a critical point in backward time converges to it.** If the backward
orbit of `w` stays in a closed set `K` whose only critical point of `f` is `x`,
then the orbit converges to `x` in backward time. -/
theorem mem_unstableSet_of_forall_mem {x : M} {K : Set M} (hK : IsClosed K)
    (hKx : ∀ z ∈ K, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f z = 0 → z = x) {w : M}
    (hw : ∀ t, t ≤ 0 → hX.flow t w ∈ K) : w ∈ hX.flow.unstableSet x := by
  obtain ⟨z, hz, hlim⟩ := hX.exists_tendsto_atBot w
  rw [hKx z (hK.mem_of_tendsto hlim (eventually_atBot.2 ⟨0, hw⟩)) hz] at hlim
  exact Flow.mem_unstableSet.2 hlim

/-- **A trajectory from a critical point back to itself is constant.** If the orbit of `y`
converges to the same point `x` in backward and in forward time, then `y = x`: the function `f`,
which decreases along the orbit, is constant on it, so `y` is a rest point. -/
theorem eq_of_mem_unstableSet_inter_stableSet {x y : M}
    (hy : y ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet x) : y = x := by
  have hf := hX.mdifferentiable
  have hval : ∀ z ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet x, f z = f x := fun z hz ↦
    le_antisymm (Flow.le_of_mem_unstableSet_of_antitone hz.1 hf.continuous.continuousAt
      (hX.antitone_flow z))
      (Flow.le_of_mem_stableSet_of_antitone hz.2 hf.continuous.continuousAt (hX.antitone_flow z))
  have hcrit := hX.mfderiv_eq_zero_of_forall_eq fun t ↦ by
    rw [hval _ ⟨(Flow.apply_mem_unstableSet_iff _ t).2 hy.1,
      (Flow.apply_mem_stableSet_iff _ t).2 hy.2⟩, hval y hy]
  have hlim := Flow.mem_stableSet.1 hy.2
  simp only [hX.flow_apply_of_mfderiv_eq_zero hcrit] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- A point of `W^u(p)` other than `p` lies on a trajectory from `p` to a critical point
`a ≠ p`. -/
theorem exists_mem_unstableSet_inter_stableSet_of_mem_unstableSet {p x : M}
    (hx : x ∈ hX.flow.unstableSet p) (hxp : x ≠ p) :
    ∃ a, p ≠ a ∧ x ∈ hX.flow.unstableSet p ∩ hX.flow.stableSet a := by
  obtain ⟨a, -, ha⟩ := hX.exists_tendsto_atTop x
  refine ⟨a, ?_, hx, Flow.mem_stableSet.2 ha⟩
  rintro rfl
  exact hxp (hX.eq_of_mem_unstableSet_inter_stableSet ⟨hx, Flow.mem_stableSet.2 ha⟩)

/-- A point of `W^s(r)` other than `r` lies on a trajectory from a critical point `b ≠ r` to `r`. -/
theorem exists_mem_unstableSet_inter_stableSet_of_mem_stableSet {r x : M}
    (hx : x ∈ hX.flow.stableSet r) (hxr : x ≠ r) :
    ∃ b, b ≠ r ∧ x ∈ hX.flow.unstableSet b ∩ hX.flow.stableSet r := by
  obtain ⟨b, -, hb⟩ := hX.exists_tendsto_atBot x
  refine ⟨b, ?_, Flow.mem_unstableSet.2 hb, hx⟩
  rintro rfl
  exact hxr (hX.eq_of_mem_unstableSet_inter_stableSet ⟨Flow.mem_unstableSet.2 hb, hx⟩)

/-- **A critical point is a constant trajectory from itself to itself**: it lies in its own unstable
and stable sets, since it is a rest point of the flow. -/
theorem mem_unstableSet_inter_stableSet_self {x : M} (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) :
    x ∈ hX.flow.unstableSet x ∩ hX.flow.stableSet x :=
  ⟨Flow.self_mem_unstableSet_iff.2 (hX.flow_apply_of_mfderiv_eq_zero hx),
    Flow.self_mem_stableSet_iff.2 (hX.flow_apply_of_mfderiv_eq_zero hx)⟩

/-- **The only trajectory from a critical point to itself is the constant one**:
`W^u(x) ∩ W^s(x) = {x}` for a critical point `x`. -/
theorem unstableSet_inter_stableSet_self {x : M} (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) :
    hX.flow.unstableSet x ∩ hX.flow.stableSet x = {x} :=
  eq_singleton_iff_unique_mem.2
    ⟨hX.mem_unstableSet_inter_stableSet_self hx,
      fun _ hy ↦ hX.eq_of_mem_unstableSet_inter_stableSet hy⟩

/-- **An intersection of an unstable and a stable manifold descends, for two functions.** Let `X₀`
and `X₁` be pseudo-gradients adapted to `f` and `g`, and `y` a point of `W^u_{X₀}(p) ∩ W^s_{X₁}(q)`
at which `f` and `g` agree. Unless `y = p = q`, the value drops from `p` to `q`, that is
`g q < f p`: `f` decreases along the flow of `X₀` and `g` along that of `X₁`, strictly away from
the rest points. -/
theorem apply_lt_of_mem_unstableSet_inter_stableSet {g : M → ℝ}
    {X₀ X₁ : (x : M) → TangentSpace 𝓘(ℝ, E) x} (hX₀ : IsAdaptedPseudoGradient f X₀)
    (hX₁ : IsAdaptedPseudoGradient g X₁) {p q y : M}
    (hy : y ∈ hX₀.flow.unstableSet p ∩ hX₁.flow.stableSet q) (hfg : f y = g y)
    (hne : y ≠ p ∨ y ≠ q) : g q < f p := by
  rcases hne with h | h
  · have hlt := hX₀.isBottAdaptedPseudoGradient.apply_lt_of_mem_unstableSet_of_ne
      (hX₀.isBottAdaptedPseudoGradient_flow ▸ hy.1) h
    exact (hX₁.apply_le_of_mem_stableSet hy.2).trans_lt (hfg ▸ hlt)
  · have hlt := hX₁.isBottAdaptedPseudoGradient.lt_apply_of_mem_stableSet_of_ne
      (hX₁.isBottAdaptedPseudoGradient_flow ▸ hy.2) h
    exact (hfg ▸ hlt).trans_le (hX₀.apply_le_of_mem_unstableSet hy.1)

/-- **A critical point lies only on its own unstable manifold.** If `x` is a critical point of `f`
and `x ∈ W^u(p)`, then `x = p`: the flow fixes `x`, so `x ∈ W^u(x)`, and unstable sets of distinct
points are disjoint. -/
theorem eq_of_mem_unstableSet_of_mfderiv_eq_zero {x p : M}
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) (h : x ∈ hX.flow.unstableSet p) : x = p := by
  by_contra hxp
  exact disjoint_left.1 (Flow.disjoint_unstableSet hxp)
    (hX.mem_unstableSet_inter_stableSet_self hx).1 h

/-- **A critical point lies only on its own stable manifold.** If `x` is a critical point of `f`
and `x ∈ W^s(q)`, then `x = q`: the flow fixes `x`, so `x ∈ W^s(x)`, and stable sets of distinct
points are disjoint. -/
theorem eq_of_mem_stableSet_of_mfderiv_eq_zero {x q : M}
    (hx : mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0) (h : x ∈ hX.flow.stableSet q) : x = q := by
  by_contra hxq
  exact disjoint_left.1 (Flow.disjoint_stableSet hxq)
    (hX.mem_unstableSet_inter_stableSet_self hx).2 h

/-- A critical point lies in its own unstable set. -/
theorem mem_unstableSet_self {x : M} (hx : x ∈ criticalPoints 𝓘(ℝ, E) f) :
    x ∈ hX.flow.unstableSet x :=
  (hX.mem_unstableSet_inter_stableSet_self (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx)).1

/-- A critical point lies in its own stable set. -/
theorem mem_stableSet_self {x : M} (hx : x ∈ criticalPoints 𝓘(ℝ, E) f) :
    x ∈ hX.flow.stableSet x :=
  (hX.mem_unstableSet_inter_stableSet_self (mem_criticalPoints_iff_mfderiv_eq_zero.1 hx)).2

/-- **The stable sets of the critical points cover the manifold.** -/
theorem iUnion_stableSet :
    ⋃ x ∈ {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0}, hX.flow.stableSet x = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  obtain ⟨x, hx, htend⟩ := hX.exists_tendsto_atTop y
  exact mem_iUnion₂.2 ⟨x, hx, Flow.mem_stableSet.2 htend⟩

/-- **The unstable sets of the critical points cover the manifold.** -/
theorem iUnion_unstableSet :
    ⋃ x ∈ {x : M | mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f x = 0}, hX.flow.unstableSet x = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  obtain ⟨x, hx, htend⟩ := hX.exists_tendsto_atBot y
  exact mem_iUnion₂.2 ⟨x, hx, Flow.mem_unstableSet.2 htend⟩

/-- **Every point lies on the stable set of a critical point.** -/
theorem exists_mem_stableSet (y : M) :
    ∃ c, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c = 0 ∧ y ∈ hX.flow.stableSet c :=
  hX.isBottAdaptedPseudoGradient_flow ▸ hX.isBottAdaptedPseudoGradient.exists_mem_stableSet y

/-- **Every point lies on the unstable set of a critical point.** -/
theorem exists_mem_unstableSet (y : M) :
    ∃ c, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f c = 0 ∧ y ∈ hX.flow.unstableSet c :=
  hX.isBottAdaptedPseudoGradient_flow ▸ hX.isBottAdaptedPseudoGradient.exists_mem_unstableSet y

/-- A critical point lies in the closure of a trajectory exactly when it is one of the two limits of
the trajectory. -/
theorem mem_closure_orbit_iff {p : M} (hp : p ∈ criticalPoints 𝓘(ℝ, E) f) :
    p ∈ closure (hX.flow.orbit y) ↔ y ∈ hX.flow.unstableSet p ∨ y ∈ hX.flow.stableSet p := by
  obtain ⟨a, -, ha⟩ := hX.exists_mem_unstableSet y
  obtain ⟨b, -, hb⟩ := hX.exists_mem_stableSet y
  rw [Flow.closure_orbit ha hb]
  constructor
  · rintro (rfl | rfl | h)
    · exact .inl ha
    · exact .inr hb
    · -- The trajectory passes through a critical point, so it is constant.
      obtain ⟨t, rfl⟩ := (hX.flow.mem_orbit_iff).1 h
      exact .inl ((Flow.apply_mem_unstableSet_iff _ t).1 (hX.mem_unstableSet_self hp))
  · rintro (h | h)
    · exact .inl (tendsto_nhds_unique (Flow.mem_unstableSet.1 h) (Flow.mem_unstableSet.1 ha))
    · exact .inr (.inl (Flow.eq_of_mem_stableSet_of_mem_stableSet h hb))

/-- **The stable set of a strict maximum is a point.** If `f` has a strict global maximum at `a`,
then no other orbit of the flow converges to `a` in forward time. -/
theorem stableSet_eq_singleton_of_lt {a : M}
    (hmax : ∀ y, y ≠ a → f y < f a) : hX.flow.stableSet a = {a} :=
  Flow.stableSet_eq_singleton_of_antitone hX.mdifferentiable.continuous.continuousAt
    hX.antitone_flow hmax

/-- **The unstable set of a strict minimum is a point.** If `f` has a strict global minimum at `a`,
then no other orbit of the flow converges to `a` in backward time. -/
theorem unstableSet_eq_singleton_of_lt {a : M}
    (hmin : ∀ y, y ≠ a → f a < f y) : hX.flow.unstableSet a = {a} :=
  Flow.unstableSet_eq_singleton_of_antitone hX.mdifferentiable.continuous.continuousAt
    hX.antitone_flow hmin

/-- **Two critical points.** If every critical point of `f` is one of two distinct points `a` and
`b`, and the stable set of `a` is `{a}`, then the stable set of `b` is everything else. -/
theorem stableSet_eq_compl_of_critical_eq_or_eq {a b : M}
    (hcrit : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → y = a ∨ y = b) (hab : a ≠ b)
    (ha : hX.flow.stableSet a = {a}) : hX.flow.stableSet b = {a}ᶜ := by
  ext p
  refine ⟨fun hp hpa ↦ ?_, fun hpa ↦ ?_⟩
  · rw [mem_singleton_iff] at hpa
    subst hpa
    exact disjoint_left.1 (Flow.disjoint_stableSet hab) (ha ▸ rfl) hp
  · obtain ⟨c, hc, hpc⟩ := hX.exists_mem_stableSet p
    rcases hcrit c hc with rfl | rfl
    · exact absurd (ha ▸ hpc) hpa
    · exact hpc

/-- **Two critical points.** If every critical point of `f` is one of two distinct points `a` and
`b`, and the unstable set of `b` is `{b}`, then the unstable set of `a` is everything else. -/
theorem unstableSet_eq_compl_of_critical_eq_or_eq {a b : M}
    (hcrit : ∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ) f y = 0 → y = a ∨ y = b) (hab : a ≠ b)
    (hb : hX.flow.unstableSet b = {b}) : hX.flow.unstableSet a = {b}ᶜ := by
  ext p
  refine ⟨fun hp hpb ↦ ?_, fun hpb ↦ ?_⟩
  · rw [mem_singleton_iff] at hpb
    subst hpb
    exact disjoint_left.1 (Flow.disjoint_unstableSet hab) hp (hb ▸ rfl)
  · obtain ⟨c, hc, hpc⟩ := hX.exists_mem_unstableSet p
    rcases hcrit c hc with rfl | rfl
    · exact hpc
    · exact absurd (hb ▸ hpc) hpb

/-- The flow of `-X` is the flow of `X` run backwards. -/
theorem neg_flow (hf : IsMorse 𝓘(ℝ, E) f) :
    (hX.neg hf).flow = hX.flow.reverse := by
  -- Both flows of `-X` are `globalFlow (-X)`.
  rw [← (hX.neg hf).isBottAdaptedPseudoGradient_flow, ← hX.isBottAdaptedPseudoGradient_flow,
    ← hX.isBottAdaptedPseudoGradient.neg_flow]

/-- Two points lie on a common orbit of the flow of `-X` exactly when they lie on a common orbit
of the flow of `X`. -/
theorem exists_neg_flow_eq_iff (hf : IsMorse 𝓘(ℝ, E) f) (u v : M) :
    (∃ t, (hX.neg hf).flow t u = v) ↔ ∃ t, hX.flow t u = v := by
  rw [hX.neg_flow hf]
  exact Set.ext_iff.1 (hX.flow.orbit_reverse u) v

/-- The unstable set of a critical point is its stable set for the reversed pseudo-gradient. -/
theorem unstableSet_eq_stableSet_neg (hf : IsMorse 𝓘(ℝ, E) f) (x : M) :
    hX.flow.unstableSet x = (hX.neg hf).flow.stableSet x := by
  rw [hX.neg_flow hf, Flow.stableSet_reverse]

/-- The stable set of a critical point is its unstable set for the reversed pseudo-gradient. -/
theorem stableSet_eq_unstableSet_neg (hf : IsMorse 𝓘(ℝ, E) f) (x : M) :
    hX.flow.stableSet x = (hX.neg hf).flow.unstableSet x := by
  rw [hX.neg_flow hf, Flow.unstableSet_reverse]

end IsAdaptedPseudoGradient

end TauCeti
