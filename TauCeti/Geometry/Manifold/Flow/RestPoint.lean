/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.Basic
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Manifold.VectorField.Zero.Index
import TauCeti.Analysis.Calculus.Deriv.FixedVector
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Geometry.Manifold.Flow.Variational
import TauCeti.Geometry.Manifold.IntegralCurve.Interval
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import TauCeti.Geometry.Manifold.MFDeriv.Parametric.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The flow near a rest point

If a vector field `v` vanishes at `p`, then `p` lies in the flow domain at every time. If `v`
is C¹ at `p`, every time-`t` map fixes `p` (`ContMDiffAt.flowOf_eq_self_of_eq_zero`). On a
boundaryless Hausdorff manifold modelled on a Banach space, for a C¹ field, the differentials
`dφ_t(p) : T_p M → T_p M` of these maps form a one-parameter family of operators on
the single tangent space `T_p M`. If moreover `df(v) ≥ 0` near `p` for a differentiable real
function `f`, then `f` is monotone, for any given bounded time interval, along the trajectories of
all points close enough to `p`.

Read `v` in the preferred chart at `p`, as the inverse-chart pullback
`V = VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm v (range I)`. Its derivative
`L = DV` at the chart image of `p` is the linearization of `v` at the rest point. For a `C²` field
the family `dφ_t(p)` has derivative `L` at `t = 0`
(`TauCeti.hasDerivAt_mfderiv_flowOf_of_eq_zero`), so `dφ_t(p) = 1 + t L + o(t)`. The flow is
jointly `C²`, so in the chart it is a `C²` function `Ψ(t, z)` of time and position whose time
derivative at `t = 0` is `V`; the symmetry of its second derivative exchanges the time derivative
of the spatial derivative `D_z Ψ (t, ·)` with the spatial derivative `DV` of the time derivative.

On a finite-dimensional model the variational equation, which needs only a `C¹` field, gives
`dφ_t(p) = 1 + t L + o(t)` again
(`TauCeti.hasDerivAt_mfderiv_flowOf_of_eq_zero_of_finiteDimensional`). Consequently, if `L` is
injective, then for `t ≠ 0` close to `0` the rest point is a nondegenerate fixed point of the
time-`t` map (`TauCeti.eventually_isNondegenerateFixedPt_flowOf`): `1` is not an eigenvalue of
`dφ_t(p)`. For the Hamiltonian vector field of a Morse function this makes the critical points
nondegenerate constant orbits of `ε F` for small `ε > 0`.

The comparison with the index of a zero is finite-dimensional too. If `p` is a nondegenerate zero,
`TauCeti.zeroDet I v p = det L ≠ 0`, then the Lefschetz sign `sgn det (1 - dφ_t(p))` of the rest
point is that of `(-t) ^ Module.finrank ℝ E * det L`
(`TauCeti.eventually_sign_fixedPointDet_flowOf`); for small `t < 0` it is the index
`TauCeti.zeroSign I v p = sgn det L` of the zero, and `p` is a nondegenerate fixed point of the
time-`t` map (`TauCeti.eventually_fixedPointSign_flowOf_eq_zeroSign`). On an infinite-dimensional
model every determinant is `1` by Mathlib's convention, so `det L ≠ 0` would not certify
nondegeneracy there.

## Main results

* `TauCeti.mem_flowDomain_of_eq_zero`, `ContMDiffAt.flowOf_eq_self_of_eq_zero`: the flow is defined
  at a rest point for all time and fixes it if the field is C¹ there.
* `ContMDiffAt.eq_of_tendsto_flowOf_of_eq_zero`: the trajectory of a rest point, at which the field
  is C¹, converges to no other point.
* `ContMDiffAt.eq_of_flowOf_eq_of_eq_zero`: the flow reaches a rest point, at which the field is
  C¹, only from the rest point itself.
* `ContMDiffAt.apply_ne_zero_of_forall_flowOf_ne`: a closed orbit of positive least period is not a
  rest point.
* `TauCeti.mdifferentiableAt_flowOf_of_eq_zero`: the time-`t` maps are differentiable at a rest
  point.
* `TauCeti.eventually_monotoneOn_apply_flowOf_of_eq_zero`: near a zero of `v` around which
  `df(v) ≥ 0`, `f` is monotone along the trajectories on a given compact time interval.
* `TauCeti.hasDerivAt_mfderiv_flowOf_of_eq_zero`: the differentials of the time-`t` maps at a rest
  point have derivative the linearization of the field at `t = 0`.
* `TauCeti.hasDerivAt_mfderiv_flowOf_of_eq_zero_of_finiteDimensional`: the same linearization for
  a `C¹` field on a manifold modelled on a finite-dimensional space.
* `TauCeti.eventually_isNondegenerateFixedPt_flowOf`: on a finite-dimensional manifold, a rest
  point of a `C¹` field with injective linearization is a nondegenerate fixed point of the time-`t`
  maps for small `t ≠ 0`.
* `TauCeti.eventually_sign_fixedPointDet_flowOf`: on a finite-dimensional manifold, at a zero `p`
  of a `C¹` field with `zeroDet I v p ≠ 0`, `det (1 - dφ_t(p))` has the sign of
  `(-t) ^ Module.finrank ℝ E * zeroDet I v p` for small `t ≠ 0`.
* `TauCeti.eventually_fixedPointSign_flowOf_eq_zeroSign`: on a finite-dimensional manifold, a
  nondegenerate zero of a `C¹` field is, for small `t < 0`, a nondegenerate fixed point of the
  time-`t` map of the flow, whose Lefschetz sign is the index of the zero.

## References

* M. W. Hirsch, S. Smale, R. L. Devaney, *Differential Equations, Dynamical Systems, and an
  Introduction to Chaos*, 3rd ed., Academic Press, 2013, Chapter 8 (linearization at
  equilibria).
-/

public section

open Filter Function Set
open scoped Manifold Topology ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {v : (x : M) → TangentSpace I x} {p : M}

/-- **The flow is defined at a rest point for all time.** -/
theorem mem_flowDomain_of_eq_zero (hp : v p = 0) (t : ℝ) : (t, p) ∈ flowDomain v :=
  mem_flowDomain.2 ((isMIntegralCurve_const hp).maximalIntegralCurveInterval_eq_univ rfl ▸
    mem_univ t)

/-- The flow fixes a rest point at which the vector field is C¹. -/
theorem _root_.ContMDiffAt.flowOf_eq_self_of_eq_zero [IsManifold I 1 M]
    (hv : CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) p) (hp : v p = 0) (t : ℝ) :
    flowOf v t p = p := by
  rw [flowOf_apply, hv.maximalIntegralCurve_eq_const_of_eq_zero hp]

/-- The trajectory of a rest point `p`, at which the vector field is C¹, converges to no point other
than `p`, for instance as `t → ∞` or as `t → -∞`. -/
theorem _root_.ContMDiffAt.eq_of_tendsto_flowOf_of_eq_zero [IsManifold I 1 M]
    (hv : CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) p) (hp : v p = 0) {l : Filter ℝ}
    [l.NeBot] {q : M} (hq : Tendsto (fun t ↦ flowOf v t p) l (𝓝 q)) : p = q := by
  have : T1Space M := I.t1Space M
  simpa only [hv.flowOf_eq_self_of_eq_zero hp, tendsto_const_nhds_iff] using hq

/-- **The flow reaches a rest point only from the rest point itself.** Let `v` be C¹ at a point
`p` with `v p = 0`. If the flow carries `x` to `p`, then `x = p`. At a time of the flow domain, an
integral curve from `x` passes through `p` and is therefore constant
(`IsMIntegralCurveOn.apply_eq_of_eq_zero`). At any other time the flow takes the junk value `x`.
Neither a Hausdorff base nor the absence of boundary is needed. -/
theorem _root_.ContMDiffAt.eq_of_flowOf_eq_of_eq_zero [IsManifold I 1 M]
    (hv : CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) p) (hp : v p = 0) {t : ℝ} {x : M}
    (hx : flowOf v t x = p) : x = p := by
  by_cases ht : (t, x) ∈ flowDomain v
  · obtain ⟨γ, a, b, hγ, rfl, h0, htab, hγt⟩ :=
      exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.1 ht)
    rw [flowOf_apply, hγt] at hx
    subst hx
    exact hγ.apply_eq_of_eq_zero isPreconnected_Ioo htab hv hp h0
  · rwa [flowOf_of_notMem ht] at hx

/-- If the flow does not return to `p` at any time in `(0, T₀)`, with `T₀ > 0`, and the field
is C¹ at `p`, then it does not vanish there. -/
theorem _root_.ContMDiffAt.apply_ne_zero_of_forall_flowOf_ne [IsManifold I 1 M]
    (hv : CMDiffAt 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) p) {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hmin : ∀ t ∈ Ioo 0 T₀, flowOf v t p ≠ p) : v p ≠ 0 := fun h0 ↦
  hmin (T₀ / 2) ⟨by positivity, by linarith⟩ (hv.flowOf_eq_self_of_eq_zero h0 _)

variable [T2Space M]

/-- **The time-`t` maps of the flow are differentiable at a rest point.** For a `C¹` field `v` on a
boundaryless manifold modelled on a Banach space, every time-`t` map of the flow is differentiable
at a point where `v` vanishes. -/
theorem mdifferentiableAt_flowOf_of_eq_zero [CompleteSpace E] [IsManifold I 1 M]
    [BoundarylessManifold I M] (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
    (hp : v p = 0) (t : ℝ) : MDifferentiableAt I I (flowOf v t) p :=
  (contMDiffAt_flowOf_comp le_rfl hv contMDiffAt_const contMDiffAt_id
    (mem_flowDomain_of_eq_zero hp t)).mdifferentiableAt one_ne_zero

/-- **Near a rest point, a function with `df(v) ≥ 0` increases along the flow.** Let `p` be a zero
of the `C¹` field `v`, and let `f` be differentiable with `df(v) ≥ 0` at every point near `p`. Then,
for every compact time interval `[a, b]`, the maximal flow of `v` is defined on `[a, b]` at every
point close enough to `p`, and `f` is monotone along its trajectory there. No completeness of `v` is
needed. -/
theorem eventually_monotoneOn_apply_flowOf_of_eq_zero [CompleteSpace E] [IsManifold I 1 M]
    [BoundarylessManifold I M] {f : M → ℝ}
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hp : v p = 0)
    (hf : ∀ᶠ x in 𝓝 p, MDifferentiableAt I 𝓘(ℝ) f x ∧ 0 ≤ mvfderiv I f x (v x)) (a b : ℝ) :
    ∀ᶠ x in 𝓝 p, (∀ t ∈ Icc a b, (t, x) ∈ flowDomain v) ∧
      MonotoneOn (fun t ↦ f (flowOf v t x)) (Icc a b) := by
  have hev : ∀ᶠ x in 𝓝 p, ∀ t ∈ Icc a b, (t, x) ∈ flowDomain v ∧
      MDifferentiableAt I 𝓘(ℝ) f (flowOf v t x) ∧
        0 ≤ mvfderiv I f (flowOf v t x) (v (flowOf v t x)) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ ↦ ?_
    have ht := mem_flowDomain_of_eq_zero hp t
    have hc : Tendsto (fun q : M × ℝ ↦ flowOf v q.2 q.1) (𝓝 (p, t)) (𝓝 p) := by
      simpa only [(hv p).flowOf_eq_self_of_eq_zero hp] using
        (contMDiffAt_flowOf_comp le_rfl hv (J := I.prod 𝓘(ℝ)) (z := (p, t)) contMDiffAt_snd
          contMDiffAt_fst ht).continuousAt.tendsto
    exact ((isOpen_setOf_mem_flowDomain hv continuous_snd continuous_fst).eventually_mem
      (x := (p, t)) ht).and (hc.eventually hf)
  filter_upwards [hev] with x hx
  have hd (t) (ht : t ∈ Icc a b) := hasDerivAt_comp_flowOf hv (hx t ht).1 (hx t ht).2.1
  exact ⟨fun t ht ↦ (hx t ht).1, monotoneOn_of_deriv_nonneg (convex_Icc a b)
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    fun t ht ↦ (hd t (interior_subset ht)).deriv ▸ (hx t (interior_subset ht)).2.2⟩

variable [CompleteSpace E] [I.Boundaryless] [IsManifold I 2 M]

/-- **Linearization of the flow at a rest point.** For a `C²` vector field `v` vanishing at `p`, the
differentials `dφ_t(p) : T_p M → T_p M` of the time-`t` maps of the flow have derivative at
`t = 0` the derivative `L` of the coordinate expression of `v` in the preferred chart at `p`, so
`dφ_t(p) = 1 + t L + o(t)`. -/
theorem hasDerivAt_mfderiv_flowOf_of_eq_zero
    (hv : CMDiff 2 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hp : v p = 0) :
    HasDerivAt (fun t ↦ (mfderiv I I (flowOf v t) p : E →L[ℝ] E))
      (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm v (range I))
        (extChartAt I p p)) 0 := by
  have hv1 : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)) := hv.of_le one_le_two
  -- In the preferred chart at `p`, the flow is a jointly `C²` family fixing `p` at time `0`.
  have hG := Manifold.contDiffAt_extChartAt_family (flowOf_zero v p)
    ((contMDiffOn_flowOf one_le_two hv).contMDiffAt
      ((isOpen_flowDomain hv1).mem_nhds (mem_flowDomain_zero (hv1 p))))
  -- In the chart, the trajectories start with the coordinate velocity of `v`.
  have hV := eventually_hasDerivAt_extChartAt_family (ψ := fun u x ↦ flowOf v u x) (V := v)
    (t := 0) (y := p) (Eventually.of_forall fun x ↦ flowOf_zero v x)
    (Eventually.of_forall fun x ↦
      ((isMIntegralCurveOn_flowOf hv1 x).isMIntegralCurveAt
        (((isOpen_flowDomain hv1).preimage (continuous_id.prodMk continuous_const)).mem_nhds
          (mem_flowDomain_zero (hv1 x)))).hasMFDerivAt)
  refine (ContDiffAt.hasDerivAt_fderiv_slice_of_eventually_hasDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField]; exact_mod_cast hG) hV)
    |>.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  -- Each time-`t` map fixes `p`, so its differential is read in the single chart at `p`.
  exact (mdifferentiableAt_flowOf_of_eq_zero hv1 hp t).mfderiv_eq_fderiv_extChartAt_conj
    (hv1.contMDiffAt.flowOf_eq_self_of_eq_zero hp t)

omit [CompleteSpace E] in
/-- **Linearization of the flow of a `C¹` field at a rest point.** On a boundaryless manifold
modelled on a finite-dimensional space, for a `C¹` vector field `v` vanishing at `p`, the
differentials `dφ_t(p) : T_p M → T_p M` of the time-`t` maps of the flow have derivative at `t = 0`
the derivative `L` of the coordinate expression of `v` in the preferred chart at `p`, so
`dφ_t(p) = 1 + t L + o(t)`. This is the variational equation
`TauCeti.hasDerivAt_mfderiv_extChartAt_comp_flowOf` at the rest point. -/
theorem hasDerivAt_mfderiv_flowOf_of_eq_zero_of_finiteDimensional [FiniteDimensional ℝ E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hp : v p = 0) :
    HasDerivAt (fun t ↦ (mfderiv I I (flowOf v t) p : E →L[ℝ] E))
      (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm v (range I))
        (extChartAt I p p)) 0 := by
  -- Each time-`t` map fixes `p`, and the preferred chart at `p` has the identity as differential
  -- there, so the chart reading of `dφ_t(p)` is `dφ_t(p)` itself.
  have hread (t : ℝ) : (mfderiv I 𝓘(ℝ, E) (extChartAt I p ∘ flowOf v t) p : E →L[ℝ] E) =
      mfderiv I I (flowOf v t) p := by
    have h := mfderiv_extChartAt_comp_self (I := I) (I' := I)
      (mdifferentiableAt_flowOf_of_eq_zero hv hp t).continuousAt
    rwa [hv.contMDiffAt.flowOf_eq_self_of_eq_zero hp t] at h
  have h := hasDerivAt_mfderiv_extChartAt_comp_flowOf hv (mem_flowDomain_of_eq_zero hp 0)
    (z := p) (by rw [flowOf_zero]; exact mem_extChartAt_source p)
  simp only [hread, flowOf_zero] at h
  rw [mfderiv_flowOf_zero_eq_one] at h
  exact h.congr_deriv (ContinuousLinearMap.comp_id _)

omit [CompleteSpace E] in
/-- **A rest point with injective linearization is a nondegenerate fixed point of the short-time
maps.** On a boundaryless manifold modelled on a finite-dimensional space, let `v` be a `C¹` vector
field vanishing at `p` whose coordinate expression in the preferred chart at `p` has injective
derivative at the chart image of `p`. Then for every `t ≠ 0` close to `0`, the point `p` is a
nondegenerate fixed point of the time-`t` map of the flow. -/
theorem eventually_isNondegenerateFixedPt_flowOf [FiniteDimensional ℝ E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hp : v p = 0)
    (hL : Injective (fderiv ℝ
      (VectorField.mpullbackWithin 𝓘(ℝ, E) I (extChartAt I p).symm v (range I))
        (extChartAt I p p))) :
    ∀ᶠ t in 𝓝[≠] 0, IsNondegenerateFixedPt I (flowOf v t) p := by
  filter_upwards [(hasDerivAt_mfderiv_flowOf_of_eq_zero_of_finiteDimensional hv hp)
    |>.eventually_eq_zero_of_apply_eq_self (E := E)
      (A := fun t ↦ (mfderiv I I (flowOf v t) p : E →L[ℝ] E)) (mfderiv_flowOf_zero_eq_one v p)
      hL] with t ht
  -- `ht` is about vectors of `E`, which are the tangent vectors at `p` by definition.
  exact isNondegenerateFixedPt_iff.2 ⟨hv.contMDiffAt.flowOf_eq_self_of_eq_zero hp t,
    mdifferentiableAt_flowOf_of_eq_zero hv hp t, ht⟩

omit [CompleteSpace E] in
/-- **The Lefschetz sign of a rest point for the short-time maps.** On a boundaryless manifold
modelled on a finite-dimensional space, let `p` be a zero of a `C¹` vector field `v` with
`zeroDet I v p ≠ 0`. Then for every `t ≠ 0` close to `0`, the fixed-point determinant
`det (1 - dφ_t(p))` of the time-`t` map of the flow has the sign of
`(-t) ^ Module.finrank ℝ E * zeroDet I v p`. (The statement is finite-dimensional: on an
infinite-dimensional model every determinant is `1` by Mathlib's convention, so it would carry no
information there.) -/
theorem eventually_sign_fixedPointDet_flowOf [FiniteDimensional ℝ E]
    (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M))) (hp : v p = 0)
    (hdet : zeroDet I v p ≠ 0) :
    ∀ᶠ t in 𝓝[≠] 0, SignType.sign (fixedPointDet I (flowOf v t) p) =
      SignType.sign ((-t) ^ Module.finrank ℝ E * zeroDet I v p) := by
  -- `zeroDet I v p` is the determinant of the linearization of `v` in the chart at `p`.
  have hz : zeroDet I v p = (fderiv ℝ (VectorField.mpullbackWithin 𝓘(ℝ, E) I
      (extChartAt I p).symm v (range I)) (extChartAt I p p)).det := by
    rw [zeroDet_eq_det_vectorFieldChartDerivative, vectorFieldChartDerivative_def, I.range_eq_univ,
      VectorField.mpullbackWithin_univ, ContinuousLinearMap.det]
  filter_upwards [(hasDerivAt_mfderiv_flowOf_of_eq_zero_of_finiteDimensional hv hp)
    |>.eventually_sign_det_one_sub_eq (F := E)
      (A := fun t ↦ (mfderiv I I (flowOf v t) p : E →L[ℝ] E)) (mfderiv_flowOf_zero_eq_one v p)
      (hz ▸ hdet)] with t ht
  rw [hz, ← ht,
    (mdifferentiableAt_flowOf_of_eq_zero hv hp t).hasMFDerivAt.fixedPointDet_eq_det_one_sub]

omit [CompleteSpace E] in
/-- **The Lefschetz sign of a zero for the short-time maps of the flow.** On a boundaryless manifold
modelled on a finite-dimensional space, let `p` be a zero of a `C¹` vector field `v` with
`zeroDet I v p ≠ 0`. Then for every `t < 0` close to `0`, `p` is a nondegenerate fixed point of the
time-`t` map of the flow of `v`, and its Lefschetz sign `sgn det (1 - dφ_t(p))` is the index
`zeroSign I v p` of the zero. -/
theorem eventually_fixedPointSign_flowOf_eq_zeroSign [FiniteDimensional ℝ E]
    (hv : CMDiff 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M))) (hp : v p = 0)
    (hdet : zeroDet I v p ≠ 0) :
    ∀ᶠ t in 𝓝[<] 0, IsNondegenerateFixedPt I (flowOf v t) p ∧
      fixedPointSign I (flowOf v t) p = zeroSign I v p := by
  filter_upwards [nhdsLT_le_nhdsNE 0 (eventually_sign_fixedPointDet_flowOf hv hp hdet),
    self_mem_nhdsWithin] with t ht htneg
  -- For `t < 0`, `(-t) ^ dim M` is positive, so `det (1 - dφ_t(p))` has the sign of `zeroDet`.
  rw [sign_mul, sign_pos (pow_pos (neg_pos.2 htneg) _), one_mul] at ht
  have hne : fixedPointDet I (flowOf v t) p ≠ 0 := by
    rwa [← sign_ne_zero, ht, sign_ne_zero]
  refine ⟨(fixedPointDet_ne_zero_iff (hv.contMDiffAt.flowOf_eq_self_of_eq_zero hp t)
    (mdifferentiableAt_flowOf_of_eq_zero hv hp t)).1 hne, ?_⟩
  rw [fixedPointSign_eq_sign hne, zeroSign_eq_sign hdet, ht]

end TauCeti
