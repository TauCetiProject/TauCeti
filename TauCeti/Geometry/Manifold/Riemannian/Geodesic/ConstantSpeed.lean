/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Energy
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.MFDeriv.Constancy

/-!
# Constant speed of geodesics

A geodesic has constant speed on every preconnected parameter set, and hence on each connected
component of an arbitrary parameter set. We first prove that the inner product of its within-set
velocity with itself is constant, by differentiating it with the within-set metric-product rule
and using the geodesic equation. Taking square roots gives the usual
constant-speed statement. On an open set this velocity agrees with the unrestricted
`curveVelocity` by `curveVelocityWithin_of_mem_nhds`; the all-time specializations below are stated
directly with `curveVelocity`.

## Main results

* `TauCeti.Manifold.IsGeodesicCurveOn.inner_curveVelocityWithin_self_eq`: squared speed is constant
  on a preconnected parameter set.
* `TauCeti.Manifold.IsGeodesicCurveOn.norm_curveVelocityWithin_eq`: speed is constant there.
* `TauCeti.Manifold.IsGeodesicCurveOn.inner_curveVelocityWithin_self_eq_of_mem_connectedComponentIn`
  and `TauCeti.Manifold.IsGeodesicCurveOn.norm_curveVelocityWithin_eq_of_mem_connectedComponentIn`:
  on an arbitrary parameter set, squared speed and speed are constant on each connected
  component.
* `TauCeti.Manifold.IsGeodesicCurveOn.eqOn_const_of_curveVelocity_eq_zero`: a geodesic on an open
  preconnected parameter set whose velocity vanishes once is constant there.
* `TauCeti.Manifold.IsGeodesicCurveOn.energy_eq`: the energy of a geodesic segment is
  `(b - a) ‖curveVelocityWithin I γ s a‖² / 2`, on any parameter set `s` containing the segment.
* `TauCeti.Manifold.IsGeodesicCurve.inner_curveVelocity_self_eq`: an all-time geodesic has the
  same squared speed at any two parameters.
* `TauCeti.Manifold.IsGeodesicCurve.norm_curveVelocity_eq`: an all-time geodesic has the same
  speed at any two parameters.
* `TauCeti.Manifold.IsGeodesicCurve.energy_eq`: the energy of an all-time geodesic between `a`
  and `b` is `(b - a) ‖curveVelocity I γ a‖² / 2`.
* `TauCeti.Manifold.inner_curveVelocity_maximalGeodesic_self`: on its maximal interval, the
  squared speed of a maximal geodesic is that of its initial velocity.
* `TauCeti.Manifold.norm_curveVelocity_maximalGeodesic`: on its maximal interval, its speed
  is the norm of the initial velocity.
* `TauCeti.Manifold.curveVelocity_maximalGeodesic_eq_zero`: on its maximal interval, velocity
  vanishes exactly when the initial velocity vanishes.
* `TauCeti.Manifold.curveVelocity_maximalGeodesic_ne_zero`: its velocity vanishes nowhere on
  its maximal interval when its initial velocity is nonzero.
* `TauCeti.Manifold.energy_maximalGeodesic`: hence its energy between two parameters of its
  maximal interval is `(b - a) ‖v‖² / 2`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 3, §2.
* The proof follows the organization of
  `DoCarmoLib/Riemannian/Geodesic/HopfRinow/ConstantSpeed.lean` in the Apache-2.0
  [frenzymath/Poincare-Conjecture](https://github.com/frenzymath/Poincare-Conjecture)
  repository, revision 24f32e4d600878bfaac6bc2f2f9324175571c321, using Tau Ceti's
  set-aware geodesic predicate and Mathlib's Riemannian norm.
-/

public section

open Bundle CovariantDerivative Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {s : Set ℝ}

/-- Squared speed is constant along a geodesic. On a preconnected parameter set, the inner product
of the within-set velocity with itself has the same value at every two parameters. On an open set
this velocity agrees with the unrestricted `curveVelocity` by
`curveVelocityWithin_of_mem_nhds`. -/
theorem IsGeodesicCurveOn.inner_curveVelocityWithin_self_eq
    (h : IsGeodesicCurveOn I γ s) (hconn : IsPreconnected s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    inner ℝ (curveVelocityWithin I γ s a) (curveVelocityWithin I γ s a) =
      inner ℝ (curveVelocityWithin I γ s b) (curveVelocityWithin I γ s b) := by
  have hmetric := isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  apply hconn.ordConnected.convex.is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ)
    (f := fun t : ℝ ↦
      inner ℝ (curveVelocityWithin I γ s t) (curveVelocityWithin I γ s t))
  · intro t ht
    have hcoord := differentiableWithinAt_sectionCoord_curveVelocityWithin γ h.uniqueDiffOn
      h.contMDiffOn ht (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    exact hmetric.differentiableWithinAt_inner (h.mdifferentiableOn t ht) hcoord hcoord
  · intro t ht
    have hcoord := differentiableWithinAt_sectionCoord_curveVelocityWithin γ h.uniqueDiffOn
      h.contMDiffOn ht (FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
    have hprod := hmetric.hasDerivWithinAt_inner_alongCurveWithin
      (h.mdifferentiableOn t ht) hcoord hcoord
    have hderiv : HasDerivWithinAt (fun r ↦
        inner ℝ (curveVelocityWithin I γ s r) (curveVelocityWithin I γ s r)) 0 s t :=
      hprod.congr_deriv (by
        rw [← accelerationWithin_def, h.accelerationWithin_eq_zero t ht]
        simp)
    simpa using hderiv.hasFDerivWithinAt.fderivWithin (h.uniqueDiffOn t ht)
  · exact ha
  · exact hb

/-- A geodesic has constant speed. On a preconnected parameter set, the norm of its within-set
velocity has the same value at every two parameters. On an open set this velocity agrees with the
unrestricted `curveVelocity` by `curveVelocityWithin_of_mem_nhds`. -/
theorem IsGeodesicCurveOn.norm_curveVelocityWithin_eq
    (h : IsGeodesicCurveOn I γ s) (hconn : IsPreconnected s)
    {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    ‖curveVelocityWithin I γ s a‖ = ‖curveVelocityWithin I γ s b‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    h.inner_curveVelocityWithin_self_eq hconn ha hb]

/-- Squared speed is constant on each connected component of the parameter set: without
preconnectedness, two parameters in the same connected component of `s` give the within-set
velocity the same inner product with itself. -/
theorem IsGeodesicCurveOn.inner_curveVelocityWithin_self_eq_of_mem_connectedComponentIn
    (h : IsGeodesicCurveOn I γ s) {a b : ℝ} (hb : b ∈ connectedComponentIn s a) :
    inner ℝ (curveVelocityWithin I γ s a) (curveVelocityWithin I γ s a) =
      inner ℝ (curveVelocityWithin I γ s b) (curveVelocityWithin I γ s b) := by
  rcases eq_or_ne a b with rfl | hab
  · rfl
  -- the component is an interval of `ℝ`, so it contains the nondegenerate segment `[a, b]`;
  -- restrict to that segment, where the velocity is unchanged, and use the preconnected case
  have ha : a ∈ connectedComponentIn s a :=
    mem_connectedComponentIn (connectedComponentIn_nonempty_iff.mp ⟨b, hb⟩)
  have hsub : uIcc a b ⊆ s :=
    (isPreconnected_connectedComponentIn.ordConnected.uIcc_subset ha hb).trans
      (connectedComponentIn_subset s a)
  have hu : UniqueDiffOn ℝ (uIcc a b) := uniqueDiffOn_Icc (inf_lt_sup.mpr hab)
  have hvel {t : ℝ} (ht : t ∈ uIcc a b) :
      curveVelocityWithin I γ s t = curveVelocityWithin I γ (uIcc a b) t :=
    (curveVelocityWithin_subset hsub (hu t ht) (h.mdifferentiableOn t (hsub ht))).symm
  rw [hvel left_mem_uIcc, hvel right_mem_uIcc]
  exact (h.mono hu hsub).inner_curveVelocityWithin_self_eq isPreconnected_uIcc left_mem_uIcc
    right_mem_uIcc

/-- A geodesic has constant speed on each connected component of its parameter set: two
parameters in the same connected component of `s` give within-set velocities of the same
norm. -/
theorem IsGeodesicCurveOn.norm_curveVelocityWithin_eq_of_mem_connectedComponentIn
    (h : IsGeodesicCurveOn I γ s) {a b : ℝ} (hb : b ∈ connectedComponentIn s a) :
    ‖curveVelocityWithin I γ s a‖ = ‖curveVelocityWithin I γ s b‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    h.inner_curveVelocityWithin_self_eq_of_mem_connectedComponentIn hb]

/-- Nonzero velocity propagates along each connected component of a geodesic's parameter set. -/
theorem IsGeodesicCurveOn.curveVelocityWithin_ne_zero_of_mem_connectedComponentIn
    (h : IsGeodesicCurveOn I γ s) {a b : ℝ} (hb : b ∈ connectedComponentIn s a)
    (ha : curveVelocityWithin I γ s a ≠ 0) : curveVelocityWithin I γ s b ≠ 0 := by
  apply norm_ne_zero_iff.1
  rw [← h.norm_curveVelocityWithin_eq_of_mem_connectedComponentIn hb]
  exact norm_ne_zero_iff.2 ha

/-- Nonzero velocity at one parameter of a geodesic on a preconnected set implies nonzero
velocity at every parameter of that set. -/
theorem IsGeodesicCurveOn.curveVelocityWithin_ne_zero
    (h : IsGeodesicCurveOn I γ s) (hconn : IsPreconnected s) {a b : ℝ}
    (ha : a ∈ s) (hb : b ∈ s) (hv : curveVelocityWithin I γ s a ≠ 0) :
    curveVelocityWithin I γ s b ≠ 0 :=
  h.curveVelocityWithin_ne_zero_of_mem_connectedComponentIn
    (hconn.subset_connectedComponentIn ha Subset.rfl hb) hv

/-- A geodesic on an open preconnected parameter set whose velocity vanishes at one parameter is
constant there. -/
theorem IsGeodesicCurveOn.eqOn_const_of_curveVelocity_eq_zero (h : IsGeodesicCurveOn I γ s)
    (hs : IsOpen s) (hconn : IsPreconnected s) {t : ℝ} (ht : t ∈ s)
    (h0 : curveVelocity I γ t = 0) : EqOn γ (fun _ ↦ γ t) s := by
  have hzero (r : ℝ) (hr : r ∈ s) : mfderiv 𝓘(ℝ) I γ r = 0 := by
    have hv := h.norm_curveVelocityWithin_eq hconn hr ht
    rw [curveVelocityWithin_of_mem_nhds (hs.mem_nhds hr),
      curveVelocityWithin_of_mem_nhds (hs.mem_nhds ht), h0, norm_zero, norm_eq_zero] at hv
    -- A linear map out of the tangent line `TangentSpace 𝓘(ℝ, ℝ) r = ℝ` is determined by its
    -- value at `1`, which is the velocity.
    exact ContinuousLinearMap.ext_ring
      ((curveVelocity_apply (I := I) (γ := γ) (t := r)).symm.trans hv)
  exact fun r hr ↦ h.mdifferentiableOn.apply_eq_of_mfderiv_eq_zero hs hconn hzero hr ht

/-- **The energy of a geodesic segment.** A geodesic has constant speed, so its energy between
`a` and `b` is `(b - a) ‖curveVelocityWithin I γ s a‖² / 2` whenever the parameter set `s`
contains the interval between them. The speed is that of the within-set velocity, so `s` need not
be open: this applies to geodesic segments on closed intervals. -/
theorem IsGeodesicCurveOn.energy_eq (h : IsGeodesicCurveOn I γ s) {a b : ℝ}
    (hsub : uIcc a b ⊆ s) :
    energy I γ a b = (b - a) * ‖curveVelocityWithin I γ s a‖ ^ 2 / 2 := by
  have key : EqOn (fun t ↦ ‖curveVelocityWithin I γ s t‖ ^ 2)
      (fun _ ↦ ‖curveVelocityWithin I γ s a‖ ^ 2) (uIcc a b) := fun t ht ↦ by
    rw [h.norm_curveVelocityWithin_eq_of_mem_connectedComponentIn
      (isPreconnected_uIcc.subset_connectedComponentIn left_mem_uIcc hsub ht)]
  rw [energy_eq_integral_curveVelocityWithin γ hsub, intervalIntegral.integral_congr key,
    intervalIntegral.integral_const, smul_eq_mul, mul_div_assoc]

/-- An all-time geodesic has the same squared speed, expressed using the unrestricted
`curveVelocity`, at every two parameters. -/
theorem IsGeodesicCurve.inner_curveVelocity_self_eq
    (h : IsGeodesicCurve I γ) (a b : ℝ) :
    inner ℝ (curveVelocity I γ a) (curveVelocity I γ a) =
      inner ℝ (curveVelocity I γ b) (curveVelocity I γ b) := by
  simpa only [curveVelocityWithin_univ] using
    IsGeodesicCurveOn.inner_curveVelocityWithin_self_eq
      ((isGeodesicCurveOn_univ (I := I) (γ := γ)).mpr h) isPreconnected_univ
      (Set.mem_univ a) (Set.mem_univ b)

/-- An all-time geodesic has the same speed, expressed using the unrestricted `curveVelocity`, at
every two parameters. -/
theorem IsGeodesicCurve.norm_curveVelocity_eq
    (h : IsGeodesicCurve I γ) (a b : ℝ) :
    ‖curveVelocity I γ a‖ = ‖curveVelocity I γ b‖ := by
  simpa only [curveVelocityWithin_univ] using
    IsGeodesicCurveOn.norm_curveVelocityWithin_eq
      ((isGeodesicCurveOn_univ (I := I) (γ := γ)).mpr h) isPreconnected_univ
      (Set.mem_univ a) (Set.mem_univ b)

/-- An all-time geodesic with nonzero velocity at one parameter has nonzero velocity at every
parameter. -/
theorem IsGeodesicCurve.curveVelocity_ne_zero (h : IsGeodesicCurve I γ) {a b : ℝ}
    (ha : curveVelocity I γ a ≠ 0) : curveVelocity I γ b ≠ 0 := by
  simpa only [curveVelocityWithin_univ] using
    ((isGeodesicCurveOn_univ (I := I) (γ := γ)).mpr h).curveVelocityWithin_ne_zero
      isPreconnected_univ (mem_univ a) (mem_univ b) (by simpa using ha)

/-- The energy of an all-time geodesic between `a` and `b` is `(b - a) ‖γ'(a)‖² / 2`, expressed
using the unrestricted `curveVelocity`. -/
theorem IsGeodesicCurve.energy_eq (h : IsGeodesicCurve I γ) (a b : ℝ) :
    energy I γ a b = (b - a) * ‖curveVelocity I γ a‖ ^ 2 / 2 := by
  simpa only [curveVelocityWithin_univ] using
    ((isGeodesicCurveOn_univ (I := I) (γ := γ)).mpr h).energy_eq (subset_univ _)

end TauCeti.Manifold

namespace TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The squared speed of a maximal geodesic equals the squared norm of its initial velocity at
every point of its maximal interval. -/
theorem inner_curveVelocity_maximalGeodesic_self [T2Space M]
    {p : M} {v : TangentSpace I p} {t : ℝ}
    (ht : t ∈ geodesicInterval I M p v) :
    inner ℝ (curveVelocity I (maximalGeodesic I M p v) t)
        (curveVelocity I (maximalGeodesic I M p v) t) = inner ℝ v v := by
  have hgeo := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p v
  have hsquared := hgeo.isGeodesicCurveOn.inner_curveVelocityWithin_self_eq
    isPreconnected_geodesicInterval ht zero_mem_geodesicInterval
  have ht_nhds := isOpen_geodesicInterval.mem_nhds ht
  have hzero_nhds := isOpen_geodesicInterval.mem_nhds
    (zero_mem_geodesicInterval (I := I) (M := M) (p := p) (v := v))
  rw [curveVelocityWithin_of_mem_nhds ht_nhds,
    curveVelocityWithin_of_mem_nhds hzero_nhds] at hsquared
  have hinitial := congrArg (fun z : TangentBundle I M ↦ inner ℝ z.snd z.snd) hgeo.initial_eq
  rw [curveVelocityWithin_of_mem_nhds hzero_nhds] at hinitial
  exact hsquared.trans hinitial

/-- The speed of a maximal geodesic equals the norm of its initial velocity throughout its
maximal interval. -/
@[simp]
theorem norm_curveVelocity_maximalGeodesic [T2Space M] {p : M} {v : TangentSpace I p} {t : ℝ}
    (ht : t ∈ geodesicInterval I M p v) :
    ‖curveVelocity I (maximalGeodesic I M p v) t‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
    inner_curveVelocity_maximalGeodesic_self ht]

/-- The velocity of a maximal geodesic vanishes in its maximal interval exactly when its initial
velocity vanishes. -/
@[simp]
theorem curveVelocity_maximalGeodesic_eq_zero [T2Space M] {p : M} {v : TangentSpace I p} {t : ℝ}
    (ht : t ∈ geodesicInterval I M p v) :
    curveVelocity I (maximalGeodesic I M p v) t = 0 ↔ v = 0 := by
  rw [← norm_eq_zero, norm_curveVelocity_maximalGeodesic ht, norm_eq_zero]

/-- A maximal geodesic with nonzero initial velocity has nonzero velocity at every point of its
maximal interval. -/
theorem curveVelocity_maximalGeodesic_ne_zero [T2Space M] {p : M} {v : TangentSpace I p} {t : ℝ}
    (hv : v ≠ 0) (ht : t ∈ geodesicInterval I M p v) :
    curveVelocity I (maximalGeodesic I M p v) t ≠ 0 :=
  (curveVelocity_maximalGeodesic_eq_zero ht).not.2 hv

/-- On any subinterval of its maximal interval, the energy of a maximal geodesic is half the
squared norm of its initial velocity times the duration. -/
theorem energy_maximalGeodesic [T2Space M] {p : M} {v : TangentSpace I p} {a b : ℝ}
    (ha : a ∈ geodesicInterval I M p v) (hb : b ∈ geodesicInterval I M p v) :
    energy I (maximalGeodesic I M p v) a b = (b - a) * ‖v‖ ^ 2 / 2 := by
  rw [(isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn.energy_eq
      (isPreconnected_geodesicInterval.ordConnected.uIcc_subset ha hb),
    curveVelocityWithin_of_mem_nhds (isOpen_geodesicInterval.mem_nhds ha),
    norm_curveVelocity_maximalGeodesic ha]

end TauCeti.Manifold

end
