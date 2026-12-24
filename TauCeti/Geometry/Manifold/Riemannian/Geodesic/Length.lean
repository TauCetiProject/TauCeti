/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.ArcLength
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.PathELength
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Length of geodesics

A geodesic has constant speed on a preconnected parameter set, so its directed Riemannian length
from parameter `s` to `t` is its speed times `ENNReal.ofReal (t - s)`; the length is zero when
`t < s`. For maximal geodesics this gives the Lipschitz bound used in the metric-completeness
argument for geodesic completeness.

## Main results

* `TauCeti.Manifold.IsGeodesicCurveOn.pathELength_eq`: on a preconnected parameter set, the
  directed length of a geodesic is its speed times the elapsed time.
* `TauCeti.Manifold.IsGeodesicCurveOn.pathELength_lt_of_energy_lt`: a piecewise `C¹` path
  with less energy than a geodesic on the same closed interval is shorter.
* `TauCeti.Manifold.norm_curveVelocityWithin_maximalGeodesic`: the velocity of a maximal geodesic
  has the norm of its initial velocity throughout its interval.
* `TauCeti.Manifold.pathELength_maximalGeodesic`: its directed length from `s` to `t` is its
  initial speed times `ENNReal.ofReal (t - s)`.
* `TauCeti.Manifold.pathELength_riemannianExp_smul_of_mem_geodesicInterval`: the radial
  exponential curve has the same directed length formula whenever `s` and `t` belong to
  `geodesicInterval`.
* `TauCeti.Manifold.riemannianEDist_riemannianExp_smul_le`: the intrinsic distance along
  a radial geodesic is bounded by its speed times the elapsed time.
* `TauCeti.Manifold.riemannianEDist_riemannianExp_le`: the intrinsic distance from `p` to `exp_p v`
  is at most `‖v‖ₑ`.
* `TauCeti.Manifold.mem_expDomain_of_enorm_le_riemannianEDist`: a vector `v` whose extended norm is
  at most the intrinsic distance from `p` to `exp_p v` lies in the domain of `exp_p`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 7, §2.
* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Ch. 6.
-/

public section

open Bundle Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

section ConstantSpeed

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {γ : ℝ → M} {s : Set ℝ}

/-- On an interval with endpoints in its preconnected domain, the directed length of a geodesic
from `a` to `b` is its speed at any chosen time in that domain times `ENNReal.ofReal (b - a)`. The
domain need not be open, so this applies to geodesic segments on closed intervals. -/
theorem IsGeodesicCurveOn.pathELength_eq (h : IsGeodesicCurveOn I γ s) (hconn : IsPreconnected s)
    {a b c : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    pathELength I γ a b = ‖curveVelocityWithin I γ s c‖ₑ * ENNReal.ofReal (b - a) := by
  have hsub : Icc a b ⊆ s := hconn.ordConnected.out ha hb
  have key : ∀ t ∈ Ioo a b,
      ‖mfderiv 𝓘(ℝ, ℝ) I γ t 1‖ₑ = ‖curveVelocityWithin I γ s c‖ₑ := by
    intro t ht
    have hnhds : s ∈ 𝓝 t :=
      mem_nhds_iff.2 ⟨Ioo a b, Ioo_subset_Icc_self.trans hsub, isOpen_Ioo, ht⟩
    have hvel : mfderiv 𝓘(ℝ, ℝ) I γ t 1 = curveVelocityWithin I γ s t :=
      ((curveVelocityWithin_of_mem_nhds hnhds).trans (curveVelocity_apply (I := I))).symm
    rw [hvel, ← ofReal_norm, ← ofReal_norm,
      h.norm_curveVelocityWithin_eq hconn (hsub (Ioo_subset_Icc_self ht)) hc]
  rw [pathELength_eq_lintegral_mfderiv_Ioo, setLIntegral_congr_fun measurableSet_Ioo key,
    setLIntegral_const, Real.volume_Ioo]

/-- A piecewise `C¹` curve of lower energy than a geodesic on the same closed parameter
interval has strictly smaller Riemannian length. -/
theorem IsGeodesicCurveOn.pathELength_lt_of_energy_lt {η : ℝ → M} {a b : ℝ}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hη : IsPiecewiseContMDiffOn I 1 η a b)
    (hE : energy I η a b < energy I γ a b) :
    pathELength I η a b < pathELength I γ a b := by
  have := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
    (F := E) (V := fun x : M ↦ TangentSpace I x)
  have ha : a ∈ Icc a b := left_mem_Icc.2 hη.lt.le
  have hb : b ∈ Icc a b := right_mem_Icc.2 hη.lt.le
  rw [hγ.energy_eq (uIcc_of_le hη.lt.le ▸ Subset.rfl)] at hE
  rw [hγ.pathELength_eq isPreconnected_Icc ha hb ha, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _)]
  exact hη.pathELength_lt_of_energy_lt (norm_nonneg _) hE

end ConstantSpeed

section Velocity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- A geodesic with distinct endpoints has nonzero velocity at each interior parameter. -/
theorem IsGeodesicCurveOn.curveVelocity_ne_zero_of_endpoints_ne
    {a b : ℝ} {γ : ℝ → M}
    (hγ : IsGeodesicCurveOn I γ (Icc a b)) (hne : γ a ≠ γ b)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    curveVelocity I γ t ≠ 0 := by
  intro hzero
  have hab := ht.1.le.trans ht.2.le
  have hlen := hγ.pathELength_eq isPreconnected_Icc (left_mem_Icc.mpr hab)
    (right_mem_Icc.mpr hab) (Ioo_subset_Icc_self ht)
  rw [curveVelocityWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hzero,
    eNorm_zero, zero_mul] at hlen
  have hd := IsRiemannianManifold.edist_le_pathELength
    (hγ.contMDiffOn.of_le (by norm_num)) hab
  rw [hlen, nonpos_iff_eq_zero, edist_eq_zero] at hd
  exact hne hd

end Velocity

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

variable {p : M} {v : TangentSpace I p}

/-- At every parameter of its maximal interval, the maximal geodesic from `p` with initial
velocity `v` has velocity of norm `‖v‖`. -/
theorem norm_curveVelocityWithin_maximalGeodesic {t : ℝ} (ht : t ∈ geodesicInterval I M p v) :
    ‖curveVelocityWithin I (maximalGeodesic I M p v) (geodesicInterval I M p v) t‖ = ‖v‖ := by
  have h := isGeodesicCurveOnFrom_maximalGeodesic (I := I) (M := M) p v
  rw [h.isGeodesicCurveOn.norm_curveVelocityWithin_eq isPreconnected_geodesicInterval ht
    zero_mem_geodesicInterval]
  exact congrArg (fun z : TangentBundle I M ↦ ‖z.snd‖) h.initial_eq

/-- The directed length from `s` to `t` of the maximal geodesic from `p` with initial velocity `v`
is `‖v‖ * ENNReal.ofReal (t - s)`, and hence is zero when `t < s`. -/
theorem pathELength_maximalGeodesic {s t : ℝ} (hs : s ∈ geodesicInterval I M p v)
    (ht : t ∈ geodesicInterval I M p v) :
    pathELength I (maximalGeodesic I M p v) s t = ‖v‖ₑ * ENNReal.ofReal (t - s) := by
  rw [(isGeodesicCurveOnFrom_maximalGeodesic p v).isGeodesicCurveOn.pathELength_eq
    isPreconnected_geodesicInterval hs ht zero_mem_geodesicInterval, ← ofReal_norm, ← ofReal_norm,
    norm_curveVelocityWithin_maximalGeodesic zero_mem_geodesicInterval]

/-- The directed length from `s` to `t` of the radial exponential curve from `p` with initial
velocity `v` is `‖v‖ₑ * ENNReal.ofReal (t - s)` whenever `s` and `t` belong to
`geodesicInterval I M p v`. -/
theorem pathELength_riemannianExp_smul_of_mem_geodesicInterval {s t : ℝ}
    (hs : s ∈ geodesicInterval I M p v) (ht : t ∈ geodesicInterval I M p v) :
    pathELength I (fun u : ℝ ↦ riemannianExp I M p (u • v)) s t =
      ‖v‖ₑ * ENNReal.ofReal (t - s) := by
  rw [funext (riemannianExp_smul p v), pathELength_maximalGeodesic hs ht]

/-- Intrinsic distance along a radial geodesic is at most its speed times elapsed time. -/
theorem riemannianEDist_riemannianExp_smul_le {s t : ℝ} (hst : s ≤ t)
    (hs : s ∈ geodesicInterval I M p v) (ht : t ∈ geodesicInterval I M p v) :
    riemannianEDist I (riemannianExp I M p (s • v)) (riemannianExp I M p (t • v)) ≤
      ‖v‖ₑ * ENNReal.ofReal (t - s) := by
  have h := (isGeodesicCurveOnFrom_riemannianExp_smul p v).isGeodesicCurveOn
  have hsmooth : CMDiff[Icc s t] 1 (fun u : ℝ ↦ riemannianExp I M p (u • v)) :=
    (h.contMDiffOn.mono (ordConnected_geodesicInterval.out hs ht)).of_le (by norm_num)
  exact (riemannianEDist_le_pathELength hsmooth rfl rfl hst).trans_eq
    (pathELength_riemannianExp_smul_of_mem_geodesicInterval hs ht)

/-- The intrinsic distance from `p` to `exp_p v` is at most `‖v‖ₑ`, for every tangent vector `v`
at `p`. -/
theorem riemannianEDist_riemannianExp_le (p : M) (v : TangentSpace I p) :
    riemannianEDist I p (riemannianExp I M p v) ≤ ‖v‖ₑ := by
  by_cases hv : v ∈ expDomain I M p
  · simpa using riemannianEDist_riemannianExp_smul_le zero_le_one zero_mem_geodesicInterval
      (mem_expDomain_iff.1 hv)
  · simp [hv, riemannianEDist_self]

omit [T2Space M] in
/-- A tangent vector `v` with `‖v‖ₑ ≤ riemannianEDist I p (exp_p v)` lies in the domain of `exp_p`:
off the domain `exp_p v` is the junk value `p`, which forces `v = 0`. -/
theorem mem_expDomain_of_enorm_le_riemannianEDist
    (hmin : ‖v‖ₑ ≤ riemannianEDist I p (riemannianExp I M p v)) : v ∈ expDomain I M p := by
  by_contra hv
  rw [riemannianExp_of_notMem_expDomain hv, riemannianEDist_self, nonpos_iff_eq_zero,
    eNorm_eq_zero] at hmin
  exact hv (hmin ▸ zero_mem_expDomain p)

end TauCeti.Manifold

end
