/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.ExponentialConvergence
import TauCeti.Analysis.SpecialFunctions.Exp.Shift
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Topology.Order.Compact

/-!
# Convergence of prescribed forward gradient trajectories

Let `f` be a `C²` function on a finite-dimensional Hausdorff `C²` manifold with a `C¹` Riemannian
metric. Consider a prescribed negative-gradient solution on `[0, ∞)`. On a boundaryless
manifold, a compact trap with finitely many critical points forces convergence to a critical point
in that trap. In particular this applies to Morse functions, without compactness of the ambient
manifold, and to proper bounded-below Morse functions without a separately supplied trap.

For the distance bound, assume continuity on `[0, ∞)` and require the gradient equation only
on `(0, ∞)`. If the curve has a cluster point `p` satisfying the local square-gradient inequality
`λ * (f y - f p) ≤ ‖grad f y‖²` whenever `f p ≤ f y`, for some `λ > 0`, then its extended distance
`Manifold.riemannianEDist I` to that point is bounded by `C * exp (-c * t)` for some `C, c > 0`
and every `t ≥ 0`. This intrinsic distance induces the topology of the manifold
(`PseudoEMetricSpace.ofRiemannianMetric`), so it is continuous along the curve.
The eventual estimate `IsMIntegralCurveOn.eventually_riemannianEDist_neg_mgradient` uses
`TauCeti.exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient` on a shifted
trajectory, and `TauCeti.exists_tendsto_maximalIntegralCurve_neg_mgradient` supplies compact-trap
convergence. Continuity on the initial compact time interval absorbs that interval into `C`.
No adapted metric or positivity of the Hessian is required, so a trajectory may converge to a
saddle. The distance estimate also holds on manifolds with boundary and at points of
Morse–Bott critical submanifolds. For Morse functions, every point satisfies the two-sided
gradient inequality (`TauCeti.IsMorse.exists_mul_abs_sub_le_norm_mgradient_sq`).
At a critical point this follows from nondegeneracy, and elsewhere it follows by continuity
since the gradient is nonzero.
`TauCeti.IsMorse.exists_riemannianEDist_le_mul_exp_of_mapClusterPt_neg_mgradient`
gives the resulting distance bound.

The comparison with the maximal curve moves the time origin to time `1`, which lies in the
interior of the prescribed curve's domain. The eventual bound therefore needs no
hypothesis on the curve at zero.

## References

* M. Audin and M. Damian, *Morse Theory and Floer Homology*, Springer Universitext, 2014,
  Proposition 2.1.6 and Chapter 2.
-/

public section

open Bundle Filter Function Set Topology TauCeti TauCeti.Manifold
open scoped ContDiff Manifold

section Topological

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 2 M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {γ : ℝ → M} {K : Set M} {p : M}

/-- A prescribed forward negative-gradient curve trapped in a compact set containing only
finitely many critical points converges to a critical point in that set. -/
theorem IsMIntegralCurveOn.exists_tendsto_neg_mgradient
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Ici 0)) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hK : IsCompact K) (hmem : MapsTo γ (Ici 0) K)
    (hfin : (criticalPoints I f ∩ K).Finite) :
    ∃ p ∈ criticalPoints I f ∩ K, Tendsto γ atTop (𝓝 p) := by
  have hγ' := hγ.mono Ioi_subset_Ici_self
  have hmaps := hγ'.mapsTo_maximalIntegralCurve_Ici_zero
    (fun _ _ ↦ hf.contMDiffAt.neg_mgradient_one) one_pos
    (hmem.mono_left (Ici_subset_Ici.mpr zero_le_one))
  obtain ⟨p, hp, hlim⟩ := exists_tendsto_maximalIntegralCurve_neg_mgradient hK
    (hmaps.mono_left inter_subset_right) hf hfin
  exact ⟨p, hp, (hγ'.tendsto_maximalIntegralCurve_iff
    (fun _ _ ↦ hf.contMDiffAt.neg_mgradient_one) one_pos).1 hlim⟩

/-- The limit of a convergent prescribed forward negative-gradient curve is critical. No
compact trap is required as an input: the forward image together with its limit is compact. -/
theorem IsMIntegralCurveOn.mem_criticalPoints_of_tendsto_neg_mgradient
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Ici 0)) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hconv : Tendsto γ atTop (𝓝 p)) : p ∈ criticalPoints I f := by
  have hK : IsCompact (insert p (γ '' Ici 0)) :=
    hγ.continuousOn.isCompact_insert_image_Ici hconv
  have hγ' := hγ.mono Ioi_subset_Ici_self
  have hmaps := hγ'.mapsTo_maximalIntegralCurve_Ici_zero
    (fun _ _ ↦ hf.contMDiffAt.neg_mgradient_one) one_pos (fun t ht ↦
      mem_insert_of_mem p (mem_image_of_mem γ (mem_Ici.mpr (zero_le_one.trans ht))))
  exact mem_criticalPoints_of_mapClusterPt_maximalIntegralCurve_neg_mgradient hK
    (hmaps.mono_left inter_subset_right) hf
    ((hγ'.tendsto_maximalIntegralCurve_iff
      (fun _ _ ↦ hf.contMDiffAt.neg_mgradient_one) one_pos).2 hconv).mapClusterPt

namespace TauCeti

/-- A forward trajectory of a Morse function trapped in a compact set converges to a critical
point belonging to that set, for an arbitrary `C¹` metric. -/
theorem IsMorse.exists_tendsto_of_isMIntegralCurveOn_neg_mgradient
    (hf : IsMorse I f) (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Ici 0))
    (hK : IsCompact K) (hmem : MapsTo γ (Ici 0) K) :
    ∃ p ∈ criticalPoints I f ∩ K, Tendsto γ atTop (𝓝 p) :=
  hγ.exists_tendsto_neg_mgradient (hf.contMDiff.of_le (by norm_num)) hK hmem
    (hf.finite_criticalPoints_inter hK)

/-- Every prescribed forward trajectory of a proper bounded-below Morse function converges to a
critical point. Neither compactness of the manifold nor completeness of the metric is needed. -/
theorem IsMorse.exists_tendsto_of_isMIntegralCurveOn_neg_mgradient_of_isProperMap
    (hf : IsMorse I f) (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Ici 0))
    (hp : IsProperMap f) (hbdd : BddBelow (range f)) :
    ∃ p ∈ criticalPoints I f, Tendsto γ atTop (𝓝 p) := by
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.contMDiff.of_le (by norm_num)
  obtain ⟨p, hp, hlim⟩ := hf.exists_tendsto_maximalIntegralCurve_neg_mgradient hp hbdd (γ 1)
  have hγ' := hγ.mono Ioi_subset_Ici_self
  exact ⟨p, hp, (hγ'.tendsto_maximalIntegralCurve_iff
    (fun _ _ ↦ hf2.contMDiffAt.neg_mgradient_one) one_pos).1 hlim⟩

end TauCeti

end Topological

section Distance

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {γ : ℝ → M} {p : M}

/-- **Eventual exponential decay on an open ray.** Suppose a negative gradient solution on
`(0, ∞)` has a cluster point `p` where the local square-gradient inequality holds for energy
at least `f p`. The extended distance to `p` decays exponentially for all sufficiently large
times. No hypothesis at zero is needed. -/
theorem IsMIntegralCurveOn.eventually_riemannianEDist_neg_mgradient
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Ioi 0)) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hloj : ∃ lam > 0, ∀ᶠ y in 𝓝 p, f p ≤ f y → lam * (f y - f p) ≤ ‖mgradient I f y‖ ^ 2)
    (hp : MapClusterPt p atTop γ) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ t in atTop,
      Manifold.riemannianEDist I (γ t) p ≤ ENNReal.ofReal (C * Real.exp (-(c * t))) := by
  have heq := hγ.eqOn_maximalIntegralCurve_Ici_zero
    (fun _ _ ↦ hf.contMDiffAt.neg_mgradient_one) one_pos
  have hcl : MapClusterPt p atTop (maximalIntegralCurve (-mgradient I f) (γ 1)) := by
    rwa [(heq.eventuallyEq_of_mem (Ici_mem_atTop 0)).mapClusterPt_iff,
      mapClusterPt_comp, map_add_atTop_eq]
  obtain ⟨c, hc, C, hC, hbound⟩ :=
    exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient hloj hcl hf
  refine ⟨c, hc, C * Real.exp c, by positivity, ?_⟩
  filter_upwards [(tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).eventually hbound,
    eventually_ge_atTop (1 : ℝ)] with t ht ht1
  simp only [id_eq] at ht
  have hpoint : maximalIntegralCurve (-mgradient I f) (γ 1) (t - 1) = γ t := by
    simpa only [comp_apply, sub_add_cancel] using
      heq (x := t - 1) (sub_nonneg.mpr ht1)
  rwa [← sub_eq_add_neg, hpoint, exp_neg_mul_sub, mul_one, ← mul_assoc] at ht

/-- If a cluster point of a negative-gradient solution on `(0, ∞)` satisfies a local square-gradient
inequality where the energy is at least its value at that point, and the curve extends continuously
to zero, the Riemannian extended distance to that point decays exponentially.
The bound holds for every nonnegative time. The point may be a saddle or belong to a
Morse–Bott critical submanifold. -/
theorem IsMIntegralCurveOn.exists_riemannianEDist_le_mul_exp_of_mapClusterPt_neg_mgradient
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Ioi 0)) (hγc : ContinuousOn γ (Ici 0))
    (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hloj : ∃ lam > 0, ∀ᶠ y in 𝓝 p, f p ≤ f y → lam * (f y - f p) ≤ ‖mgradient I f y‖ ^ 2)
    (hp : MapClusterPt p atTop γ) :
    ∃ C > 0, ∃ c > 0, ∀ t ≥ 0,
      Manifold.riemannianEDist I (γ t) p ≤ ENNReal.ofReal (C * Real.exp (-(c * t))) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  -- The Riemannian distance is the distance of a pseudo-emetric structure whose topology is that
  -- of `M` by construction, so it is continuous.
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  -- The whole trajectory and its limit lie in one connected set. Distances to the limit are
  -- finite even when the extended distance takes infinite values between components.
  have hconn := (isPreconnected_Ici.image γ hγc).closure
  have hpcl := mapClusterPt_atTop_iff_forall_mem_closure.mp hp 0
  have hfin (t : ℝ) (ht : 0 ≤ t) : Manifold.riemannianEDist I (γ t) p ≠ ⊤ :=
    (riemannianEDist_lt_top_of_isPreconnected I hconn
      (subset_closure (mem_image_of_mem γ ht)) hpcl).ne
  have hcont : ContinuousOn (fun t ↦ (Manifold.riemannianEDist I (γ t) p).toReal) (Ici 0) := by
    simp_rw [← IsRiemannianManifold.out (I := I)]
    exact ENNReal.continuousOn_toReal.comp
      (continuous_edist.comp_continuousOn (hγc.prodMk continuousOn_const))
      fun t ht ↦ by rw [IsRiemannianManifold.out (I := I)]; exact hfin t ht
  obtain ⟨c, hc, C, _, hbound⟩ := hγ.eventually_riemannianEDist_neg_mgradient hf hloj hp
  have hbound' : ∀ᶠ t in atTop,
      (Manifold.riemannianEDist I (γ t) p).toReal ≤ C * Real.exp (-(c * t)) := by
    filter_upwards [hbound] with t ht
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ht
  obtain ⟨B, hB, hBbound⟩ := hcont.exists_forall_le_mul_exp_Ici_of_eventually_le hbound'
  exact ⟨B, hB, c, hc, fun t ht ↦ (ENNReal.le_ofReal_iff_toReal_le (hfin t ht)
    (by positivity)).2 (hBbound t ht)⟩

namespace TauCeti

/-- A negative-gradient trajectory of a Morse function on `(0, ∞)` that extends continuously
to zero converges exponentially to any cluster point. The bound holds for every nonnegative
time without a compact trap. -/
theorem IsMorse.exists_riemannianEDist_le_mul_exp_of_mapClusterPt_neg_mgradient
    (hf : IsMorse I f) (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Ioi 0))
    (hγc : ContinuousOn γ (Ici 0)) (hp : MapClusterPt p atTop γ) :
    ∃ C > 0, ∃ c > 0, ∀ t ≥ 0,
      Manifold.riemannianEDist I (γ t) p ≤ ENNReal.ofReal (C * Real.exp (-(c * t))) := by
  have : IsManifold I 1 M := IsManifold.of_le one_le_two
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  exact hγ.exists_riemannianEDist_le_mul_exp_of_mapClusterPt_neg_mgradient hγc
    (hf.contMDiff.of_le (by norm_cast))
    (exists_mul_sub_le_norm_mgradient_sq_of_abs (hf.exists_mul_abs_sub_le_norm_mgradient_sq p)) hp

end TauCeti

end Distance
