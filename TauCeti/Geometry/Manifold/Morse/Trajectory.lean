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

/-!
# Convergence of prescribed forward gradient trajectories

The maximal negative-gradient flow estimates also apply to any prescribed integral curve on
`[0, ∞)`. A compact trap with finitely many critical points forces convergence to a critical point
in that trap. In particular this applies to Morse functions, without compactness of the ambient
manifold, and to proper bounded-below Morse functions without a separately supplied trap.

If a forward curve converges to a nondegenerate critical point, its Riemannian extended distance
`Manifold.riemannianEDist I` to that point is bounded by `C * exp (-c * t)` for every `t ≥ 0`. This
is the intrinsic distance of the metric on the tangent bundle, so no metric space structure on `M`
is assumed; it induces the topology of `M` (`PseudoEMetricSpace.ofRiemannianMetric`), so it is
continuous along the curve. The existing eventual estimate
`TauCeti.exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient` supplies the tail
bound, and `TauCeti.exists_tendsto_maximalIntegralCurve_neg_mgradient` supplies compact-trap
convergence. Continuity on the initial compact time interval absorbs that interval into `C`.
No adapted metric or positivity of the Hessian is required, so a trajectory may converge to a
saddle. For Morse functions, convergence alone supplies the nondegenerate critical point:
`IsMIntegralCurveOn.mem_criticalPoints_of_tendsto_neg_mgradient` proves criticality of the limit,
and `TauCeti.IsMorse.exists_riemannianEDist_le_mul_exp_of_tendsto_neg_mgradient` gives the distance
bound.

The comparison with the maximal curve moves the time origin to time `1`, which lies in the
interior of the prescribed curve's domain. It therefore does not require a two-sided derivative
of the prescribed curve at its initial endpoint.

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
  let : Inhabited (Ici (0 : ℝ)) := ⟨0, le_rfl⟩
  have hlim : Tendsto (fun t : Ici (0 : ℝ) ↦ γ t) (cocompact (Ici (0 : ℝ))) (𝓝 p) := by
    rw [cocompact_eq_atTop]
    exact tendsto_comp_val_Ici_atTop.mpr hconv
  have hK : IsCompact (insert p (γ '' Ici 0)) := by
    simpa only [image_eq_range] using
      hlim.isCompact_insert_range_of_cocompact hγ.continuousOn.domRestrict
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
  [T2Space M] [IsManifold I 2 M] [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {γ : ℝ → M} {p : M}

/-- Transfer the eventual maximal-flow estimate to a prescribed forward curve. -/
private theorem eventually_riemannianEDist_neg_mgradient
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Ici 0)) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hp : IsManifoldNondegenerateCriticalPoint I f p) (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ t in atTop,
      Manifold.riemannianEDist I (γ t) p ≤ ENNReal.ofReal (C * Real.exp (-(c * t))) := by
  have hγ' := hγ.mono Ioi_subset_Ici_self
  have heq := hγ'.eqOn_maximalIntegralCurve_Ici_zero
    (fun _ _ ↦ hf.contMDiffAt.neg_mgradient_one) one_pos
  have hlim := (hγ'.tendsto_maximalIntegralCurve_iff
    (fun _ _ ↦ hf.contMDiffAt.neg_mgradient_one) one_pos).2 hconv
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  obtain ⟨c, hc, C, hC, hbound⟩ :=
    exists_riemannianEDist_le_mul_exp_maximalIntegralCurve_neg_mgradient hp.mem_criticalPoints
      hp.exists_mul_abs_sub_le_norm_mgradient_sq hlim hf
  refine ⟨c, hc, C * Real.exp c, by positivity, ?_⟩
  filter_upwards [(tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id).eventually hbound,
    eventually_ge_atTop (1 : ℝ)] with t ht ht1
  simp only [id_eq] at ht
  have hpoint : maximalIntegralCurve (-mgradient I f) (γ 1) (t - 1) = γ t := by
    simpa only [comp_apply, sub_add_cancel] using
      heq (x := t - 1) (sub_nonneg.mpr ht1)
  rwa [← sub_eq_add_neg, hpoint, exp_neg_mul_sub, mul_one, ← mul_assoc] at ht

/-- A prescribed forward negative-gradient curve converging to a nondegenerate critical point
satisfies an exponential bound on its Riemannian extended distance to that point, for every
nonnegative time and not only eventually. No metric space structure on `M` is assumed. The limit
may be a saddle. -/
theorem IsMIntegralCurveOn.exists_riemannianEDist_le_mul_exp_of_tendsto_neg_mgradient
    (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Ici 0)) (hf : ContMDiff I 𝓘(ℝ) 2 f)
    (hp : IsManifoldNondegenerateCriticalPoint I f p) (hconv : Tendsto γ atTop (𝓝 p)) :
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
  have hconn := (isPreconnected_Ici.image γ hγ.continuousOn).closure
  have hpcl : p ∈ closure (γ '' Ici 0) :=
    mem_closure_of_tendsto hconv (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using mem_image_of_mem γ ht)
  have hfin (t : ℝ) (ht : 0 ≤ t) : Manifold.riemannianEDist I (γ t) p ≠ ⊤ :=
    (riemannianEDist_lt_top_of_isPreconnected I hconn
      (subset_closure (mem_image_of_mem γ ht)) hpcl).ne
  have hcont : ContinuousOn (fun t ↦ (Manifold.riemannianEDist I (γ t) p).toReal) (Ici 0) := by
    simp_rw [← IsRiemannianManifold.out (I := I)]
    exact ENNReal.continuousOn_toReal.comp
      (continuous_edist.comp_continuousOn (hγ.continuousOn.prodMk continuousOn_const))
      fun t ht ↦ by rw [IsRiemannianManifold.out (I := I)]; exact hfin t ht
  obtain ⟨c, hc, C, _, hbound⟩ := eventually_riemannianEDist_neg_mgradient hγ hf hp hconv
  have hbound' : ∀ᶠ t in atTop,
      (Manifold.riemannianEDist I (γ t) p).toReal ≤ C * Real.exp (-(c * t)) := by
    filter_upwards [hbound] with t ht
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ht
  obtain ⟨B, hB, hBbound⟩ := hcont.exists_forall_le_mul_exp_Ici_of_eventually_le hbound'
  exact ⟨B, hB, c, hc, fun t ht ↦ (ENNReal.le_ofReal_iff_toReal_le (hfin t ht)
    (by positivity)).2 (hBbound t ht)⟩

namespace TauCeti

/-- A convergent prescribed forward trajectory of a Morse function satisfies an exponential bound
on its Riemannian extended distance to the limit, for every nonnegative time. No compact trap,
criticality hypothesis on the limit or metric space structure on `M` needs to be supplied. -/
theorem IsMorse.exists_riemannianEDist_le_mul_exp_of_tendsto_neg_mgradient
    (hf : IsMorse I f) (hγ : IsMIntegralCurveOn γ (-mgradient I f) (Ici 0))
    (hconv : Tendsto γ atTop (𝓝 p)) :
    ∃ C > 0, ∃ c > 0, ∀ t ≥ 0,
      Manifold.riemannianEDist I (γ t) p ≤ ENNReal.ofReal (C * Real.exp (-(c * t))) := by
  have hf2 : ContMDiff I 𝓘(ℝ) 2 f := hf.contMDiff.of_le (by norm_num)
  exact hγ.exists_riemannianEDist_le_mul_exp_of_tendsto_neg_mgradient hf2
    (hf.isManifoldNondegenerateCriticalPoint_of_mem_criticalPoints
      (hγ.mem_criticalPoints_of_tendsto_neg_mgradient hf2 hconv)) hconv

end TauCeti

end Distance
