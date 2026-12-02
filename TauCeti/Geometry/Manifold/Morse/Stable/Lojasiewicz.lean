/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable.Retraction
public import TauCeti.Geometry.Manifold.Morse.ExponentialConvergence
import TauCeti.Analysis.Calculus.Lojasiewicz
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance.Truncated

/-!
# Stable sets of a Łojasiewicz critical set of a negative gradient flow on a manifold

Let `f` be a `C²` function on a Hausdorff manifold `M` with a `C¹` Riemannian metric, and let `φ`
be a flow of `-grad f`: a flow whose orbits `t ↦ φ t x` are integral curves of `-grad f`, such as
`TauCeti.globalFlow` when `M` is compact. Let `C` be a compact set on which `f` takes the value
`b`, and suppose that near `C` the function `f` satisfies a **Łojasiewicz gradient inequality**

`‖grad f y‖ ≥ c (f y - b) ^ θ` wherever `f y ≥ b`, with `c > 0` and `θ < 1`.

The exponent `θ` may exceed `1 / 2`, so degenerate critical sets are allowed, such as the critical
sets of the norm square of a moment map. The **stable set** of `C` is the set
`⋃ p ∈ C, φ.stableSet p` of the points whose forward orbits converge to a point of `C`. This file
proves the following.

* **Trapping.** For every neighbourhood `W` of `C`, the forward orbits that start close enough to
  `C` and along which `f` stays at least `b` never leave `W`
  (`TauCeti.eventually_nhdsSet_forall_apply_mem_of_lojasiewicz`). The points of the stable set
  satisfy the condition on `f`, since `f` decreases along orbits to its value `b` at the limit.
* **Locally uniform tails.** On the stable set the orbits converge to their limits locally
  uniformly in the starting point, for the Riemannian distance
  (`TauCeti.eventually_riemannianEDist_limUnder_apply_lt_of_lojasiewicz`), and the limit map
  `x ↦ limUnder atTop (φ · x)` is continuous on the stable set
  (`TauCeti.continuousOn_limUnder_of_lojasiewicz`).
* **Strong deformation retraction.** If `C` consists of critical points, the stable set strong
  deformation retracts onto `C`
  (`TauCeti.exists_strong_deformation_retraction_of_lojasiewicz`).

Moreover `f` is constant on every preconnected set of critical points near each of which a
Łojasiewicz inequality holds (`IsPreconnected.constant_of_subset_criticalPoints`), so such a
connected component of the critical set of `f` is a set `C` as above.

The input is Łojasiewicz's bound on the length of a trajectory
(`TauCeti.pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz`): an orbit segment
near `C` along which `f ≥ b` has Riemannian length, hence moves by a Riemannian distance, at most
`(f x - b) ^ (1 - θ) / (c (1 - θ))`. The topological consequences of such a bound hold for every
flow on a metric space with a Lyapunov function and are proved in
`TauCeti.Dynamics.Flow.Stable.Retraction`. They are applied here in the truncated Riemannian
distance `TauCeti.MetricSpace.ofTruncatedRiemannianEDist`, a metric inducing the topology of `M`
whether or not `M` is connected. This is the manifold counterpart of
`TauCeti.Analysis.Calculus.Morse.Lojasiewicz.Retraction`, which treats Hilbert spaces.

## References

* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. 51 (2005),
  117–127, arXiv:math/0410568, proof of Theorem 1.1.
* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, CNRS, Paris, 1963, 87–89.
-/

public section

open Bundle Filter Manifold Metric Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

namespace TauCeti

/-! ### Constancy on critical sets -/

section Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → ℝ}

/-- **A function is constant on a preconnected set of critical points at which it satisfies
Łojasiewicz inequalities.** If near each point `p` of a preconnected set `K` of critical points of
`f` there are `c > 0` and `θ` with `c |f y - f p| ^ θ ≤ ‖grad f y‖`, then `f` takes the same value
at all points of `K`. In particular this applies to every connected component of the critical set
of a function satisfying a Łojasiewicz inequality near each of its critical points. -/
theorem _root_.IsPreconnected.constant_of_subset_criticalPoints {K : Set M} (hK : IsPreconnected K)
    (hKc : K ⊆ criticalPoints I f)
    (hL : ∀ p ∈ K, ∃ c > 0, ∃ θ : ℝ, ∀ᶠ y in 𝓝 p, c * |f y - f p| ^ θ ≤ ‖mgradient I f y‖)
    {x y : M} (hx : x ∈ K) (hy : y ∈ K) : f x = f y := by
  -- `f` is locally constant on `K`: near a point `p` of `K`, the inequality at another critical
  -- point `q` reads `c |f q - f p| ^ θ ≤ 0`.
  have hloc : IsLocallyConstant fun q : K ↦ f q := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun p ↦ ?_
    obtain ⟨c, hc, θ, hp⟩ := hL p p.property
    filter_upwards [(continuous_subtypeVal.tendsto p).eventually hp] with q hq
    have h0 : mgradient I f q = 0 := by simpa [mgradient_eq_zero_iff] using hKc q.property
    rw [h0, norm_zero] at hq
    have hpow : |f q - f p| ^ θ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hq hc) (Real.rpow_nonneg (abs_nonneg _) _)
    exact sub_eq_zero.1 (abs_eq_zero.1 ((Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _)).1 hpow).1)
  have := isPreconnected_iff_preconnectedSpace.1 hK
  exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

end Constant

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I 2 M]
  [BoundarylessManifold I M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {φ : Flow ℝ M} {C : Set M} {b c θ : ℝ}

/-! ### Orbits of a flow of `-grad f` -/

omit [T2Space M] [BoundarylessManifold I M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] in
/-- The maximal integral curves of `-grad f` are defined for all time. -/
private theorem maximalIntegralCurveInterval_eq_univ
    (hφ : ∀ x, IsMIntegralCurve (fun t ↦ φ t x) (-mgradient I f)) (x : M) :
    maximalIntegralCurveInterval (-mgradient I f) x = univ := by
  refine eq_univ_of_forall fun t ↦ ?_
  have habs := abs_nonneg t
  exact ((hφ x).isMIntegralCurveOn (Ioo (-(|t| + 1)) (|t| + 1))).subset_maximalIntegralCurveInterval
    ⟨by linarith, by linarith⟩ (Flow.map_zero_apply φ x)
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

section Orbit

variable (hf : ContMDiff I 𝓘(ℝ) 2 f) (hφ : ∀ x, IsMIntegralCurve (fun t ↦ φ t x) (-mgradient I f))
include hf hφ

/-- The orbits of a flow of `-grad f` are the maximal integral curves of `-grad f`. -/
private theorem apply_eq_maximalIntegralCurve (t : ℝ) (x : M) :
    φ t x = maximalIntegralCurve (-mgradient I f) x t := by
  have h := (hφ x).maximalIntegralCurve_eq (contMDiff_neg_mgradient_one hf) t
  rw [Flow.map_zero_apply] at h
  exact h.symm

/-- **Critical points are rest points of a flow of `-grad f`.** -/
theorem apply_eq_self_of_mem_criticalPoints {p : M} (hp : p ∈ criticalPoints I f) (t : ℝ) :
    φ t p = p := by
  have h0 : (-mgradient I f) p = 0 := by
    simpa [mgradient_eq_zero_iff] using hp
  rw [apply_eq_maximalIntegralCurve hf hφ]
  exact (isMIntegralCurve_const h0).maximalIntegralCurve_eq (contMDiff_neg_mgradient_one hf) t

/-- `f` decreases along the orbits of a flow of `-grad f`. -/
private theorem antitone_apply (x : M) : Antitone fun t ↦ f (φ t x) := by
  have h := antitoneOn_comp_maximalIntegralCurve_neg_mgradient (x := x) hf
  rw [maximalIntegralCurveInterval_eq_univ hφ x, antitoneOn_univ] at h
  simpa only [apply_eq_maximalIntegralCurve hf hφ] using h

/-- **Displacement of an orbit segment under a Łojasiewicz inequality.** If
`‖grad f y‖ ≥ c (f y - b) ^ θ` on `U` wherever `f y ≥ b`, with `c > 0` and `θ < 1`, then an orbit
segment of a flow of `-grad f` that lies in `U` and ends with `f ≥ b` moves by a Riemannian
distance at most `(f x - b) ^ (1 - θ) / (c (1 - θ))`. -/
private theorem riemannianEDist_apply_le (hc : 0 < c) (hθ : θ < 1) {U : Set M}
    (hL : ∀ y ∈ U, b ≤ f y → c * (f y - b) ^ θ ≤ ‖mgradient I f y‖) {x : M} {T : ℝ}
    (hT : 0 ≤ T) (hU : ∀ t ∈ Icc 0 T, φ t x ∈ U) (hb : b ≤ f (φ T x)) :
    riemannianEDist I (φ T x) x ≤ ENNReal.ofReal ((f x - b) ^ (1 - θ) / (c * (1 - θ))) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  simp only [apply_eq_maximalIntegralCurve hf hφ] at hU hb ⊢
  have hint := maximalIntegralCurveInterval_eq_univ hφ x
  have hbt : ∀ t ∈ Icc 0 T, b ≤ f (maximalIntegralCurve (-mgradient I f) x t) := fun t ht ↦
    hb.trans (by simpa only [apply_eq_maximalIntegralCurve hf hφ] using antitone_apply hf hφ x ht.2)
  rw [riemannianEDist_comm]
  refine (riemannianEDist_le_pathELength
    ((contMDiffOn_maximalIntegralCurve_neg_mgradient hf).mono (by simp [hint]))
    maximalIntegralCurve_zero rfl hT).trans
    ((pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz hf hθ hc hT (by simp [hint])
      hb fun t ht ↦ hL _ (hU t (Ico_subset_Icc_self ht)) (hbt t (Ico_subset_Icc_self ht))).trans
      (ENNReal.ofReal_le_ofReal ?_))
  rw [maximalIntegralCurve_zero]
  gcongr
  exact sub_le_self _ (Real.rpow_nonneg (sub_nonneg.2 hb) _)

end Orbit

/-! ### The truncated Riemannian distance along orbits -/

section Metric

variable (hf : ContMDiff I 𝓘(ℝ) 2 f) (hφ : ∀ x, IsMIntegralCurve (fun t ↦ φ t x) (-mgradient I f))
  (hc : 0 < c) (hθ : θ < 1)
include hf hφ hc hθ

/-- The displacement bound in the truncated Riemannian distance, in the form taken by the results
on flows with a Lyapunov function, on the set where the Łojasiewicz inequality holds. -/
private theorem forall_dist_apply_le
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] [T3Space M] :
    let : MetricSpace M := MetricSpace.ofTruncatedRiemannianEDist I M
    ∀ x T, 0 ≤ T →
      (∀ t ∈ Icc 0 T, φ t x ∈ {y | b ≤ f y → c * (f y - b) ^ θ ≤ ‖mgradient I f y‖}) →
        b ≤ f (φ T x) → dist (φ T x) x ≤ (f x - b) ^ (1 - θ) / (c * (1 - θ)) := by
  intro _ x T hT hU hb
  have hbx : b ≤ f x := by simpa using hb.trans (antitone_apply hf hφ x hT)
  exact MetricSpace.dist_ofTruncatedRiemannianEDist_le_of_riemannianEDist_le
    (div_nonneg (Real.rpow_nonneg (sub_nonneg.2 hbx) _)
      (mul_nonneg hc.le (sub_pos.2 hθ).le))
    (riemannianEDist_apply_le hf hφ hc hθ
      (U := {y | b ≤ f y → c * (f y - b) ^ θ ≤ ‖mgradient I f y‖}) (x := x) (fun _ hy ↦ hy) hT hU
      hb)

end Metric

/-! ### Trapping, convergence and retraction -/

section Retraction

variable (hf : ContMDiff I 𝓘(ℝ) 2 f) (hφ : ∀ x, IsMIntegralCurve (fun t ↦ φ t x) (-mgradient I f))
  (hC : IsCompact C) (hCb : ∀ p ∈ C, f p = b) (hc : 0 < c) (hθ : θ < 1)
  (hL : ∀ᶠ y in 𝓝ˢ C, b ≤ f y → c * (f y - b) ^ θ ≤ ‖mgradient I f y‖)
include hf hφ hC hCb hc hθ hL

/-- **Trapping near a Łojasiewicz critical set.** Let `φ` be a flow of `-grad f`, and suppose
`‖grad f y‖ ≥ c (f y - b) ^ θ` with `c > 0` and `θ < 1` near the compact set `C`, on which `f = b`,
wherever `f y ≥ b`. Then for every neighbourhood `W` of `C`, every forward orbit starting close
enough to `C` along which `f` stays at least `b` remains in `W`. -/
theorem eventually_nhdsSet_forall_apply_mem_of_lojasiewicz {W : Set M} (hW : W ∈ 𝓝ˢ C) :
    ∀ᶠ y in 𝓝ˢ C, (∀ t, 0 ≤ t → b ≤ f (φ t y)) → ∀ t, 0 ≤ t → φ t y ∈ W := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : MetricSpace M := MetricSpace.ofTruncatedRiemannianEDist I M
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  -- A thickening of `C` lies in `W` and in the set where the Łojasiewicz inequality holds.
  obtain ⟨δ, hδ, hδW⟩ := (hasBasis_nhdsSet_thickening hC).mem_iff.1
    (inter_mem hW (eventually_iff.1 hL))
  -- Below a small excess `η` of `f` over `b`, the length bound is less than `δ / 2`.
  obtain ⟨η, hη, hηΨ⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    ((tendsto_order.1 (tendsto_rpow_one_sub_div_nhdsGE_zero (c := c) hθ)).2 (δ / 2) (half_pos hδ))
  have hfη : {y | f y < b + η} ∈ 𝓝ˢ C :=
    (isOpen_lt hf.continuous continuous_const).mem_nhdsSet.2 fun p hp ↦ by
      simpa [hCb p hp] using hη
  filter_upwards [thickening_mem_nhdsSet C (half_pos hδ), hfη] with y hy hyη hb t ht
  have hyC : infDist y C < δ / 2 := (mem_thickening_iff_infDist_lt hCne).1 hy
  have hb0 : b ≤ f y := by simpa using hb 0 le_rfl
  have hΨ : (f y - b) ^ (1 - θ) / (c * (1 - θ)) < δ / 2 :=
    hηΨ ⟨sub_nonneg.2 hb0, by linarith [show f y < b + η from hyη]⟩
  have hdist : dist (φ t y) y ≤ (f y - b) ^ (1 - θ) / (c * (1 - θ)) :=
    Flow.dist_apply_le_of_infDist_lt (Ψ := fun e ↦ e ^ (1 - θ) / (c * (1 - θ))) hCne
      (hδW.trans inter_subset_right)
      (forall_dist_apply_le hf hφ hc hθ) (hyC.trans (half_lt_self hδ)) (by linarith) hb ht
  -- The orbit stays within `δ` of `C`, so in `W`.
  refine (hδW ((mem_thickening_iff_infDist_lt hCne).2 ?_)).1
  linarith [infDist_le_infDist_add_dist (x := φ t y) (y := y) (s := C)]

variable [Nonempty M]

/-- **Orbits converge locally uniformly on the stable set of a Łojasiewicz critical set.** Under
the hypotheses of `TauCeti.eventually_nhdsSet_forall_apply_mem_of_lojasiewicz`, on the stable set
`⋃ p ∈ C, φ.stableSet p` of `C` the orbits of `φ` converge to their limits locally uniformly in the
starting point: for every point `x` of the stable set and every `ε > 0`, the Riemannian distance
from `φ t y` to the limit of the orbit of `y` is less than `ε` for all large `t` and all `y` of
the stable set near `x`. -/
theorem eventually_riemannianEDist_limUnder_apply_lt_of_lojasiewicz {x : M}
    (hx : x ∈ ⋃ p ∈ C, φ.stableSet p) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ q in atTop ×ˢ 𝓝[⋃ p ∈ C, φ.stableSet p] x,
      riemannianEDist I (limUnder atTop fun t ↦ φ t q.2) (φ q.1 q.2) < ε := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : MetricSpace M := MetricSpace.ofTruncatedRiemannianEDist I M
  have h := tendstoLocallyUniformlyOn_iff_filter.1
    (Flow.tendstoLocallyUniformlyOn_limUnder_biUnion_stableSet hf.continuous
      (antitone_apply hf hφ) hC hCb (eventually_iff.1 hL) (tendsto_rpow_one_sub_div_nhdsGE_zero hθ)
      (forall_dist_apply_le hf hφ hc hθ))
    x hx
  -- A truncated distance less than `min ε 1` is a Riemannian distance less than `ε`.
  have hε' : 0 < (min ε 1).toReal := ENNReal.toReal_pos (by simp [hε.ne']) (by simp)
  filter_upwards [h _ (dist_mem_uniformity hε')] with q hq
  have := (MetricSpace.dist_ofTruncatedRiemannianEDist_lt_iff
    ((ENNReal.toReal_mono (by simp) (min_le_right _ _)).trans_eq ENNReal.toReal_one)).1 hq
  rw [ENNReal.ofReal_toReal (by simp)] at this
  exact this.trans_le (min_le_left _ _)

/-- **The limit map is continuous on the stable set of a Łojasiewicz critical set.** Under the
hypotheses of `TauCeti.eventually_nhdsSet_forall_apply_mem_of_lojasiewicz`, the map sending a point
of the stable set `⋃ p ∈ C, φ.stableSet p` of `C` to the limit of its orbit is continuous on that
stable set. -/
theorem continuousOn_limUnder_of_lojasiewicz :
    ContinuousOn (fun x ↦ limUnder atTop fun t ↦ φ t x) (⋃ p ∈ C, φ.stableSet p) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : MetricSpace M := MetricSpace.ofTruncatedRiemannianEDist I M
  exact Flow.continuousOn_limUnder_biUnion_stableSet hf.continuous (antitone_apply hf hφ) hC hCb
    (eventually_iff.1 hL) (tendsto_rpow_one_sub_div_nhdsGE_zero hθ)
    (forall_dist_apply_le hf hφ hc hθ)

omit [Nonempty M]

/-- **The stable set of a Łojasiewicz critical set deformation retracts onto it.** Let `φ` be a
flow of `-grad f` and `C` a compact set of critical points of `f`, on which `f = b`, near which
`‖grad f y‖ ≥ c (f y - b) ^ θ` with `c > 0` and `θ < 1` wherever `f y ≥ b`. Then the stable set
`⋃ p ∈ C, φ.stableSet p` of `C` strong deformation retracts onto `C`. -/
theorem exists_strong_deformation_retraction_of_lojasiewicz (hCcrit : C ⊆ criticalPoints I f) :
    ∃ r : C(↥(⋃ p ∈ C, φ.stableSet p), C),
      (∀ p, r (ContinuousMap.inclusion (Flow.subset_biUnion_stableSet fun _ hp ↦
        apply_eq_self_of_mem_criticalPoints hf hφ (hCcrit hp)) p) = p) ∧
      (ContinuousMap.id _).HomotopicRel
        ((ContinuousMap.inclusion (Flow.subset_biUnion_stableSet fun _ hp ↦
          apply_eq_self_of_mem_criticalPoints hf hφ (hCcrit hp))).comp r) {x | (x : M) ∈ C} := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : MetricSpace M := MetricSpace.ofTruncatedRiemannianEDist I M
  rcases isEmpty_or_nonempty M with hM | hM
  · -- On an empty manifold the stable set is empty, and every map out of it is the identity.
    refine ⟨⟨fun x ↦ isEmptyElim (x : M), continuous_of_discreteTopology⟩,
      fun p ↦ isEmptyElim (p : M), ?_⟩
    -- Both maps out of the empty stable set are the identity.
    convert ContinuousMap.HomotopicRel.refl _ using 2
    exact ContinuousMap.ext fun x ↦ isEmptyElim (x : M)
  exact Flow.exists_strong_deformation_retraction_biUnion_stableSet hf.continuous
    (antitone_apply hf hφ) hC hCb (eventually_iff.1 hL) (tendsto_rpow_one_sub_div_nhdsGE_zero hθ)
    (forall_dist_apply_le hf hφ hc hθ)
    fun _ hp ↦ apply_eq_self_of_mem_criticalPoints hf hφ (hCcrit hp)

end Retraction

end TauCeti
