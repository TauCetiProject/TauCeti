/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.Stable.Retraction
public import TauCeti.Geometry.Manifold.Flow.Complete
public import TauCeti.Geometry.Manifold.Morse.ExponentialConvergence
import Mathlib.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.Riemannian.Distance

/-!
# Stable sets of a Łojasiewicz critical set

Let `M` be a boundaryless manifold with a `C¹` Riemannian metric, let `f : M → ℝ` be `C²` with a
complete negative gradient `-grad f` (for instance, `M` compact), and let `C` be a compact set of
critical points of `f` on which `f` takes the value `b`. The **stable set** of `C`
(`TauCeti.negGradientStableSet`) consists of the points whose trajectory under the negative
gradient flow of `f` converges to a point of `C`. For a point `x` of it, write `ℓ x` for the limit
of its trajectory, `limUnder atTop (γ_x)`, a point of `C`
(`TauCeti.limUnder_mem_of_mem_negGradientStableSet`).

Suppose that near `C` the function `f` satisfies a **Łojasiewicz gradient inequality** where
`f ≥ b`:

`c (f y - b) ^ θ ≤ ‖grad f y‖` whenever `b ≤ f y`, with `c > 0` and `θ < 1`.

The exponent `θ` may exceed `1 / 2`, so the critical points need not be nondegenerate in any
sense, nor isolated, and `C` need not be a submanifold. Under this hypothesis:

* **trapping**: for every neighbourhood `W` of `C`, the forward trajectories that start close
  enough to `C` and along which `f` stays at least `b` never leave `W`
  (`TauCeti.eventually_nhdsSet_forall_maximalIntegralCurve_mem_of_lojasiewicz`). The points of the
  stable set satisfy the condition on `f`, since `f` decreases along trajectories to its value `b`
  at the limit;
* the trajectories converge to their limits **locally uniformly on the stable set**, measured by the
  Riemannian distance
  (`TauCeti.exists_mem_nhdsWithin_eventually_forall_riemannianEDist_lt_of_lojasiewicz`), hence
  uniformly on its compact subsets
  (`TauCeti.eventually_forall_riemannianEDist_lt_of_lojasiewicz`);
* the limit map `ℓ` is **continuous** on the stable set
  (`TauCeti.continuousOn_limUnder_negGradientStableSet_of_lojasiewicz`);
* the stable set **strong deformation retracts** onto `C`
  (`TauCeti.exists_strong_deformation_retraction_negGradientStableSet_of_lojasiewicz`).

The input is Łojasiewicz's finite-length bound
(`TauCeti.pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz`): an orbit segment
near `C` along which `f ≥ b` has Riemannian length, hence Riemannian displacement, at most
`(f x - b) ^ (1 - θ) / (c (1 - θ))`. The topological consequences of such a bound hold for every
flow on a metric space with a Lyapunov function, by
`Flow.exists_strong_deformation_retraction_biUnion_stableSet` and its companions. They are applied
to the negative gradient flow, which is a global flow because `-grad f` is complete, and to the
Riemannian distance truncated at `1` (`TauCeti.MetricSpace.ofTruncatedRiemannianMetric`), a
metric inducing the topology of `M` that is finite even between different components of `M`.

This is the manifold counterpart of the Hilbert-space statements of
`TauCeti.Analysis.Calculus.Morse.Lojasiewicz.Retraction`. It applies to the norm square of a moment
map, whose Łojasiewicz exponent is `3 / 4`
(`TauCeti.SmoothTwoForm.IsMomentMap.exists_mul_abs_sub_rpow_le_norm_mgradient_nhdsSet`).

## References

* E. Lerman, *Gradient flow of the norm squared of a moment map*, Enseign. Math. 51 (2005),
  117–127, arXiv:math/0410568, Theorem 1.1 and its proof.
* S. Łojasiewicz, *Une propriété topologique des sous-ensembles analytiques réels*, Les Équations
  aux Dérivées Partielles, CNRS, Paris, 1963, 87–89.
-/

public section

open Bundle Filter Function Metric Set Topology TauCeti.Manifold
open scoped ContDiff ENNReal Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {f : M → ℝ} {C : Set M}

omit [FiniteDimensional ℝ E] in
/-- A `C¹` metric is continuous. -/
private theorem isContinuousRiemannianBundle :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 1)

-- `IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle` is not a global instance because the
-- model and the smoothness do not appear in its conclusion. Both are fixed in this file, so the
-- continuity of the metric is installed once here as a local instance.
attribute [local instance] isContinuousRiemannianBundle

variable [T2Space M] [BoundarylessManifold I M]

/-! ### The complete negative gradient flow as a flow on a metric space -/

section Flow

variable (hf : ContMDiff I 𝓘(ℝ) 2 f) (hcomp : IsCompleteVectorField (-mgradient I f))

/-- The negative gradient flow of a `C²` function with complete negative gradient, as a global
flow. -/
private noncomputable def negGradientFlow : Flow ℝ M :=
  haveI : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  globalFlow (-mgradient I f) (contMDiff_neg_mgradient_one hf) hcomp

private theorem negGradientFlow_apply (t : ℝ) (x : M) :
    negGradientFlow hf hcomp t x = maximalIntegralCurve (-mgradient I f) x t :=
  globalFlow_apply _ _ t x

/-- The stable set of `C` is the union of the stable sets of its points for the negative gradient
flow. -/
private theorem negGradientStableSet_eq_biUnion_stableSet :
    negGradientStableSet I f C = ⋃ p ∈ C, (negGradientFlow hf hcomp).stableSet p := by
  ext x
  simp [Flow.mem_stableSet, negGradientFlow_apply, hcomp.maximalIntegralCurveInterval_eq_univ x]

/-- The negative gradient flow fixes the critical points. -/
private theorem negGradientFlow_eq_self {p : M} (hp : p ∈ criticalPoints I f) (t : ℝ) :
    negGradientFlow hf hcomp t p = p := by
  rw [negGradientFlow_apply, maximalIntegralCurve_neg_mgradient_eq_self hf hp]

/-- The value of `f` decreases along the negative gradient flow. -/
private theorem antitone_negGradientFlow (x : M) :
    Antitone fun t ↦ f (negGradientFlow hf hcomp t x) := by
  have huniv := hcomp.maximalIntegralCurveInterval_eq_univ x
  intro s t hst
  simp only [negGradientFlow_apply]
  exact antitoneOn_comp_maximalIntegralCurve_neg_mgradient hf (by simp [huniv]) (by simp [huniv])
    hst

/-- **Łojasiewicz's displacement bound.** If `c (f - b) ^ θ ≤ ‖grad f‖` wherever `f ≥ b` along an
orbit segment of the negative gradient flow, with `c > 0` and `θ < 1`, and `f ≥ b` at its end, then
the segment moves by at most `(f x - b) ^ (1 - θ) / (c (1 - θ))` in Riemannian distance. -/
private theorem riemannianEDist_negGradientFlow_le {b c θ : ℝ} (hc : 0 < c) (hθ : θ < 1) {x : M}
    {T : ℝ} (hT : 0 ≤ T)
    (hloj : ∀ t ∈ Icc 0 T,
      negGradientFlow hf hcomp t x ∈ {y | b ≤ f y → c * (f y - b) ^ θ ≤ ‖mgradient I f y‖})
    (hb : b ≤ f (negGradientFlow hf hcomp T x)) :
    Manifold.riemannianEDist I (negGradientFlow hf hcomp T x) x ≤
      ENNReal.ofReal ((f x - b) ^ (1 - θ) / (c * (1 - θ))) := by
  have huniv := hcomp.maximalIntegralCurveInterval_eq_univ x
  have hbt : ∀ t ∈ Icc 0 T, b ≤ f (negGradientFlow hf hcomp t x) := fun t ht ↦
    hb.trans (antitone_negGradientFlow hf hcomp x ht.2)
  have h0 : maximalIntegralCurve (-mgradient I f) x 0 = x := by
    rw [← negGradientFlow_apply hf hcomp, Flow.map_zero_apply]
  simp only [negGradientFlow_apply] at hloj hb hbt ⊢
  -- The length of the segment bounds its displacement, and Łojasiewicz's inequality its length.
  have hlen := pathELength_maximalIntegralCurve_neg_mgradient_le_of_lojasiewicz hf hθ hc hT
    (by simp [huniv]) hb fun t ht ↦ hloj t (Ico_subset_Icc_self ht) (hbt t (Ico_subset_Icc_self ht))
  rw [h0] at hlen
  rw [Manifold.riemannianEDist_comm]
  calc Manifold.riemannianEDist I x (maximalIntegralCurve (-mgradient I f) x T)
      ≤ Manifold.pathELength I (maximalIntegralCurve (-mgradient I f) x) 0 T :=
        Manifold.riemannianEDist_le_pathELength
          ((contMDiffOn_maximalIntegralCurve_neg_mgradient hf).mono (by simp [huniv])) h0 rfl hT
    _ ≤ _ := hlen
    _ ≤ _ := ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (sub_le_self _ (Real.rpow_nonneg (sub_nonneg.2 hb) _)) (mul_pos hc (sub_pos.2 hθ)).le)

variable {b c θ : ℝ} (hc : 0 < c) (hθ : θ < 1)

include hc hθ in
/-- Łojasiewicz's displacement bound for a metric equal to the truncated Riemannian distance, in
the form taken by the results on flows on metric spaces. -/
private theorem forall_dist_negGradientFlow_le [MetricSpace M]
    (hd : ∀ x y : M, dist x y = (min (Manifold.riemannianEDist I x y) 1).toReal) :
    ∀ x T, 0 ≤ T →
      (∀ t ∈ Icc 0 T, negGradientFlow hf hcomp t x ∈
        {y | b ≤ f y → c * (f y - b) ^ θ ≤ ‖mgradient I f y‖}) →
      b ≤ f (negGradientFlow hf hcomp T x) →
      dist (negGradientFlow hf hcomp T x) x ≤ (f x - b) ^ (1 - θ) / (c * (1 - θ)) := by
  intro x T hT hloj hb
  rw [hd]
  refine ENNReal.toReal_le_of_le_ofReal ?_ ((min_le_left _ _).trans
    (riemannianEDist_negGradientFlow_le hf hcomp hc hθ hT hloj hb))
  have hbx : b ≤ f x := hb.trans (by simpa using antitone_negGradientFlow hf hcomp x hT)
  exact div_nonneg (Real.rpow_nonneg (sub_nonneg.2 hbx) _) (mul_pos hc (sub_pos.2 hθ)).le

/-- A trajectory within distance `min ε 1` of its limit for
`TauCeti.MetricSpace.ofTruncatedRiemannianMetric` is within Riemannian distance `ε` of it. -/
private theorem riemannianEDist_lt_of_dist_negGradientFlow_lt [Nonempty M] [T3Space M] {y : M}
    {t ε : ℝ}
    (h : @dist M (MetricSpace.ofTruncatedRiemannianMetric I M).toDist
      (limUnder atTop fun s ↦ negGradientFlow hf hcomp s y) (negGradientFlow hf hcomp t y) <
        min ε 1) :
    Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) y t)
      (limUnder atTop (maximalIntegralCurve (-mgradient I f) y)) < ENNReal.ofReal ε := by
  simp only [negGradientFlow_apply] at h
  rw [Manifold.riemannianEDist_comm]
  exact (Manifold.riemannianEDist_lt_ofReal_of_ofTruncatedRiemannianMetric_dist_lt
    (min_le_right ε 1) h).trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))

end Flow

/-! ### Stable sets of a Łojasiewicz critical set -/

section Lojasiewicz

variable (hf : ContMDiff I 𝓘(ℝ) 2 f) (hcomp : IsCompleteVectorField (-mgradient I f))
  (hC : IsCompact C) {b c θ : ℝ} (hCb : ∀ p ∈ C, f p = b) (hc : 0 < c) (hθ : θ < 1)
  (hloj : ∀ᶠ y in 𝓝ˢ C, b ≤ f y → c * (f y - b) ^ θ ≤ ‖mgradient I f y‖)
include hf hcomp hC hCb hc hθ hloj

/-- **Trapping near a Łojasiewicz critical set.** Let `M` be a boundaryless manifold with a `C¹`
metric, `f` a `C²` function with complete negative gradient, and `C` a compact set on which
`f = b`, near which `c (f y - b) ^ θ ≤ ‖grad f y‖` whenever `b ≤ f y`, with `c > 0` and `θ < 1`.
Then for every neighbourhood `W` of `C`, every forward trajectory of `-grad f` that starts close
enough to `C` and along which `f` stays at least `b` remains in `W`. -/
theorem eventually_nhdsSet_forall_maximalIntegralCurve_mem_of_lojasiewicz {W : Set M}
    (hW : W ∈ 𝓝ˢ C) :
    ∀ᶠ y in 𝓝ˢ C, (∀ t, 0 ≤ t → b ≤ f (maximalIntegralCurve (-mgradient I f) y t)) →
      ∀ t, 0 ≤ t → maximalIntegralCurve (-mgradient I f) y t ∈ W := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let _ : MetricSpace M := MetricSpace.ofTruncatedRiemannianMetric I M
  rcases C.eq_empty_or_nonempty with rfl | hCne
  · simp
  -- A thickening of `C` lies in `W` and in the set where the Łojasiewicz inequality holds.
  obtain ⟨δ, hδ, hδW⟩ := (hasBasis_nhdsSet_thickening hC).mem_iff.1 (inter_mem hW hloj)
  -- Below a small excess `η` of `f` over `b`, the length bound is less than `δ / 2`.
  obtain ⟨η, hη, hηΨ⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
    ((tendsto_order.1 ((tendsto_rpow_div_const_nhds_zero (sub_pos.2 hθ) (c * (1 - θ))).mono_left
      nhdsWithin_le_nhds)).2 (δ / 2) (half_pos hδ))
  have hfη : {y | f y < b + η} ∈ 𝓝ˢ C :=
    (isOpen_lt hf.continuous continuous_const).mem_nhdsSet.2 fun p hp ↦ by
      simpa [hCb p hp] using hη
  filter_upwards [thickening_mem_nhdsSet C (half_pos hδ), hfη] with y hy hyη hb t ht
  simp only [← negGradientFlow_apply hf hcomp] at hb ⊢
  have hyC : infDist y C < δ / 2 := (mem_thickening_iff_infDist_lt hCne).1 hy
  have hb0 : b ≤ f y := by simpa using hb 0 le_rfl
  have hΨ : (f y - b) ^ (1 - θ) / (c * (1 - θ)) < δ / 2 :=
    hηΨ ⟨sub_nonneg.2 hb0, by linarith [show f y < b + η from hyη]⟩
  have hdist : dist (negGradientFlow hf hcomp t y) y ≤ (f y - b) ^ (1 - θ) / (c * (1 - θ)) :=
    Flow.dist_apply_le_of_infDist_lt (Ψ := fun e ↦ e ^ (1 - θ) / (c * (1 - θ))) hCne
      (hδW.trans inter_subset_right)
      (forall_dist_negGradientFlow_le hf hcomp hc hθ
        (MetricSpace.ofTruncatedRiemannianMetric_dist I))
      (hyC.trans (half_lt_self hδ)) (by linarith) hb ht
  -- The trajectory stays within `δ` of `C`, so in `W`.
  refine (hδW ((mem_thickening_iff_infDist_lt hCne).2 ?_)).1
  linarith [infDist_le_infDist_add_dist (x := negGradientFlow hf hcomp t y) (y := y) (s := C)]

/-- **Trajectories converge locally uniformly on the stable set of a Łojasiewicz critical set.**
Let `M` be a boundaryless manifold with a `C¹` metric, `f` a `C²` function with complete negative
gradient, and `C` a compact set on which `f = b`, near which `c (f y - b) ^ θ ≤ ‖grad f y‖` whenever
`b ≤ f y`, with `c > 0` and `θ < 1`. Near every point `x` of the stable set of `C`, relative to
the stable set, the trajectories of `-grad f` are eventually within Riemannian distance `ε` of
their limits, after one common time. -/
theorem exists_mem_nhdsWithin_eventually_forall_riemannianEDist_lt_of_lojasiewicz [Nonempty M]
    {x : M} (hx : x ∈ negGradientStableSet I f C) {ε : ℝ} (hε : 0 < ε) :
    ∃ V ∈ 𝓝[negGradientStableSet I f C] x, ∀ᶠ t in atTop, ∀ y ∈ V,
      Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) y t)
        (limUnder atTop (maximalIntegralCurve (-mgradient I f) y)) < ENNReal.ofReal ε := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let _ : MetricSpace M := MetricSpace.ofTruncatedRiemannianMetric I M
  have h := Flow.tendstoLocallyUniformlyOn_limUnder_biUnion_stableSet hf.continuous
    (antitone_negGradientFlow hf hcomp) hC hCb hloj
    ((tendsto_rpow_div_const_nhds_zero (sub_pos.2 hθ) _).mono_left nhdsWithin_le_nhds)
    (forall_dist_negGradientFlow_le hf hcomp hc hθ (MetricSpace.ofTruncatedRiemannianMetric_dist I))
  rw [← negGradientStableSet_eq_biUnion_stableSet hf hcomp,
    Metric.tendstoLocallyUniformlyOn_iff] at h
  obtain ⟨V, hV, hVt⟩ := h (min ε 1) (lt_min hε one_pos) x hx
  exact ⟨V, hV, hVt.mono fun t ht y hy ↦ riemannianEDist_lt_of_dist_negGradientFlow_lt hf hcomp
    (ht y hy)⟩

/-- **Trajectories converge uniformly on compact subsets of the stable set of a Łojasiewicz
critical set.** In the setting of
`TauCeti.exists_mem_nhdsWithin_eventually_forall_riemannianEDist_lt_of_lojasiewicz`, on a compact
subset `K` of the stable set of `C` the trajectories of `-grad f` are eventually within Riemannian
distance `ε` of their limits, after one common time. -/
theorem eventually_forall_riemannianEDist_lt_of_lojasiewicz [Nonempty M] {K : Set M}
    (hK : IsCompact K) (hKS : K ⊆ negGradientStableSet I f C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ x ∈ K,
      Manifold.riemannianEDist I (maximalIntegralCurve (-mgradient I f) x t)
        (limUnder atTop (maximalIntegralCurve (-mgradient I f) x)) < ENNReal.ofReal ε := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let _ : MetricSpace M := MetricSpace.ofTruncatedRiemannianMetric I M
  rw [negGradientStableSet_eq_biUnion_stableSet hf hcomp] at hKS
  have h := Flow.tendstoUniformlyOn_limUnder_of_subset_biUnion_stableSet hf.continuous
    (antitone_negGradientFlow hf hcomp) hC hCb hloj
    ((tendsto_rpow_div_const_nhds_zero (sub_pos.2 hθ) _).mono_left nhdsWithin_le_nhds)
    (forall_dist_negGradientFlow_le hf hcomp hc hθ (MetricSpace.ofTruncatedRiemannianMetric_dist I))
    hK hKS
  rw [Metric.tendstoUniformlyOn_iff] at h
  exact (h (min ε 1) (lt_min hε one_pos)).mono fun t ht x hx ↦
    riemannianEDist_lt_of_dist_negGradientFlow_lt hf hcomp (ht x hx)

/-- **The limit map is continuous on the stable set of a Łojasiewicz critical set.** In the
setting of `TauCeti.exists_mem_nhdsWithin_eventually_forall_riemannianEDist_lt_of_lojasiewicz`,
the map sending a point of the stable set of `C` to the limit of its trajectory of `-grad f` is
continuous on that stable set. -/
theorem continuousOn_limUnder_negGradientStableSet_of_lojasiewicz [Nonempty M] :
    ContinuousOn (fun x ↦ limUnder atTop (maximalIntegralCurve (-mgradient I f) x))
      (negGradientStableSet I f C) := by
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let _ : MetricSpace M := MetricSpace.ofTruncatedRiemannianMetric I M
  have h := Flow.continuousOn_limUnder_biUnion_stableSet hf.continuous
    (antitone_negGradientFlow hf hcomp) hC hCb hloj
    ((tendsto_rpow_div_const_nhds_zero (sub_pos.2 hθ) _).mono_left nhdsWithin_le_nhds)
    (forall_dist_negGradientFlow_le hf hcomp hc hθ (MetricSpace.ofTruncatedRiemannianMetric_dist I))
  rw [← negGradientStableSet_eq_biUnion_stableSet hf hcomp] at h
  simpa only [negGradientFlow_apply] using h

/-- **The stable set of a Łojasiewicz critical set deformation retracts onto it.** In the setting
of `TauCeti.exists_mem_nhdsWithin_eventually_forall_riemannianEDist_lt_of_lojasiewicz`, let `C`
consist of critical points of `f`. Then the stable set of `C` strong deformation retracts onto
`C`. -/
theorem exists_strong_deformation_retraction_negGradientStableSet_of_lojasiewicz
    (hCcrit : C ⊆ criticalPoints I f) :
    ∃ r : C(negGradientStableSet I f C, C),
      (∀ p, r (ContinuousMap.inclusion (subset_negGradientStableSet hf hCcrit) p) = p) ∧
      (ContinuousMap.id _).HomotopicRel
        ((ContinuousMap.inclusion (subset_negGradientStableSet hf hCcrit)).comp r)
        {x | (x : M) ∈ C} := by
  rcases isEmpty_or_nonempty M with hM | hM
  · -- On the empty manifold every map out of the stable set is the identity.
    have : IsEmpty (negGradientStableSet I f C) := ⟨fun x ↦ isEmptyElim (x : M)⟩
    refine ⟨⟨isEmptyElim, continuous_of_discreteTopology⟩, fun p ↦ isEmptyElim (p : M), ?_⟩
    rw [Subsingleton.elim ((ContinuousMap.inclusion _).comp _) (ContinuousMap.id _)]
    exact ContinuousMap.HomotopicRel.refl _
  -- The stable set is the union of the stable sets of the points of `C` for the negative gradient
  -- flow, to which the result on flows on metric spaces applies. The statement is generalized over
  -- the set `S` because `rw` cannot replace the stable set under the inclusion proof
  -- `subset_negGradientStableSet hf hCcrit`, whose type depends on it.
  suffices ∀ (S : Set M), S = ⋃ p ∈ C, (negGradientFlow hf hcomp).stableSet p → ∀ hCS : C ⊆ S,
      ∃ r : C(S, C), (∀ p, r (ContinuousMap.inclusion hCS p) = p) ∧
        (ContinuousMap.id _).HomotopicRel ((ContinuousMap.inclusion hCS).comp r)
          {x | (x : M) ∈ C} from
    this _ (negGradientStableSet_eq_biUnion_stableSet hf hcomp) _
  rintro S rfl _
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let _ : MetricSpace M := MetricSpace.ofTruncatedRiemannianMetric I M
  exact Flow.exists_strong_deformation_retraction_biUnion_stableSet hf.continuous
    (antitone_negGradientFlow hf hcomp) hC hCb hloj
    ((tendsto_rpow_div_const_nhds_zero (sub_pos.2 hθ) _).mono_left nhdsWithin_le_nhds)
    (forall_dist_negGradientFlow_le hf hcomp hc hθ (MetricSpace.ofTruncatedRiemannianMetric_dist I))
    fun p hp t ↦ negGradientFlow_eq_self hf hcomp (hCcrit hp) t

end Lojasiewicz

end TauCeti
