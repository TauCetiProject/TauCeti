/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Nonbranching
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import TauCeti.Topology.MetricSpace.RayCutTime
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Nonterminal minimizing parameters of the exponential map

On a tangent ball, the minimizing parameters are those whose norm equals the distance to
their exponential image. Removing radial terminal points gives a measurable, injective
carrier with the same image up to null sets. The carrier consists of the parameters admitting
a longer minimizing radial segment in the ball.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, Springer, 2018, Proposition 10.32(a).
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

open Bundle Manifold Metric Set MeasureTheory
open scoped ContDiff ENNReal Manifold Topology

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- The radial vectors of norm less than `R` at which the exponential realizes distance. -/
def minimizingVectors (p : M) (R : ℝ) : Set (TangentSpace I p) :=
  {v ∈ ball 0 R | dist p (riemannianExp I M p v) = ‖v‖}

/-- The minimizing vectors that admit a strictly larger minimizing multiple of norm below `R`.
The origin is included whenever `R` is positive. -/
def nonterminalMinimizingVectors (p : M) (R : ℝ) : Set (TangentSpace I p) :=
  {v | ∃ a : ℝ, 1 < a ∧ a • v ∈ minimizingVectors (I := I) p R}

variable {p : M} {R : ℝ}

/-- Membership is the conjunction of the radius bound and distance realization. -/
@[simp]
theorem mem_minimizingVectors {v : TangentSpace I p} :
    v ∈ minimizingVectors (I := I) p R ↔
      v ∈ ball 0 R ∧ dist p (riemannianExp I M p v) = ‖v‖ := Iff.rfl

/-- Membership is equivalent to the existence of a longer minimizing multiple. -/
@[simp]
theorem mem_nonterminalMinimizingVectors {v : TangentSpace I p} :
    v ∈ nonterminalMinimizingVectors (I := I) p R ↔
      ∃ a : ℝ, 1 < a ∧ a • v ∈ minimizingVectors (I := I) p R := Iff.rfl

/-- The minimizing vectors are contained in their prescribed tangent ball. -/
theorem minimizingVectors_subset_ball : minimizingVectors (I := I) p R ⊆ ball 0 R :=
  fun _ h ↦ (mem_minimizingVectors.mp h).1

/-- Enlarging the radius keeps every minimizing vector. -/
theorem minimizingVectors_mono {R' : ℝ} (h : R ≤ R') :
    minimizingVectors (I := I) p R ⊆ minimizingVectors (I := I) p R' := by
  intro v hv
  obtain ⟨hvR, hvmin⟩ := mem_minimizingVectors.mp hv
  exact mem_minimizingVectors.mpr ⟨ball_subset_ball h hvR, hvmin⟩

/-- Enlarging the radius keeps every nonterminal minimizing vector. -/
theorem nonterminalMinimizingVectors_mono {R' : ℝ} (h : R ≤ R') :
    nonterminalMinimizingVectors (I := I) p R ⊆ nonterminalMinimizingVectors (I := I) p R' := by
  intro v hv
  obtain ⟨a, ha, hva⟩ := mem_nonterminalMinimizingVectors.mp hv
  exact mem_nonterminalMinimizingVectors.mpr ⟨a, ha, minimizingVectors_mono h hva⟩

variable [I.Boundaryless] [IsRiemannianManifold I M]

omit [IsRiemannianManifold I M] [I.Boundaryless] in
/-- A minimizing vector belongs to the domain of the exponential map. -/
theorem minimizingVectors_subset_expDomain : minimizingVectors (I := I) p R ⊆ expDomain I M p :=
  fun _ hv ↦ mem_expDomain_of_norm_le_dist (mem_minimizingVectors.mp hv).2.ge

/-- The minimizing vectors form a star-shaped set about the origin. -/
theorem smul_mem_minimizingVectors {v : TangentSpace I p}
    (hv : v ∈ minimizingVectors (I := I) p R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • v ∈ minimizingVectors (I := I) p R := by
  obtain ⟨hvR, hvmin⟩ := mem_minimizingVectors.mp hv
  refine mem_minimizingVectors.mpr ⟨?_, dist_riemannianExp_smul_eq_norm hvmin ht⟩
  rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt (mem_ball_zero_iff.mp hvR)

/-- The nonterminal minimizing vectors form a star-shaped set about the origin. -/
theorem smul_mem_nonterminalMinimizingVectors {v : TangentSpace I p}
    (hv : v ∈ nonterminalMinimizingVectors (I := I) p R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • v ∈ nonterminalMinimizingVectors (I := I) p R := by
  obtain ⟨a, ha, hva⟩ := mem_nonterminalMinimizingVectors.mp hv
  exact mem_nonterminalMinimizingVectors.mpr ⟨a, ha, by
    simpa only [smul_smul, mul_comm a t] using smul_mem_minimizingVectors hva ht⟩

/-- Every nonterminal minimizing vector is minimizing. -/
theorem nonterminalMinimizingVectors_subset_minimizingVectors :
    nonterminalMinimizingVectors (I := I) p R ⊆ minimizingVectors (I := I) p R := by
  intro v hv
  obtain ⟨a, ha, hv⟩ := mem_nonterminalMinimizingVectors.mp hv
  have ha0 : 0 < a := zero_lt_one.trans ha
  have h := smul_mem_minimizingVectors hv
    ⟨inv_nonneg.mpr ha0.le, inv_le_one_of_one_le₀ ha.le⟩
  rwa [inv_smul_smul₀ ha0.ne'] at h

/-- The exponential is differentiable at every nonterminal minimizing vector. -/
theorem mdifferentiableAt_riemannianExp_of_mem_nonterminalMinimizingVectors
    {v : TangentSpace I p}
    (hv : v ∈ nonterminalMinimizingVectors (I := I) p R) :
    MDifferentiableAt 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v :=
  (contMDiffAt_riemannianExp (minimizingVectors_subset_expDomain
    (nonterminalMinimizingVectors_subset_minimizingVectors hv))).mdifferentiableAt (by simp)


/-- A longer minimizing real multiple exists exactly when a longer rational one exists. -/
private theorem mem_nonterminalMinimizingVectors_iff_rat {v : TangentSpace I p} :
    v ∈ nonterminalMinimizingVectors (I := I) p R ↔
      ∃ a : ℚ, 1 < (a : ℝ) ∧ (a : ℝ) • v ∈ minimizingVectors (I := I) p R := by
  rw [mem_nonterminalMinimizingVectors]
  refine ⟨?_, fun ⟨a, ha, hv⟩ ↦ ⟨a, ha, hv⟩⟩
  rintro ⟨a, ha, hv⟩
  obtain ⟨q, hq, hqa⟩ := exists_rat_btwn ha
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hq0 : 0 < (q : ℝ) := zero_lt_one.trans hq
  have h := smul_mem_minimizingVectors hv
    ⟨div_nonneg hq0.le ha0.le, (div_le_one ha0).mpr hqa.le⟩
  exact ⟨q, hq, by rwa [smul_smul, div_mul_cancel₀ _ ha0.ne'] at h⟩

omit [IsRiemannianManifold I M] [I.Boundaryless] in
/-- The origin is nonterminal at every positive radius. -/
theorem zero_mem_nonterminalMinimizingVectors (hR : 0 < R) :
    0 ∈ nonterminalMinimizingVectors (I := I) p R := by
  refine mem_nonterminalMinimizingVectors.mpr ⟨2, by norm_num, ?_⟩
  simp [mem_minimizingVectors, hR]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The exponential sends minimizing vectors into the metric ball. -/
theorem mapsTo_riemannianExp_minimizingVectors :
    MapsTo (riemannianExp I M p) (minimizingVectors (I := I) p R) (ball p R) := by
  intro v hv
  obtain ⟨hvR, hvmin⟩ := mem_minimizingVectors.mp hv
  rw [mem_ball, dist_comm, hvmin]
  exact mem_ball_zero_iff.mp hvR

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The exponential maps the minimizing vectors of norm less than `R` onto the metric ball,
provided every point of the ball has a distance-realizing exponential vector. -/
theorem image_riemannianExp_minimizingVectors (hcover : ∀ q ∈ ball p R, ∃ v : TangentSpace I p,
      riemannianExp I M p v = q ∧ ‖v‖ = dist p q) :
    riemannianExp I M p '' minimizingVectors (I := I) p R = ball p R := by
  ext q
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact mapsTo_riemannianExp_minimizingVectors hv
  · intro hq
    obtain ⟨v, hv, hvnorm⟩ := hcover q hq
    refine ⟨v, mem_minimizingVectors.mpr ⟨?_, ?_⟩, hv⟩
    · rwa [mem_ball_zero_iff, hvnorm, dist_comm]
    · rw [hv, hvnorm]

/-- Coverage follows in particular when the exponential is defined on the tangent ball. -/
theorem image_riemannianExp_minimizingVectors_of_ball_subset_expDomain
    (hR : ball (0 : TangentSpace I p) R ⊆ expDomain I M p) :
    riemannianExp I M p '' minimizingVectors (I := I) p R = ball p R :=
  image_riemannianExp_minimizingVectors fun q hq ↦
    exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain hR
      (by rw [dist_comm]; exact mem_ball.mp hq)

/-- The exponential is injective on the nonterminal minimizing vectors. -/
theorem injOn_riemannianExp_nonterminalMinimizingVectors :
    InjOn (riemannianExp I M p) (nonterminalMinimizingVectors (I := I) p R) := by
  intro v hv w hw he
  obtain ⟨a, ha, hv⟩ := mem_nonterminalMinimizingVectors.mp hv
  exact eq_of_riemannianExp_eq_of_minimizing_extension ha (mem_minimizingVectors.mp hv).2
    (mem_minimizingVectors.mp (nonterminalMinimizingVectors_subset_minimizingVectors hw)).2 he

omit [IsRiemannianManifold I M] in
/-- A nonnegative parameter on a unit ray is minimizing in the tangent ball exactly when
it lies below the radius and belongs to the inclusive set of ray minimizing times. -/
theorem smul_mem_minimizingVectors_iff_lt_and_mem_rayMinimizingTimes
    {u : TangentSpace I p} (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    s • u ∈ minimizingVectors (I := I) p R ↔
      s < R ∧ s ∈ rayMinimizingTimes (maximalGeodesic I M p u) {p}
        (geodesicInterval I M p u) R := by
  let γ := maximalGeodesic I M p u
  rw [mem_minimizingVectors, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs, hu,
    mul_one, riemannianExp_smul, mem_rayMinimizingTimes_iff_infDist (singleton_nonempty _),
    infDist_singleton, dist_comm (γ s) p]
  refine ⟨fun ⟨hsR, he⟩ ↦ ⟨hsR, ⟨hs, hsR.le⟩, ?_, he⟩,
    fun ⟨hsR, _, _, he⟩ ↦ ⟨hsR, he⟩⟩
  apply ordConnected_geodesicInterval.out zero_mem_geodesicInterval
  apply mem_geodesicInterval_iff_smul_mem_expDomain.mpr
  apply mem_expDomain_of_norm_le_dist
  rw [riemannianExp_smul, he, norm_smul, Real.norm_of_nonneg hs, hu, mul_one]

/-- On a unit ray, positive nonterminal minimizing parameters are precisely those strictly before
the capped cut time of the maximal geodesic. -/
theorem smul_mem_nonterminalMinimizingVectors_iff_lt_rayCutTime
    {u : TangentSpace I p} (hu : ‖u‖ = 1) {t : ℝ} (ht : 0 < t) :
    t • u ∈ nonterminalMinimizingVectors (I := I) p R ↔
      t < rayCutTime (maximalGeodesic I M p u) {p} (geodesicInterval I M p u) R := by
  let γ := maximalGeodesic I M p u
  let T := geodesicInterval I M p u
  constructor
  · rintro ⟨a, ha, hva⟩
    rw [smul_smul] at hva
    have hs : 0 ≤ a * t := mul_nonneg (zero_lt_one.trans ha).le ht.le
    have hmin := (smul_mem_minimizingVectors_iff_lt_and_mem_rayMinimizingTimes hu hs).mp hva
    exact (lt_mul_of_one_lt_left ht ha).trans_le (le_rayCutTime hmin.2)
  · intro hcut
    have hzero : γ 0 ∈ ({p} : Set M) := by simp [γ, maximalGeodesic_zero]
    have hγ : ∀ s ≤ R, Icc 0 s ⊆ T → LipschitzOnWith 1 γ (Icc 0 s) := by
      intro s _ hs
      exact (lipschitzOnWith_maximalGeodesic.mono hs).weaken (by exact_mod_cast hu.le)
    have hR := nonneg_of_rayCutTime_pos (ht.trans hcut)
    obtain ⟨s, hts, hsτ⟩ := exists_between hcut
    have hτ := rayCutTime_mem_Icc hR
      (zero_mem_geodesicInterval (I := I) (M := M) (p := p) (v := u)) hzero
    have hsmin := mem_rayMinimizingTimes_of_lt_rayCutTime hγ hR zero_mem_geodesicInterval hzero
      (ht.trans hts).le hsτ
    refine mem_nonterminalMinimizingVectors.mpr ⟨s / t, (one_lt_div ht).mpr hts, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ ht.ne']
    exact (smul_mem_minimizingVectors_iff_lt_and_mem_rayMinimizingTimes hu (ht.trans hts).le).mpr
      ⟨hsτ.trans_le hτ.2, hsmin⟩

section Measurable

variable [MeasurableSpace (TangentSpace I p)] [OpensMeasurableSpace (TangentSpace I p)]

omit [IsRiemannianManifold I M] in
/-- The minimizing vectors form a measurable set. -/
theorem measurableSet_minimizingVectors :
    MeasurableSet (minimizingVectors (I := I) p R) := by
  let B := ball (0 : TangentSpace I p) R ∩ expDomain I M p
  have hc := (continuousOn_riemannianExp p).mono (show B ⊆ expDomain I M p from inter_subset_right)
  have hf : ContinuousOn (fun v ↦ dist p (riemannianExp I M p v) - ‖v‖) B :=
    fun v hv ↦ (continuousWithinAt_const.dist (hc v hv)).sub (continuous_norm.continuousWithinAt)
  have hB : MeasurableSet B := measurableSet_ball.inter (isOpen_expDomain p).measurableSet
  have h := hf.measurableSet_preimage_inter hB (measurableSet_singleton (0 : ℝ))
  have heq : (fun v ↦ dist p (riemannianExp I M p v) - ‖v‖) ⁻¹' {0} ∩ B =
      minimizingVectors (I := I) p R := by
    ext v
    simp only [B, mem_inter_iff, mem_preimage, mem_singleton_iff, sub_eq_zero,
      mem_minimizingVectors]
    exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, mem_expDomain_of_norm_le_dist h.2.ge⟩⟩
  rwa [heq] at h

/-- The nonterminal minimizing vectors form a measurable set, by rational approximation
of the longer minimizing multiple. -/
theorem measurableSet_nonterminalMinimizingVectors :
    MeasurableSet (nonterminalMinimizingVectors (I := I) p R) := by
  have heq : nonterminalMinimizingVectors (I := I) p R =
      ⋃ q : ℚ, {_v | 1 < (q : ℝ)} ∩ ((q : ℝ) • ·) ⁻¹' minimizingVectors (I := I) p R := by
    ext v
    simp only [mem_nonterminalMinimizingVectors_iff_rat, mem_iUnion, mem_inter_iff,
      mem_ofPred_eq, mem_preimage]
  apply OpensMeasurableSpace.borel_le
  let : MeasurableSpace (TangentSpace I p) := borel (TangentSpace I p)
  let : BorelSpace (TangentSpace I p) := ⟨rfl⟩
  rw [heq]
  exact MeasurableSet.iUnion fun q ↦
    (measurableSet_lt measurable_const measurable_const).inter
      (measurableSet_minimizingVectors.preimage (measurable_const_smul _))

omit [I.Boundaryless] [IsRiemannianManifold I M] [MeasurableSpace (TangentSpace I p)]
  [OpensMeasurableSpace (TangentSpace I p)] in
/-- The terminal minimizing vectors meet each positive unit ray at most once. -/
private theorem isRadialGraph_minimizingVectors_sdiff_nonterminalMinimizingVectors :
    IsRadialGraph (minimizingVectors (I := I) p R \ nonterminalMinimizingVectors (I := I) p R) := by
  rw [isRadialGraph_iff]
  intro u _ s t hs ht hsT htT
  have hlt {a b : ℝ} (ha : 0 < a) (hab : a < b)
      (haT : a • u ∈ minimizingVectors (I := I) p R \ nonterminalMinimizingVectors (I := I) p R)
      (hbT : b • u ∈ minimizingVectors (I := I) p R \ nonterminalMinimizingVectors (I := I) p R) :
      False := by
    apply haT.2
    refine mem_nonterminalMinimizingVectors.mpr ⟨b / a, (one_lt_div ha).mpr hab, ?_⟩
    simpa only [smul_smul, div_mul_cancel₀ _ ha.ne'] using hbT.1
  exact le_antisymm (not_lt.mp fun h ↦ hlt ht h htT hsT)
    (not_lt.mp fun h ↦ hlt hs h hsT htT)

end Measurable

variable [MeasurableSpace (TangentSpace I p)] [BorelSpace (TangentSpace I p)]

/-- The terminal minimizing vectors have zero Haar measure. This includes dimension zero:
the origin is never terminal, so the terminal set is empty in the trivial tangent space. -/
theorem
  _root_.MeasureTheory.Measure.measure_minimizingVectors_sdiff_nonterminalMinimizingVectors_eq_zero
    (μ : Measure (TangentSpace I p)) [μ.IsAddHaarMeasure] :
    μ (minimizingVectors (I := I) p R \ nonterminalMinimizingVectors (I := I) p R) = 0 := by
  rcases subsingleton_or_nontrivial (TangentSpace I p) with h | h
  · have he : minimizingVectors (I := I) p R \ nonterminalMinimizingVectors (I := I) p R = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro v
      rw [Subsingleton.elim v (0 : TangentSpace I p)]
      intro hv
      have hball : (0 : TangentSpace I p) ∈ ball 0 R := minimizingVectors_subset_ball hv.1
      have hRpos : 0 < R := by simpa only [mem_ball_zero_iff, norm_zero] using hball
      exact hv.2 (zero_mem_nonterminalMinimizingVectors hRpos)
    rw [he, measure_empty]
  · exact μ.addHaar_eq_zero_of_isRadialGraph
      (measurableSet_minimizingVectors.diff
        measurableSet_nonterminalMinimizingVectors).nullMeasurableSet
      isRadialGraph_minimizingVectors_sdiff_nonterminalMinimizingVectors

end TauCeti.Manifold
