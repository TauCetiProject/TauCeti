/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Distance

/-!
# The cut time and the cut locus of a point

Let `p` be a point of a Riemannian manifold and `v` a tangent vector at `p`. The radial geodesic
`t ↦ exp_p (t • v)` is defined geometrically at times with `t • v ∈ expDomain I M p`.
It minimizes up to such a time `t ≥ 0` when `edist p (exp_p (t • v)) = ‖t • v‖ₑ`. The *cut time*
of `v` is the supremum of the minimizing times in `[0, ∞]`. For a unit vector `v` it is the
time after which the geodesic stops minimizing; it is `∞` for `v = 0`.

Shorter radial segments of a minimizing segment minimize, so every time before the cut time is
minimizing. The cut time itself is minimizing when finite and its tangent vector lies in the
exponential domain. On a complete manifold every tangent vector is in this domain.
The injectivity radius divided by the speed bounds the cut time from below. Every cut time is
positive, and scaling the velocity by a positive factor divides the time by the same factor.

The *tangent cut locus* of `p` is the set of the vectors `cutTime p v • v` with `v` a unit vector
of finite cut time for which this vector belongs to the exponential domain. The *cut locus*
of `p` is its image under `exp_p`. A finite escape time without a geodesic endpoint therefore
does not contribute a cut point.

The cut time here is the unbounded cut time of a radial geodesic from its starting point. Cut times
of `1`-Lipschitz rays relative to a set, a time domain and a cap are `TauCeti.rayCutTime`.

## Main definitions

* `TauCeti.Manifold.cutTime`: the cut time of a tangent vector.
* `TauCeti.Manifold.tangentCutLocus`: the tangent cut locus of a point.
* `TauCeti.Manifold.cutLocus`: the cut locus of a point.

## Main results

* `TauCeti.Manifold.edist_riemannianExp_smul_eq_of_lt_cutTime`: the radial geodesic minimizes
  before the cut time.
* `TauCeti.Manifold.edist_riemannianExp_smul_eq_of_le_cutTime`: it minimizes up to the cut time
  when the endpoint vector belongs to the exponential domain.
* `TauCeti.Manifold.edist_riemannianExp_smul_lt_of_cutTime_lt`: it does not minimize past the cut
  time.
* `TauCeti.Manifold.injectivityRadiusAt_le_cutTime`: the cut time at speed at most one is at
  least the injectivity radius.
* `TauCeti.Manifold.cutTime_pos` and `TauCeti.Manifold.cutTime_zero`: every cut time is positive,
  and the cut time of the zero vector is infinite.
* `TauCeti.Manifold.mem_tangentCutLocus_iff`: a vector is in the tangent cut locus exactly when it
  lies in the exponential domain, is nonzero, and has length equal to the cut time of its direction.

* `TauCeti.Manifold.mem_cutLocus_iff`: a point belongs to the cut locus if it is the exponential
  image of a vector in the tangent cut locus.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 10, section on cut
  points.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 13, §2.
-/

public section

open Bundle Filter Manifold Set Topology
open scoped ContDiff Manifold ENNReal NNReal

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {p : M} {v : TangentSpace I p} {t : ℝ}

variable (I M) in
/-- The **cut time** of a tangent vector `v` at `p`: the supremum, in `[0, ∞]`, of the times
`t ≥ 0` up to which the radial geodesic `s ↦ exp_p (s • v)` minimizes, that is, such that
`edist p (exp_p (t • v)) = ‖t • v‖ₑ`. -/
def cutTime (p : M) (v : TangentSpace I p) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 ≤ t ∧ edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ), ENNReal.ofReal t

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The cut time is the supremum of the nonnegative minimizing times. -/
theorem cutTime_def (p : M) (v : TangentSpace I p) :
    cutTime I M p v =
      ⨆ (t : ℝ) (_ : 0 ≤ t ∧ edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ),
        ENNReal.ofReal t := by
  rw [cutTime]

variable (I M) in
/-- The **tangent cut locus** of `p`: the vectors `cutTime p v • v`, for the unit tangent vectors
`v` at `p` with finite cut time whose endpoint vector lies in the exponential domain. -/
def tangentCutLocus (p : M) : Set (TangentSpace I p) :=
  {w | w ∈ expDomain I M p ∧ ∃ v : TangentSpace I p, ‖v‖ = 1 ∧ cutTime I M p v ≠ ⊤ ∧
    (cutTime I M p v).toReal • v = w}

variable (I M) in
/-- The **cut locus** of `p`: the image of its tangent cut locus under `exp_p`, that is, the
endpoints of unit-speed geodesics from `p` at their cut times in the exponential domain. -/
def cutLocus (p : M) : Set M := riemannianExp I M p '' tangentCutLocus I M p

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The vectors of the tangent cut locus are the vectors `cutTime p v • v`, for the unit vectors
`v` of finite cut time, provided the vectors belong to the exponential domain. -/
theorem mem_tangentCutLocus_iff_exists {w : TangentSpace I p} :
    w ∈ tangentCutLocus I M p ↔ w ∈ expDomain I M p ∧
      ∃ v : TangentSpace I p, ‖v‖ = 1 ∧ cutTime I M p v ≠ ⊤ ∧ (cutTime I M p v).toReal • v = w := by
  rw [tangentCutLocus, mem_ofPred_eq]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The cut locus is the image of the tangent cut locus under the exponential map. -/
theorem cutLocus_def (p : M) :
    cutLocus I M p = riemannianExp I M p '' tangentCutLocus I M p := by
  rw [cutLocus]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- A time up to which the radial geodesic minimizes is at most the cut time. -/
theorem ofReal_le_cutTime_of_edist_eq (h : edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ) :
    ENNReal.ofReal t ≤ cutTime I M p v := by
  rcases le_or_gt 0 t with ht | ht
  · exact le_iSup₂_of_le (f := fun (t : ℝ) (_ : 0 ≤ t ∧
      edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ) ↦ ENNReal.ofReal t) t ⟨ht, h⟩ le_rfl
  · simp [ENNReal.ofReal_of_nonpos ht.le]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- A bound for all nonnegative minimizing times is a bound for the cut time. -/
theorem cutTime_le_iff_forall_edist {c : ℝ≥0∞} :
    cutTime I M p v ≤ c ↔
      ∀ t : ℝ, 0 ≤ t → edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ →
        ENNReal.ofReal t ≤ c := by
  simp only [cutTime_def, iSup₂_le_iff, forall_and_index]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Cut points are the exponential images of vectors in the tangent cut locus. -/
theorem mem_cutLocus_iff {q : M} :
    q ∈ cutLocus I M p ↔ ∃ w ∈ tangentCutLocus I M p, riemannianExp I M p w = q :=
  Iff.rfl

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- Multiplying the velocity by a positive scalar divides the cut time by that scalar. -/
theorem cutTime_smul {a : ℝ} (ha : 0 < a) :
    cutTime I M p (a • v) = cutTime I M p v / ENNReal.ofReal a := by
  have ha₀ := (ENNReal.ofReal_pos.mpr ha).ne'
  have ha_top := ENNReal.ofReal_ne_top (r := a)
  apply le_antisymm
  · refine cutTime_le_iff_forall_edist.mpr fun t ht hmin ↦
      (ENNReal.le_div_iff_mul_le (Or.inl ha₀) (Or.inl ha_top)).mpr ?_
    rw [← ENNReal.ofReal_mul ht]
    exact ofReal_le_cutTime_of_edist_eq (by simpa only [smul_smul] using hmin)
  · refine (ENNReal.div_le_iff ha₀ ha_top).mpr (cutTime_le_iff_forall_edist.mpr fun t ht hmin ↦ ?_)
    have heq : (t / a) • (a • v) = t • v := by rw [smul_smul, div_mul_cancel₀ _ ha.ne']
    have h := ofReal_le_cutTime_of_edist_eq (v := a • v) (t := t / a) (by rwa [heq])
    have ht' : 0 ≤ t / a := div_nonneg ht ha.le
    simpa only [← ENNReal.ofReal_mul ht', div_mul_cancel₀ _ ha.ne'] using
      mul_le_mul_left h (ENNReal.ofReal a)

omit [IsRiemannianManifold I M] in
/-- The radial geodesic of the zero vector is constant, so its cut time is infinite. -/
@[simp] theorem cutTime_zero (p : M) : cutTime I M p 0 = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  simpa using ofReal_le_cutTime_of_edist_eq (I := I) (p := p) (v := 0) (t := r)
    (by rw [smul_zero, riemannianExp_zero, edist_self, eNorm_zero])

private theorem edist_riemannianExp_smul_eq_enorm_of_le {a b : ℝ}
    (hmin : edist p (riemannianExp I M p (a • v)) = ‖a • v‖ₑ) (hb : 0 ≤ b) (hba : b ≤ a) :
    edist p (riemannianExp I M p (b • v)) = ‖b • v‖ₑ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  rcases (hb.trans hba).eq_or_lt with rfl | ha
  · simp [le_antisymm hba hb]
  have hdom : a • v ∈ expDomain I M p := by
    by_contra hn
    have hz : (0 : ℝ≥0∞) = ‖a • v‖ₑ := by simpa [hn] using hmin
    have hp : (0 : ℝ≥0∞) < ‖a • v‖ₑ := by
      rw [← ofReal_norm, ENNReal.ofReal_pos, norm_pos_iff]
      exact smul_ne_zero ha.ne' hv
    exact hp.ne' hz.symm
  have haJ : a ∈ geodesicInterval I M p v := by
    rwa [geodesicInterval_eq_preimage_expDomain, mem_preimage]
  have hbJ := ordConnected_geodesicInterval.out zero_mem_geodesicInterval haJ ⟨hb, hba⟩
  have htail := riemannianEDist_riemannianExp_smul_le hba hbJ haJ
  rw [← IsRiemannianManifold.out (I := I)] at htail
  have htri := edist_triangle p (riemannianExp I M p (b • v)) (riemannianExp I M p (a • v))
  have hnorm (t : ℝ) (ht : 0 ≤ t) : ‖t • v‖ₑ = ENNReal.ofReal t * ‖v‖ₑ := by
    rw [← ofReal_norm, norm_smul_of_nonneg ht, ENNReal.ofReal_mul ht, ofReal_norm]
  rw [hmin, hnorm a ha.le] at htri
  have hs : ENNReal.ofReal a = ENNReal.ofReal b + ENNReal.ofReal (a - b) := by
    rw [← ENNReal.ofReal_add hb (sub_nonneg.mpr hba), add_sub_cancel]
  rw [hs, add_mul] at htri
  rw [hnorm b hb]
  refine (edist_riemannianExp_le p (b • v) |>.trans_eq (hnorm b hb)).antisymm ?_
  apply ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (a - b) * ‖v‖ₑ)
    (by simp [ENNReal.mul_ne_top])
  exact htri.trans (add_le_add_right (by simpa only [mul_comm] using htail) _)

/-- **The radial geodesic minimizes before the cut time.** -/
theorem edist_riemannianExp_smul_eq_of_lt_cutTime (ht : 0 ≤ t)
    (h : ENNReal.ofReal t < cutTime I M p v) :
    edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ := by
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp h
  obtain ⟨⟨-, hsmin⟩, hlt⟩ := lt_iSup_iff.mp hs
  exact edist_riemannianExp_smul_eq_enorm_of_le hsmin ht
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hlt).le

/-- **The radial geodesic does not minimize past the cut time.** -/
theorem edist_riemannianExp_smul_lt_of_cutTime_lt (h : cutTime I M p v < ENNReal.ofReal t) :
    edist p (riemannianExp I M p (t • v)) < ‖t • v‖ₑ :=
  (edist_riemannianExp_le p (t • v)).lt_of_ne fun heq ↦ (ofReal_le_cutTime_of_edist_eq heq).not_gt h

/-- At a time in the exponential domain, the radial geodesic minimizes up to and including
the cut time. -/
theorem edist_riemannianExp_smul_eq_of_le_cutTime (ht : 0 ≤ t)
    (hdom : t • v ∈ expDomain I M p) (h : ENNReal.ofReal t ≤ cutTime I M p v) :
    edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hsmul : Continuous (fun s : ℝ ↦ s • v) := continuous_id.smul continuous_const
  have hexp := continuousAt_riemannianExp hdom
  have hdist : ContinuousAt (fun s : ℝ ↦ edist p (riemannianExp I M p (s • v))) t :=
    continuousAt_const.edist (hexp.comp' (f := fun s : ℝ ↦ s • v) hsmul.continuousAt)
  have hnorm : ContinuousAt (fun s : ℝ ↦ ‖s • v‖ₑ) t := hsmul.eNorm.continuousAt
  have : NeBot (𝓝[Ico 0 t] t) := right_nhdsWithin_Ico_neBot ht
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[Ico 0 t] t) hdist.continuousWithinAt
    hnorm.continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin (s := Ico 0 t) (a := t)] with s hs
  exact edist_riemannianExp_smul_eq_of_lt_cutTime hs.1
    (((ENNReal.ofReal_lt_ofReal_iff ht).mpr hs.2).trans_le h)

/-- At a nonnegative time in the exponential domain the radial geodesic minimizes exactly
when that time is at most the cut time. -/
theorem edist_riemannianExp_smul_eq_iff_le_cutTime (ht : 0 ≤ t)
    (hdom : t • v ∈ expDomain I M p) :
    edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ ↔ ENNReal.ofReal t ≤ cutTime I M p v :=
  ⟨ofReal_le_cutTime_of_edist_eq, edist_riemannianExp_smul_eq_of_le_cutTime ht hdom⟩

/-- On a complete manifold the radial geodesic minimizes at a nonnegative time exactly when
that time is at most the cut time. -/
theorem edist_riemannianExp_smul_eq_iff_le_cutTime_of_completeSpace [CompleteSpace M] (ht : 0 ≤ t) :
    edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ ↔ ENNReal.ofReal t ≤ cutTime I M p v :=
  edist_riemannianExp_smul_eq_iff_le_cutTime ht (by
    rw [expDomain_eq_univ_of_completeSpace (I := I) p]
    exact mem_univ _)

/-- The injectivity radius divided by the speed is a lower bound for the cut time. -/
theorem injectivityRadiusAt_div_enorm_le_cutTime :
    injectivityRadiusAt I M p / ‖v‖ₑ ≤ cutTime I M p v := by
  rcases eq_or_ne v 0 with rfl | _hv
  · simp
  refine ENNReal.le_of_forall_nnreal_lt fun c hc ↦ ?_
  have hlt : ‖(c : ℝ) • v‖ₑ < injectivityRadiusAt I M p := by
    rw [← ofReal_norm, norm_smul_of_nonneg c.coe_nonneg, ENNReal.ofReal_mul c.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ofReal_norm]
    exact ENNReal.mul_lt_of_lt_div hc
  simpa only [ENNReal.ofReal_coe_nnreal] using ofReal_le_cutTime_of_edist_eq
    (edist_riemannianExp_eq_enorm_of_enorm_lt_injectivityRadiusAt hlt)

/-- At speed at most one, the injectivity radius is a lower bound for the cut time. -/
theorem injectivityRadiusAt_le_cutTime (hv : ‖v‖ ≤ 1) :
    injectivityRadiusAt I M p ≤ cutTime I M p v := by
  have hv' : ‖v‖ₑ ≤ 1 := by
    simpa only [ofReal_norm, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hv
  have h := ENNReal.div_le_div_left hv' (injectivityRadiusAt I M p)
  rw [div_one] at h
  exact h.trans injectivityRadiusAt_div_enorm_le_cutTime

/-- **The cut time is positive.** -/
theorem cutTime_pos : 0 < cutTime I M p v :=
  (ENNReal.div_pos (injectivityRadiusAt_pos p).ne' (by simp)).trans_le
    injectivityRadiusAt_div_enorm_le_cutTime

/-- A tangent vector belongs to the tangent cut locus exactly when it is in the exponential
domain, is nonzero, and has length equal to the cut time of its direction. -/
theorem mem_tangentCutLocus_iff {w : TangentSpace I p} :
    w ∈ tangentCutLocus I M p ↔ w ∈ expDomain I M p ∧ w ≠ 0 ∧
      cutTime I M p (NormedSpace.normalize w) = ENNReal.ofReal ‖w‖ := by
  constructor
  · rintro ⟨hdom, v, hv, hfin, rfl⟩
    have hT : 0 < (cutTime I M p v).toReal := ENNReal.toReal_pos cutTime_pos.ne' hfin
    have hnorm : ‖(cutTime I M p v).toReal • v‖ = (cutTime I M p v).toReal := by
      rw [norm_smul_of_nonneg hT.le, hv, mul_one]
    refine ⟨hdom, fun h ↦ hT.ne' (by simpa [h] using hnorm.symm), ?_⟩
    rw [NormedSpace.normalize_smul_of_pos hT, NormedSpace.normalize_eq_self_of_norm_eq_one hv,
      hnorm, ENNReal.ofReal_toReal hfin]
  · rintro ⟨hdom, hw, h⟩
    refine ⟨hdom, NormedSpace.normalize w, NormedSpace.norm_normalize hw, by simp [h], ?_⟩
    rw [h, ENNReal.toReal_ofReal (norm_nonneg w), NormedSpace.norm_smul_normalize]

/-- The radial geodesic to a vector of the tangent cut locus minimizes. -/
theorem edist_riemannianExp_eq_of_mem_tangentCutLocus {w : TangentSpace I p}
    (hw : w ∈ tangentCutLocus I M p) : edist p (riemannianExp I M p w) = ‖w‖ₑ := by
  obtain ⟨hdom, v, -, hfin, rfl⟩ := hw
  exact edist_riemannianExp_smul_eq_of_le_cutTime ENNReal.toReal_nonneg hdom
    (ENNReal.ofReal_toReal hfin).le

section Metric

variable {N : Type*} [MetricSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [RiemannianBundle (fun x : N ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [IsRiemannianManifold I N] {q : N} {w : TangentSpace I q}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ N]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : N ↦ TangentSpace I x)]
  [IsRiemannianManifold I N] in
private theorem edist_eq_enorm_iff_dist_eq_norm {x y : N} {z : TangentSpace I q} :
    edist x y = ‖z‖ₑ ↔ dist x y = ‖z‖ := by
  rw [edist_dist, ← ofReal_norm, ENNReal.ofReal_eq_ofReal_iff dist_nonneg (norm_nonneg _)]

omit [I.Boundaryless] [IsRiemannianManifold I N] in
/-- A time up to which the radial geodesic minimizes is at most the cut time. -/
theorem ofReal_le_cutTime (h : dist q (riemannianExp I N q (t • w)) = ‖t • w‖) :
    ENNReal.ofReal t ≤ cutTime I N q w :=
  ofReal_le_cutTime_of_edist_eq (edist_eq_enorm_iff_dist_eq_norm.mpr h)

omit [I.Boundaryless] [IsRiemannianManifold I N] in
/-- A bound for all nonnegative minimizing times is a bound for the cut time. -/
theorem cutTime_le_iff {c : ℝ≥0∞} :
    cutTime I N q w ≤ c ↔
      ∀ t : ℝ, 0 ≤ t → dist q (riemannianExp I N q (t • w)) = ‖t • w‖ →
        ENNReal.ofReal t ≤ c := by
  simp only [cutTime_le_iff_forall_edist, edist_eq_enorm_iff_dist_eq_norm]

/-- The radial geodesic minimizes before the cut time. -/
theorem dist_riemannianExp_smul_eq_of_lt_cutTime (ht : 0 ≤ t)
    (h : ENNReal.ofReal t < cutTime I N q w) :
    dist q (riemannianExp I N q (t • w)) = ‖t • w‖ :=
  edist_eq_enorm_iff_dist_eq_norm.mp (edist_riemannianExp_smul_eq_of_lt_cutTime ht h)

/-- The radial geodesic does not minimize past the cut time. -/
theorem dist_riemannianExp_smul_lt_of_cutTime_lt (h : cutTime I N q w < ENNReal.ofReal t) :
    dist q (riemannianExp I N q (t • w)) < ‖t • w‖ := by
  have h' := edist_riemannianExp_smul_lt_of_cutTime_lt h
  rwa [edist_dist, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at h'

/-- The radial geodesic minimizes up to and including the cut time in the exponential domain. -/
theorem dist_riemannianExp_smul_eq_of_le_cutTime (ht : 0 ≤ t)
    (hdom : t • w ∈ expDomain I N q) (h : ENNReal.ofReal t ≤ cutTime I N q w) :
    dist q (riemannianExp I N q (t • w)) = ‖t • w‖ :=
  edist_eq_enorm_iff_dist_eq_norm.mp (edist_riemannianExp_smul_eq_of_le_cutTime ht hdom h)

/-- In the exponential domain the radial geodesic minimizes at a nonnegative time exactly when
that time is at most the cut time. -/
theorem dist_riemannianExp_smul_eq_iff_le_cutTime (ht : 0 ≤ t)
    (hdom : t • w ∈ expDomain I N q) :
    dist q (riemannianExp I N q (t • w)) = ‖t • w‖ ↔ ENNReal.ofReal t ≤ cutTime I N q w :=
  edist_eq_enorm_iff_dist_eq_norm.symm.trans (edist_riemannianExp_smul_eq_iff_le_cutTime ht hdom)

/-- On a complete manifold the radial geodesic minimizes at a nonnegative time exactly when
that time is at most the cut time. -/
theorem dist_riemannianExp_smul_eq_iff_le_cutTime_of_completeSpace [CompleteSpace N] (ht : 0 ≤ t) :
    dist q (riemannianExp I N q (t • w)) = ‖t • w‖ ↔ ENNReal.ofReal t ≤ cutTime I N q w :=
  edist_eq_enorm_iff_dist_eq_norm.symm.trans
    (edist_riemannianExp_smul_eq_iff_le_cutTime_of_completeSpace ht)

/-- The radial geodesic to a vector of the tangent cut locus minimizes. -/
theorem dist_riemannianExp_eq_of_mem_tangentCutLocus (hw : w ∈ tangentCutLocus I N q) :
    dist q (riemannianExp I N q w) = ‖w‖ :=
  edist_eq_enorm_iff_dist_eq_norm.mp (edist_riemannianExp_eq_of_mem_tangentCutLocus hw)

end Metric

end TauCeti.Manifold
