/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Distance

/-!
# The cut time and the cut locus of a point

Let `p` be a point of a Riemannian manifold and `v` a tangent vector at `p`. The radial geodesic
`t ↦ exp_p (t • v)` *minimizes* up to time `t ≥ 0` when `d(p, exp_p (t • v)) = ‖t • v‖`. The
*cut time* of `v` is the supremum, in `[0, ∞]`, of these times. For a unit vector `v` it is the
time after which the geodesic stops minimizing; it is `∞` for `v = 0`.

Shorter radial segments of a minimizing segment minimize, so every time before the cut time is
minimizing. On a complete manifold the minimizing times form a closed set, so the cut time itself
is minimizing when it is finite: the minimizing times are exactly the times `t ≥ 0` up to the cut
time. For a unit vector the cut time is at least the injectivity radius, and every cut time is
positive.

The *tangent cut locus* of `p` is the set of the vectors `cutTime p v • v` with `v` a unit vector
of finite cut time, and the *cut locus* of `p` is its image under `exp_p`.

The cut time here is the unbounded cut time of a radial geodesic from its starting point. Cut times
of `1`-Lipschitz rays relative to a set, a time domain and a cap are `TauCeti.rayCutTime`.

## Main definitions

* `TauCeti.Manifold.cutTime`: the cut time of a tangent vector.
* `TauCeti.Manifold.tangentCutLocus`: the tangent cut locus of a point.
* `TauCeti.Manifold.cutLocus`: the cut locus of a point.

## Main results

* `TauCeti.Manifold.dist_riemannianExp_smul_eq_of_lt_cutTime`: the radial geodesic minimizes
  before the cut time.
* `TauCeti.Manifold.dist_riemannianExp_smul_eq_of_le_cutTime`: on a complete manifold it
  minimizes up to the cut time.
* `TauCeti.Manifold.dist_riemannianExp_smul_lt_of_cutTime_lt`: it does not minimize past the cut
  time.
* `TauCeti.Manifold.injectivityRadius_le_cutTime`: the cut time of a unit vector is at least the
  injectivity radius.
* `TauCeti.Manifold.cutTime_pos` and `TauCeti.Manifold.cutTime_zero`: every cut time is positive,
  and the cut time of the zero vector is infinite.
* `TauCeti.Manifold.mem_tangentCutLocus_iff`: a vector is in the tangent cut locus exactly when it
  is nonzero and its length is the cut time of its direction.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, second edition, Chapter 10, section on cut
  points.
* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 13, §2.
-/

public section

open Bundle Manifold Set Topology
open scoped ContDiff Manifold ENNReal NNReal

noncomputable section

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {p : M} {v : TangentSpace I p} {t : ℝ}

variable (I M) in
/-- The **cut time** of a tangent vector `v` at `p`: the supremum, in `[0, ∞]`, of the times
`t ≥ 0` up to which the radial geodesic `s ↦ exp_p (s • v)` minimizes, that is, such that
`d(p, exp_p (t • v)) = ‖t • v‖`. -/
def cutTime (p : M) (v : TangentSpace I p) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 ≤ t ∧ dist p (riemannianExp I M p (t • v)) = ‖t • v‖), ENNReal.ofReal t

variable (I M) in
/-- The **tangent cut locus** of `p`: the vectors `cutTime p v • v`, for the unit tangent vectors
`v` at `p` whose cut time is finite. -/
def tangentCutLocus (p : M) : Set (TangentSpace I p) :=
  {w | ∃ v : TangentSpace I p, ‖v‖ = 1 ∧ cutTime I M p v ≠ ⊤ ∧
    (cutTime I M p v).toReal • v = w}

variable (I M) in
/-- The **cut locus** of `p`: the image of its tangent cut locus under `exp_p`, that is, the
points at which the unit-speed geodesics from `p` stop minimizing. -/
def cutLocus (p : M) : Set M := riemannianExp I M p '' tangentCutLocus I M p

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The vectors of the tangent cut locus are the vectors `cutTime p v • v`, for the unit vectors
`v` of finite cut time. -/
theorem mem_tangentCutLocus_iff_exists {w : TangentSpace I p} :
    w ∈ tangentCutLocus I M p ↔ ∃ v : TangentSpace I p, ‖v‖ = 1 ∧ cutTime I M p v ≠ ⊤ ∧
      (cutTime I M p v).toReal • v = w := by
  rw [tangentCutLocus, mem_ofPred_eq]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- The cut locus is the image of the tangent cut locus under the exponential map. -/
theorem cutLocus_def (p : M) :
    cutLocus I M p = riemannianExp I M p '' tangentCutLocus I M p := by
  rw [cutLocus]

omit [I.Boundaryless] [IsRiemannianManifold I M] in
/-- A time up to which the radial geodesic minimizes is at most the cut time. -/
theorem ofReal_le_cutTime (h : dist p (riemannianExp I M p (t • v)) = ‖t • v‖) :
    ENNReal.ofReal t ≤ cutTime I M p v := by
  rcases le_or_gt 0 t with ht | ht
  · exact le_iSup₂_of_le (f := fun (t : ℝ) (_ : 0 ≤ t ∧
      dist p (riemannianExp I M p (t • v)) = ‖t • v‖) ↦ ENNReal.ofReal t) t ⟨ht, h⟩ le_rfl
  · simp [ENNReal.ofReal_of_nonpos ht.le]

omit [IsRiemannianManifold I M] in
/-- The radial geodesic of the zero vector is constant, so its cut time is infinite. -/
@[simp] theorem cutTime_zero (p : M) : cutTime I M p 0 = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  simpa using ofReal_le_cutTime (I := I) (p := p) (v := 0) (t := r)
    (by rw [smul_zero, riemannianExp_zero, dist_self, norm_zero])

/-- **The radial geodesic minimizes before the cut time.** -/
theorem dist_riemannianExp_smul_eq_of_lt_cutTime (ht : 0 ≤ t)
    (h : ENNReal.ofReal t < cutTime I M p v) :
    dist p (riemannianExp I M p (t • v)) = ‖t • v‖ := by
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp h
  obtain ⟨⟨-, hsmin⟩, hlt⟩ := lt_iSup_iff.mp hs
  exact dist_riemannianExp_smul_eq_norm_of_le hsmin ht
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hlt).le

/-- **The radial geodesic does not minimize past the cut time.** -/
theorem dist_riemannianExp_smul_lt_of_cutTime_lt (h : cutTime I M p v < ENNReal.ofReal t) :
    dist p (riemannianExp I M p (t • v)) < ‖t • v‖ :=
  (dist_riemannianExp_le p (t • v)).lt_of_ne fun heq ↦ (ofReal_le_cutTime heq).not_gt h

/-- On a complete manifold the radial geodesic minimizes up to the cut time included. -/
theorem dist_riemannianExp_smul_eq_of_le_cutTime [CompleteSpace M] (ht : 0 ≤ t)
    (h : ENNReal.ofReal t ≤ cutTime I M p v) :
    dist p (riemannianExp I M p (t • v)) = ‖t • v‖ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  have hclosed : IsClosed {s : ℝ | dist p (riemannianExp I M p (s • v)) = ‖s • v‖} :=
    (isClosed_setOf_dist_riemannianExp_eq_norm
      (expDomain_eq_univ_of_completeSpace (I := I) p)).preimage
      (continuous_id.smul continuous_const)
  have hsub : Ico 0 t ⊆ {s : ℝ | dist p (riemannianExp I M p (s • v)) = ‖s • v‖} :=
    fun s hs ↦ dist_riemannianExp_smul_eq_of_lt_cutTime hs.1
      (((ENNReal.ofReal_lt_ofReal_iff ht).mpr hs.2).trans_le h)
  have := hclosed.closure_subset_iff.mpr hsub
  rw [closure_Ico ht.ne] at this
  exact this ⟨ht.le, le_rfl⟩

/-- On a complete manifold, the radial geodesic minimizes up to time `t ≥ 0` exactly when `t`
is at most the cut time. -/
theorem dist_riemannianExp_smul_eq_iff_le_cutTime [CompleteSpace M] (ht : 0 ≤ t) :
    dist p (riemannianExp I M p (t • v)) = ‖t • v‖ ↔ ENNReal.ofReal t ≤ cutTime I M p v :=
  ⟨ofReal_le_cutTime, dist_riemannianExp_smul_eq_of_le_cutTime ht⟩

/-- **The cut time is at least the injectivity radius.** For a unit tangent vector `v`, the
radial geodesic minimizes in every normal tangent ball. -/
theorem injectivityRadius_le_cutTime (hv : ‖v‖ = 1) :
    injectivityRadiusAt I M p ≤ cutTime I M p v := by
  rw [injectivityRadiusAt_def]
  refine iSup₂_le fun r hr ↦ le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  lift c to ℝ≥0 using hc.ne_top
  have hcr : (c : ℝ) < r :=
    (ENNReal.ofReal_lt_ofReal_iff_of_nonneg c.coe_nonneg).mp
      (by simpa only [ENNReal.ofReal_coe_nnreal] using hc)
  have hmem : (c : ℝ) • v ∈ Metric.ball (0 : TangentSpace I p) r := by
    rwa [mem_ball_zero_iff, norm_smul, hv, mul_one, Real.norm_eq_abs, NNReal.abs_eq]
  simpa using ofReal_le_cutTime (hr.dist_riemannianExp_eq_of_mem_ball subset_rfl hmem)

/-- **The cut time is positive.** -/
theorem cutTime_pos : 0 < cutTime I M p v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv' : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hinj := injectivityRadiusAt_pos (I := I) p
  rw [injectivityRadiusAt_def] at hinj
  obtain ⟨r, hr⟩ := lt_iSup_iff.1 hinj
  obtain ⟨hN, hr0⟩ := lt_iSup_iff.1 hr
  have hr0 : 0 < r := ENNReal.ofReal_pos.1 hr0
  have ht : 0 < r / (2 * ‖v‖) := by positivity
  have hmem : (r / (2 * ‖v‖)) • v ∈ Metric.ball (0 : TangentSpace I p) r := by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div,
      mul_div_mul_right _ _ hv'.ne']
    linarith
  exact (ENNReal.ofReal_pos.2 ht).trans_le
    (ofReal_le_cutTime (hN.dist_riemannianExp_eq_of_mem_ball subset_rfl hmem))

/-- A tangent vector belongs to the tangent cut locus exactly when it is nonzero and its length is
the cut time of its direction. -/
theorem mem_tangentCutLocus_iff {w : TangentSpace I p} :
    w ∈ tangentCutLocus I M p ↔ w ≠ 0 ∧ cutTime I M p (‖w‖⁻¹ • w) = ENNReal.ofReal ‖w‖ := by
  constructor
  · rintro ⟨v, hv, hfin, rfl⟩
    have hT : 0 < (cutTime I M p v).toReal := ENNReal.toReal_pos cutTime_pos.ne' hfin
    have hnorm : ‖(cutTime I M p v).toReal • v‖ = (cutTime I M p v).toReal := by
      rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos hT]
    refine ⟨fun h ↦ hT.ne' (by simpa [h] using hnorm.symm), ?_⟩
    rw [hnorm, smul_smul, inv_mul_cancel₀ hT.ne', one_smul, ENNReal.ofReal_toReal hfin]
  · rintro ⟨hw, h⟩
    have hw' : 0 < ‖w‖ := norm_pos_iff.mpr hw
    refine ⟨‖w‖⁻¹ • w, ?_, by simp [h], ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw'.ne']
    · rw [h, ENNReal.toReal_ofReal hw'.le, smul_smul, mul_inv_cancel₀ hw'.ne', one_smul]

/-- On a complete manifold, the radial geodesic to a vector of the tangent cut locus minimizes. -/
theorem dist_riemannianExp_eq_of_mem_tangentCutLocus [CompleteSpace M] {w : TangentSpace I p}
    (hw : w ∈ tangentCutLocus I M p) : dist p (riemannianExp I M p w) = ‖w‖ := by
  obtain ⟨v, -, hfin, rfl⟩ := hw
  exact dist_riemannianExp_smul_eq_of_le_cutTime ENNReal.toReal_nonneg
    (ENNReal.ofReal_toReal hfin).le

end TauCeti.Manifold
