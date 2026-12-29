/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.InjectivityRadius.Distance
import TauCeti.Analysis.Normed.Group.ENorm
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic

/-!
# The cut time and the cut locus of a point

Let `p` be a point of a Riemannian manifold and `v` a tangent vector at `p`. The radial geodesic
`t ↦ exp_p (t • v)` is defined geometrically at times with `t • v ∈ expDomain I M p`.
It minimizes up to such a time `t ≥ 0` when `riemannianEDist I p (exp_p (t • v)) = ‖t • v‖ₑ`. The
*cut time* of `v` is the supremum of the minimizing times in `[0, ∞]`. For a unit vector `v` it is
the time after which the geodesic stops minimizing; it is `∞` for `v = 0`.

Shorter radial segments of a minimizing segment minimize, so every time before the cut time is
minimizing. The cut time itself is minimizing when finite and its tangent vector lies in the
exponential domain. On a complete manifold every tangent vector is in this domain.
The injectivity radius divided by the speed bounds the cut time from below. Every cut time is
positive, and scaling the velocity by a positive factor divides the time by the same factor.

The *tangent cut locus* of `p` is the set of the vectors `cutTime p v • v` with `v` a unit vector
of finite cut time for which this vector belongs to the exponential domain. The *cut locus*
of `p` is its image under `exp_p`. A finite escape time without a geodesic endpoint therefore
does not contribute a cut point.

The definitions use the intrinsic distance `riemannianEDist I`, so they apply to a manifold with
another ambient distance, such as the round sphere with the distance of the surrounding space. Each
minimizing statement comes in three forms: for `riemannianEDist I`, and, when the distance of `M` is
the Riemannian one (`IsRiemannianManifold I M`), for `edist` and `dist`.

The cut time here is the unbounded cut time of a radial geodesic from its starting point. Cut times
of `1`-Lipschitz rays relative to a set, a time domain and a cap are `TauCeti.rayCutTime`.

## Main definitions

* `TauCeti.Manifold.cutTime`: the cut time of a tangent vector.
* `TauCeti.Manifold.tangentCutLocus`: the tangent cut locus of a point.
* `TauCeti.Manifold.cutLocus`: the cut locus of a point.

## Main results

* `TauCeti.Manifold.riemannianEDist_riemannianExp_smul_eq_of_lt_cutTime`: the radial geodesic
  minimizes before the cut time.
* `TauCeti.Manifold.riemannianEDist_riemannianExp_smul_eq_of_le_cutTime`: it minimizes up to the cut
  time when the endpoint vector belongs to the exponential domain.
* `TauCeti.Manifold.riemannianEDist_riemannianExp_smul_lt_of_cutTime_lt`: it does not minimize past
  the cut time.
* `TauCeti.Manifold.injectivityRadiusAt_le_cutTime`: the cut time at speed at most one is at
  least the injectivity radius.
* `TauCeti.Manifold.cutTime_pos` and `TauCeti.Manifold.cutTime_zero`: every cut time is positive,
  and the cut time of the zero vector is infinite.
* `TauCeti.Manifold.cutTime_eq_top_iff_forall_riemannianEDist`: the cut time is infinite exactly
  when the radial geodesic minimizes at every nonnegative time.
* `TauCeti.Manifold.smul_mem_expDomain_of_lt_cutTime` and
  `TauCeti.Manifold.cutTime_le_of_notMem_expDomain`: the radial geodesic is defined before the cut
  time, so a time at which it is not defined bounds the cut time.
* `TauCeti.Manifold.mem_tangentCutLocus_iff`: a vector is in the tangent cut locus exactly when it
  lies in the exponential domain, is nonzero, and has length equal to the cut time of its direction.
* `TauCeti.Manifold.zero_notMem_tangentCutLocus` and `TauCeti.Manifold.self_notMem_cutLocus`: the
  zero vector is not in the tangent cut locus of `p`, and `p` is not in its own cut locus.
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
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}

section Intrinsic

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {p : M} {v : TangentSpace I p} {t : ℝ}

variable (I M) in
/-- The **cut time** of a tangent vector `v` at `p`: the supremum, in `[0, ∞]`, of the times
`t ≥ 0` up to which the radial geodesic `s ↦ exp_p (s • v)` minimizes, that is, such that
`riemannianEDist I p (exp_p (t • v)) = ‖t • v‖ₑ`. -/
def cutTime (p : M) (v : TangentSpace I p) : ℝ≥0∞ :=
  ⨆ (t : ℝ) (_ : 0 ≤ t ∧ riemannianEDist I p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ),
    ENNReal.ofReal t

/-- The cut time is the supremum of the nonnegative minimizing times. -/
theorem cutTime_def (p : M) (v : TangentSpace I p) :
    cutTime I M p v =
      ⨆ (t : ℝ) (_ : 0 ≤ t ∧ riemannianEDist I p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ),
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

/-- The vectors of the tangent cut locus are the vectors `cutTime p v • v`, for the unit vectors
`v` of finite cut time, provided the vectors belong to the exponential domain. -/
theorem mem_tangentCutLocus_iff_exists {w : TangentSpace I p} :
    w ∈ tangentCutLocus I M p ↔ w ∈ expDomain I M p ∧
      ∃ v : TangentSpace I p, ‖v‖ = 1 ∧ cutTime I M p v ≠ ⊤ ∧ (cutTime I M p v).toReal • v = w := by
  rw [tangentCutLocus, mem_ofPred_eq]

/-- The cut locus is the image of the tangent cut locus under the exponential map. -/
theorem cutLocus_def (p : M) :
    cutLocus I M p = riemannianExp I M p '' tangentCutLocus I M p := by
  rw [cutLocus]

/-- A time up to which the radial geodesic minimizes is at most the cut time. -/
theorem ofReal_le_cutTime_of_riemannianEDist_eq
    (h : riemannianEDist I p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ) :
    ENNReal.ofReal t ≤ cutTime I M p v := by
  rcases le_or_gt 0 t with ht | ht
  · exact le_iSup₂_of_le (f := fun (t : ℝ) (_ : 0 ≤ t ∧
      riemannianEDist I p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ) ↦ ENNReal.ofReal t)
      t ⟨ht, h⟩ le_rfl
  · simp [ENNReal.ofReal_of_nonpos ht.le]

/-- A bound for all nonnegative minimizing times is a bound for the cut time. -/
theorem cutTime_le_iff_forall_riemannianEDist {c : ℝ≥0∞} :
    cutTime I M p v ≤ c ↔
      ∀ t : ℝ, 0 ≤ t → riemannianEDist I p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ →
        ENNReal.ofReal t ≤ c := by
  simp only [cutTime_def, iSup₂_le_iff, forall_and_index]

/-- Cut points are the exponential images of vectors in the tangent cut locus. -/
theorem mem_cutLocus_iff {q : M} :
    q ∈ cutLocus I M p ↔ ∃ w ∈ tangentCutLocus I M p, riemannianExp I M p w = q :=
  Iff.rfl

/-- Multiplying the velocity by a positive scalar divides the cut time by that scalar. -/
theorem cutTime_smul {a : ℝ} (ha : 0 < a) :
    cutTime I M p (a • v) = cutTime I M p v / ENNReal.ofReal a := by
  have ha₀ := (ENNReal.ofReal_pos.mpr ha).ne'
  have ha_top := ENNReal.ofReal_ne_top (r := a)
  apply le_antisymm
  · refine cutTime_le_iff_forall_riemannianEDist.mpr fun t ht hmin ↦
      (ENNReal.le_div_iff_mul_le (Or.inl ha₀) (Or.inl ha_top)).mpr ?_
    rw [← ENNReal.ofReal_mul ht]
    exact ofReal_le_cutTime_of_riemannianEDist_eq (by simpa only [smul_smul] using hmin)
  · refine (ENNReal.div_le_iff ha₀ ha_top).mpr
      (cutTime_le_iff_forall_riemannianEDist.mpr fun t ht hmin ↦ ?_)
    have heq : (t / a) • (a • v) = t • v := by rw [smul_smul, div_mul_cancel₀ _ ha.ne']
    have h := ofReal_le_cutTime_of_riemannianEDist_eq (v := a • v) (t := t / a) (by rwa [heq])
    have ht' : 0 ≤ t / a := div_nonneg ht ha.le
    simpa only [← ENNReal.ofReal_mul ht', div_mul_cancel₀ _ ha.ne'] using
      mul_le_mul_left h (ENNReal.ofReal a)

variable [I.Boundaryless]

/-- The radial geodesic is defined before the cut time. -/
theorem smul_mem_expDomain_of_lt_cutTime (ht : 0 ≤ t) (h : ENNReal.ofReal t < cutTime I M p v) :
    t • v ∈ expDomain I M p := by
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp h
  obtain ⟨⟨-, hsmin⟩, hlt⟩ := lt_iSup_iff.mp hs
  exact mem_geodesicInterval_iff_smul_mem_expDomain.mp <|
    ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr
        (mem_expDomain_of_enorm_le_riemannianEDist hsmin.ge))
      ⟨ht, ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hlt).le⟩

/-- A nonnegative time at which the radial geodesic is not defined is at least the cut time. -/
theorem cutTime_le_of_notMem_expDomain (ht : 0 ≤ t) (h : t • v ∉ expDomain I M p) :
    cutTime I M p v ≤ ENNReal.ofReal t :=
  le_of_not_gt fun hlt ↦ h (smul_mem_expDomain_of_lt_cutTime ht hlt)

variable [T2Space M]

/-- **The radial geodesic minimizes before the cut time.** -/
theorem riemannianEDist_riemannianExp_smul_eq_of_lt_cutTime (ht : 0 ≤ t)
    (h : ENNReal.ofReal t < cutTime I M p v) :
    riemannianEDist I p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ := by
  obtain ⟨s, hs⟩ := lt_iSup_iff.mp h
  obtain ⟨⟨-, hsmin⟩, hlt⟩ := lt_iSup_iff.mp hs
  exact riemannianEDist_riemannianExp_smul_eq_enorm_of_le hsmin.ge ht
    ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht).mp hlt).le

/-- The cut time is infinite exactly when the radial geodesic minimizes at every nonnegative
time. -/
theorem cutTime_eq_top_iff_forall_riemannianEDist :
    cutTime I M p v = ⊤ ↔
      ∀ t : ℝ, 0 ≤ t → riemannianEDist I p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ :=
  ⟨fun h _ ht ↦ riemannianEDist_riemannianExp_smul_eq_of_lt_cutTime ht (h ▸ ENNReal.ofReal_lt_top),
    fun h ↦ ENNReal.eq_top_of_forall_nnreal_le fun r ↦ by
      simpa using ofReal_le_cutTime_of_riemannianEDist_eq (h r r.coe_nonneg)⟩

/-- The radial geodesic of the zero vector is constant, so its cut time is infinite. -/
@[simp] theorem cutTime_zero (p : M) : cutTime I M p 0 = ⊤ :=
  cutTime_eq_top_iff_forall_riemannianEDist.mpr fun t _ ↦ by simp [riemannianEDist_self]

/-- **The radial geodesic does not minimize past the cut time.** -/
theorem riemannianEDist_riemannianExp_smul_lt_of_cutTime_lt
    (h : cutTime I M p v < ENNReal.ofReal t) :
    riemannianEDist I p (riemannianExp I M p (t • v)) < ‖t • v‖ₑ :=
  (riemannianEDist_riemannianExp_le p (t • v)).lt_of_ne fun heq ↦
    (ofReal_le_cutTime_of_riemannianEDist_eq heq).not_gt h

/-- At a time in the exponential domain, the radial geodesic minimizes up to and including
the cut time. -/
theorem riemannianEDist_riemannianExp_smul_eq_of_le_cutTime (ht : 0 ≤ t)
    (hdom : t • v ∈ expDomain I M p) (h : ENNReal.ofReal t ≤ cutTime I M p v) :
    riemannianEDist I p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [riemannianEDist_self]
  -- The Riemannian distance is the distance of an extended metric structure on `M` with the same
  -- topology, so it is continuous.
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := ∞)
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  have hsmul : Continuous (fun s : ℝ ↦ s • v) := continuous_id.smul continuous_const
  have hexp := continuousAt_riemannianExp hdom
  have hdist : ContinuousAt (fun s : ℝ ↦ riemannianEDist I p (riemannianExp I M p (s • v))) t := by
    simp_rw [← IsRiemannianManifold.out (I := I)]
    exact continuousAt_const.edist (hexp.comp' (f := fun s : ℝ ↦ s • v) hsmul.continuousAt)
  have hnorm : ContinuousAt (fun s : ℝ ↦ ‖s • v‖ₑ) t := hsmul.eNorm.continuousAt
  have : NeBot (𝓝[Ico 0 t] t) := right_nhdsWithin_Ico_neBot ht
  refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[Ico 0 t] t) hdist.continuousWithinAt
    hnorm.continuousWithinAt ?_
  filter_upwards [self_mem_nhdsWithin (s := Ico 0 t) (a := t)] with s hs
  exact riemannianEDist_riemannianExp_smul_eq_of_lt_cutTime hs.1
    (((ENNReal.ofReal_lt_ofReal_iff ht).mpr hs.2).trans_le h)

/-- At a nonnegative time in the exponential domain the radial geodesic minimizes exactly
when that time is at most the cut time. -/
theorem riemannianEDist_riemannianExp_smul_eq_iff_le_cutTime (ht : 0 ≤ t)
    (hdom : t • v ∈ expDomain I M p) :
    riemannianEDist I p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ ↔
      ENNReal.ofReal t ≤ cutTime I M p v :=
  ⟨ofReal_le_cutTime_of_riemannianEDist_eq,
    riemannianEDist_riemannianExp_smul_eq_of_le_cutTime ht hdom⟩

/-- The injectivity radius divided by the speed is a lower bound for the cut time. -/
theorem injectivityRadiusAt_div_enorm_le_cutTime :
    injectivityRadiusAt I M p / ‖v‖ₑ ≤ cutTime I M p v := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  rcases eq_or_ne v 0 with rfl | _hv
  · simp
  refine ENNReal.le_of_forall_nnreal_lt fun c hc ↦ ?_
  have hlt : ‖(c : ℝ) • v‖ₑ < injectivityRadiusAt I M p := by
    rw [eNorm_smul, Real.eNorm_of_nonneg c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact ENNReal.mul_lt_of_lt_div hc
  simpa only [ENNReal.ofReal_coe_nnreal] using ofReal_le_cutTime_of_riemannianEDist_eq
    (riemannianEDist_riemannianExp_eq_enorm_of_enorm_lt_injectivityRadiusAt hlt)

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
      cutTime I M p (NormedSpace.normalize w) = ‖w‖ₑ := by
  constructor
  · rintro ⟨hdom, v, hv, hfin, rfl⟩
    have hT : 0 < (cutTime I M p v).toReal := ENNReal.toReal_pos cutTime_pos.ne' hfin
    have hnorm : ‖(cutTime I M p v).toReal • v‖ = (cutTime I M p v).toReal := by
      rw [norm_smul_of_nonneg hT.le, hv, mul_one]
    refine ⟨hdom, fun h ↦ hT.ne' (by simpa [h] using hnorm.symm), ?_⟩
    rw [NormedSpace.normalize_smul_of_pos hT, NormedSpace.normalize_eq_self_of_norm_eq_one hv,
      ← ofReal_norm, hnorm, ENNReal.ofReal_toReal hfin]
  · rintro ⟨hdom, hw, h⟩
    refine ⟨hdom, NormedSpace.normalize w, NormedSpace.norm_normalize hw, by simp [h], ?_⟩
    rw [h, toReal_eNorm, NormedSpace.norm_smul_normalize]

/-- The zero vector is not in the tangent cut locus. -/
@[simp] theorem zero_notMem_tangentCutLocus (p : M) :
    (0 : TangentSpace I p) ∉ tangentCutLocus I M p :=
  fun h ↦ (mem_tangentCutLocus_iff.mp h).2.1 rfl

/-- The radial geodesic to a vector of the tangent cut locus minimizes. -/
theorem riemannianEDist_riemannianExp_eq_of_mem_tangentCutLocus {w : TangentSpace I p}
    (hw : w ∈ tangentCutLocus I M p) :
    riemannianEDist I p (riemannianExp I M p w) = ‖w‖ₑ := by
  obtain ⟨hdom, v, -, hfin, rfl⟩ := hw
  exact riemannianEDist_riemannianExp_smul_eq_of_le_cutTime ENNReal.toReal_nonneg hdom
    (ENNReal.ofReal_toReal hfin).le

/-- A point is not in its own cut locus. -/
@[simp] theorem self_notMem_cutLocus (p : M) : p ∉ cutLocus I M p := by
  rintro ⟨w, hw, hwp⟩
  have h := riemannianEDist_riemannianExp_eq_of_mem_tangentCutLocus hw
  rw [hwp, riemannianEDist_self] at h
  exact (mem_tangentCutLocus_iff.mp hw).2.1 (eNorm_eq_zero.mp h.symm)

end Intrinsic

section PseudoEMetric

/-! ### Statements for the extended distance of a Riemannian manifold -/

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {p : M} {v : TangentSpace I p} {t : ℝ}

/-- A time up to which the radial geodesic minimizes is at most the cut time. -/
theorem ofReal_le_cutTime_of_edist_eq (h : edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ) :
    ENNReal.ofReal t ≤ cutTime I M p v :=
  ofReal_le_cutTime_of_riemannianEDist_eq (by rwa [← IsRiemannianManifold.out (I := I)])

/-- A bound for all nonnegative minimizing times is a bound for the cut time. -/
theorem cutTime_le_iff_forall_edist {c : ℝ≥0∞} :
    cutTime I M p v ≤ c ↔
      ∀ t : ℝ, 0 ≤ t → edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ →
        ENNReal.ofReal t ≤ c := by
  simp only [cutTime_le_iff_forall_riemannianEDist, IsRiemannianManifold.out (I := I)]

end PseudoEMetric

section EMetric

variable {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [I.Boundaryless] {p : M} {v : TangentSpace I p} {t : ℝ}

/-- The radial geodesic minimizes before the cut time. -/
theorem edist_riemannianExp_smul_eq_of_lt_cutTime (ht : 0 ≤ t)
    (h : ENNReal.ofReal t < cutTime I M p v) :
    edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ :=
  (IsRiemannianManifold.out _ _).trans (riemannianEDist_riemannianExp_smul_eq_of_lt_cutTime ht h)

/-- The cut time is infinite exactly when the radial geodesic minimizes at every nonnegative
time. -/
theorem cutTime_eq_top_iff_forall_edist :
    cutTime I M p v = ⊤ ↔
      ∀ t : ℝ, 0 ≤ t → edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ := by
  simp only [cutTime_eq_top_iff_forall_riemannianEDist, IsRiemannianManifold.out (I := I)]

/-- The radial geodesic does not minimize past the cut time. -/
theorem edist_riemannianExp_smul_lt_of_cutTime_lt (h : cutTime I M p v < ENNReal.ofReal t) :
    edist p (riemannianExp I M p (t • v)) < ‖t • v‖ₑ :=
  (IsRiemannianManifold.out _ _).trans_lt (riemannianEDist_riemannianExp_smul_lt_of_cutTime_lt h)

/-- At a time in the exponential domain, the radial geodesic minimizes up to and including
the cut time. -/
theorem edist_riemannianExp_smul_eq_of_le_cutTime (ht : 0 ≤ t)
    (hdom : t • v ∈ expDomain I M p) (h : ENNReal.ofReal t ≤ cutTime I M p v) :
    edist p (riemannianExp I M p (t • v)) = ‖t • v‖ₑ :=
  (IsRiemannianManifold.out _ _).trans
    (riemannianEDist_riemannianExp_smul_eq_of_le_cutTime ht hdom h)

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

/-- The radial geodesic to a vector of the tangent cut locus minimizes. -/
theorem edist_riemannianExp_eq_of_mem_tangentCutLocus {w : TangentSpace I p}
    (hw : w ∈ tangentCutLocus I M p) : edist p (riemannianExp I M p w) = ‖w‖ₑ :=
  (IsRiemannianManifold.out _ _).trans (riemannianEDist_riemannianExp_eq_of_mem_tangentCutLocus hw)

end EMetric

section PseudoMetric

/-! ### Statements for the distance of a Riemannian manifold -/

variable {M : Type*} [PseudoMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] {p : M} {v : TangentSpace I p} {t : ℝ}

/-- A time up to which the radial geodesic minimizes is at most the cut time. -/
theorem ofReal_le_cutTime_of_dist_eq (h : dist p (riemannianExp I M p (t • v)) = ‖t • v‖) :
    ENNReal.ofReal t ≤ cutTime I M p v :=
  ofReal_le_cutTime_of_edist_eq (edist_eq_eNorm_iff_dist_eq_norm.mpr h)

/-- A bound for all nonnegative minimizing times is a bound for the cut time. -/
theorem cutTime_le_iff_forall_dist {c : ℝ≥0∞} :
    cutTime I M p v ≤ c ↔
      ∀ t : ℝ, 0 ≤ t → dist p (riemannianExp I M p (t • v)) = ‖t • v‖ →
        ENNReal.ofReal t ≤ c := by
  simp only [cutTime_le_iff_forall_edist, edist_eq_eNorm_iff_dist_eq_norm]

end PseudoMetric

section Metric

variable {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [I.Boundaryless] {p : M} {v : TangentSpace I p} {t : ℝ}

/-- The radial geodesic minimizes before the cut time. -/
theorem dist_riemannianExp_smul_eq_of_lt_cutTime (ht : 0 ≤ t)
    (h : ENNReal.ofReal t < cutTime I M p v) :
    dist p (riemannianExp I M p (t • v)) = ‖t • v‖ :=
  edist_eq_eNorm_iff_dist_eq_norm.mp (edist_riemannianExp_smul_eq_of_lt_cutTime ht h)

/-- The cut time is infinite exactly when the radial geodesic minimizes at every nonnegative
time. -/
theorem cutTime_eq_top_iff_forall_dist :
    cutTime I M p v = ⊤ ↔
      ∀ t : ℝ, 0 ≤ t → dist p (riemannianExp I M p (t • v)) = ‖t • v‖ := by
  simp only [cutTime_eq_top_iff_forall_edist, edist_eq_eNorm_iff_dist_eq_norm]

/-- The radial geodesic does not minimize past the cut time. -/
theorem dist_riemannianExp_smul_lt_of_cutTime_lt (h : cutTime I M p v < ENNReal.ofReal t) :
    dist p (riemannianExp I M p (t • v)) < ‖t • v‖ := by
  have h' := edist_riemannianExp_smul_lt_of_cutTime_lt h
  rwa [edist_dist, ← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg] at h'

/-- The radial geodesic minimizes up to and including the cut time in the exponential domain. -/
theorem dist_riemannianExp_smul_eq_of_le_cutTime (ht : 0 ≤ t)
    (hdom : t • v ∈ expDomain I M p) (h : ENNReal.ofReal t ≤ cutTime I M p v) :
    dist p (riemannianExp I M p (t • v)) = ‖t • v‖ :=
  edist_eq_eNorm_iff_dist_eq_norm.mp (edist_riemannianExp_smul_eq_of_le_cutTime ht hdom h)

/-- In the exponential domain the radial geodesic minimizes at a nonnegative time exactly when
that time is at most the cut time. -/
theorem dist_riemannianExp_smul_eq_iff_le_cutTime (ht : 0 ≤ t)
    (hdom : t • v ∈ expDomain I M p) :
    dist p (riemannianExp I M p (t • v)) = ‖t • v‖ ↔ ENNReal.ofReal t ≤ cutTime I M p v :=
  edist_eq_eNorm_iff_dist_eq_norm.symm.trans (edist_riemannianExp_smul_eq_iff_le_cutTime ht hdom)

/-- On a complete manifold the radial geodesic minimizes at a nonnegative time exactly when
that time is at most the cut time. -/
theorem dist_riemannianExp_smul_eq_iff_le_cutTime_of_completeSpace [CompleteSpace M] (ht : 0 ≤ t) :
    dist p (riemannianExp I M p (t • v)) = ‖t • v‖ ↔ ENNReal.ofReal t ≤ cutTime I M p v :=
  edist_eq_eNorm_iff_dist_eq_norm.symm.trans
    (edist_riemannianExp_smul_eq_iff_le_cutTime_of_completeSpace ht)

/-- The radial geodesic to a vector of the tangent cut locus minimizes. -/
theorem dist_riemannianExp_eq_of_mem_tangentCutLocus {w : TangentSpace I p}
    (hw : w ∈ tangentCutLocus I M p) : dist p (riemannianExp I M p w) = ‖w‖ :=
  edist_eq_eNorm_iff_dist_eq_norm.mp (edist_riemannianExp_eq_of_mem_tangentCutLocus hw)

end Metric

end TauCeti.Manifold
