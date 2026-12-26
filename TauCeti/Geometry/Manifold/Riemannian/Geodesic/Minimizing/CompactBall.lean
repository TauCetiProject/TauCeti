/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
public import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
public import TauCeti.Topology.MetricSpace.Length.CompactBall
import Mathlib.Analysis.Normed.Module.Normalize
import TauCeti.Topology.Order.Interval.Basic

/-!
# Unit-speed minimizing segments in compact intrinsic balls

Every point in a compact closed intrinsic ball distinct from its centre can be joined to the
centre by a unit-speed minimizing radial geodesic. The geodesic is defined on an open interval
containing `[0, dist p q]`, with unit speed on that open interval. Every subsegment of
`[0, dist p q]` realizes the Riemannian distance, expressed by an isometry on the closed segment.
The open extension allows use of the geodesic velocity at both endpoints.

The construction is also available when a tangent ball lies in the exponential domain.
A compact closed intrinsic ball of radius `R` supplies such a tangent ball, of radius strictly
larger than `R`.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 7, Section 2.
* Adapted from O. Chodosh's compact-ball geodesic step in ColdingMinicozziTheory
  at commit `5ec8c0518b97`.
  https://github.com/riccardobrasca/ColdingMinicozziTheory/commit/5ec8c0518b97
-/

public noncomputable section

open Bundle Filter Manifold Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]
  {p q : M} {R : ℝ}

/-- A tangent ball in the exponential domain supplies a unit initial velocity whose maximal
geodesic restricts to an isometry on the closed segment from time zero to the chosen endpoint. -/
theorem exists_norm_eq_one_isometry_domRestrict_Icc_maximalGeodesic_of_ball_subset_expDomain
    (hExp : ball (0 : TangentSpace I p) R ⊆ expDomain I M p)
    (hpos : 0 < dist p q) (hq : dist p q < R) :
    ∃ u : TangentSpace I p, ‖u‖ = 1 ∧
      Icc (0 : ℝ) (dist p q) ⊆ geodesicInterval I M p u ∧
      maximalGeodesic I M p u (dist p q) = q ∧
      Isometry ((Icc (0 : ℝ) (dist p q)).domRestrict (maximalGeodesic I M p u)) := by
  obtain ⟨v, hvq, hv⟩ := exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain
    (I := I) hExp hq
  have hvne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact hpos.ne')
  let u := NormedSpace.normalize v
  have hu : ‖u‖ = 1 := NormedSpace.norm_normalize hvne
  have hscale : dist p q • u = v := by
    rw [← hv]
    exact NormedSpace.norm_smul_normalize v
  have hmin : dist p (riemannianExp I M p (dist p q • u)) = ‖dist p q • u‖ := by
    rw [hscale, hvq, hv]
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · exact ordConnected_geodesicInterval.out zero_mem_geodesicInterval
      (mem_geodesicInterval_iff_smul_mem_expDomain.mpr (mem_expDomain_of_norm_le_dist hmin.ge))
  · rw [← riemannianExp_smul, hscale, hvq]
  · apply Isometry.of_dist_eq
    intro s t
    simpa only [domRestrict_apply, Subtype.dist_eq, Real.dist_eq, riemannianExp_smul,
      hu, mul_one] using
      dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin s.property t.property

/-- A tangent ball in the exponential domain supplies a geodesic on an open interval containing
`[0, dist p q]`. It has unit speed on the open interval and restricts to an isometry on the closed
segment. -/
theorem exists_isGeodesicCurveOn_Ioo_isometry_domRestrict_Icc_of_ball_subset_expDomain
    (hExp : ball (0 : TangentSpace I p) R ⊆ expDomain I M p)
    (hpos : 0 < dist p q) (hq : dist p q < R) :
    ∃ (γ : ℝ → M) (a b : ℝ), Icc (0 : ℝ) (dist p q) ⊆ Ioo a b ∧
      IsGeodesicCurveOn I γ (Ioo a b) ∧ γ 0 = p ∧ γ (dist p q) = q ∧
      (∀ t ∈ Ioo a b, ‖curveVelocity I γ t‖ = 1) ∧
      Isometry ((Icc (0 : ℝ) (dist p q)).domRestrict γ) := by
  obtain ⟨u, hu, hJ, hq', hd⟩ :=
    exists_norm_eq_one_isometry_domRestrict_Icc_maximalGeodesic_of_ball_subset_expDomain
      (I := I) hExp hpos hq
  rw [← uIcc_of_le hpos.le] at hJ
  obtain ⟨a, b, hab, hsub⟩ := isOpen_geodesicInterval.exists_Ioo_subset_of_uIcc_subset hJ
  rw [uIcc_of_le hpos.le] at hab
  refine ⟨maximalGeodesic I M p u, a, b, hab, ?_, maximalGeodesic_zero p u, hq', ?_, hd⟩
  · exact (isGeodesicCurveOnFrom_maximalGeodesic p u).isGeodesicCurveOn.mono
      isOpen_Ioo.uniqueDiffOn hsub
  · intro t ht
    exact (norm_curveVelocity_maximalGeodesic (hsub ht)).trans hu

/-- If the closed intrinsic ball of radius `R` about `p` is compact, the exponential map at `p` is
defined on an open tangent ball of radius strictly larger than `R`. -/
theorem exists_gt_ball_subset_expDomain_of_isCompact_closedBall
    (hK : IsCompact (closedBall p R)) :
    ∃ R' > R, ball (0 : TangentSpace I p) R' ⊆ expDomain I M p := by
  have : IsLengthSpace M := isLengthSpace I
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨δ, hδ, hKδ⟩ := IsLengthSpace.exists_isCompact_closedBall_add hK
  exact ⟨R + δ, lt_add_of_pos_right R hδ, ball_subset_closedBall.trans
    (closedBall_subset_expDomain_of_isCompact_closedBall hKδ)⟩

/-- A compact intrinsic closed ball supplies a unit initial velocity whose maximal geodesic
restricts to an isometry on the closed segment from time zero to the chosen endpoint. -/
theorem exists_norm_eq_one_isometry_domRestrict_Icc_maximalGeodesic_of_isCompact_closedBall
    (hK : IsCompact (closedBall p R)) (hpos : 0 < dist p q) (hq : dist p q ≤ R) :
    ∃ u : TangentSpace I p, ‖u‖ = 1 ∧
      Icc (0 : ℝ) (dist p q) ⊆ geodesicInterval I M p u ∧
      maximalGeodesic I M p u (dist p q) = q ∧
      Isometry ((Icc (0 : ℝ) (dist p q)).domRestrict (maximalGeodesic I M p u)) := by
  obtain ⟨R', hR', hExp⟩ := exists_gt_ball_subset_expDomain_of_isCompact_closedBall (I := I) hK
  exact exists_norm_eq_one_isometry_domRestrict_Icc_maximalGeodesic_of_ball_subset_expDomain
    hExp hpos (hq.trans_lt hR')

/-- Points in a compact intrinsic closed ball, distinct from its centre, can be joined to it by a
geodesic on an open interval containing `[0, dist p q]`. It has unit speed on the open interval
and restricts to an isometry on the closed segment. -/
theorem exists_isGeodesicCurveOn_Ioo_isometry_domRestrict_Icc_of_isCompact_closedBall
    (hK : IsCompact (closedBall p R)) (hpos : 0 < dist p q) (hq : dist p q ≤ R) :
    ∃ (γ : ℝ → M) (a b : ℝ), Icc (0 : ℝ) (dist p q) ⊆ Ioo a b ∧
      IsGeodesicCurveOn I γ (Ioo a b) ∧ γ 0 = p ∧ γ (dist p q) = q ∧
      (∀ t ∈ Ioo a b, ‖curveVelocity I γ t‖ = 1) ∧
      Isometry ((Icc (0 : ℝ) (dist p q)).domRestrict γ) := by
  obtain ⟨R', hR', hExp⟩ := exists_gt_ball_subset_expDomain_of_isCompact_closedBall (I := I) hK
  exact exists_isGeodesicCurveOn_Ioo_isometry_domRestrict_Icc_of_ball_subset_expDomain
    hExp hpos (hq.trans_lt hR')

/-- Two distinct points in an intrinsic ball are joined by a geodesic staying in that ball
if the first point's distance to the center plus the distance between the points is less than
the radius, and the closed ball is compact. -/
theorem exists_isGeodesicCurveOn_mapsTo_ball {x y : M}
    (hK : IsCompact (closedBall p R)) (hne : x ≠ y) (hsmall : dist p x + dist x y < R) :
    ∃ γ : ℝ → M, IsGeodesicCurveOn I γ (Icc 0 (dist x y)) ∧ γ 0 = x ∧ γ (dist x y) = y ∧
      MapsTo γ (Icc 0 (dist x y)) (ball p R) := by
  have hKx : IsCompact (closedBall x (dist x y)) :=
    hK.of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall' (by linarith [dist_comm x p]))
  have hpos := dist_pos.mpr hne
  obtain ⟨γ, a, b, hsub, hγ, h₀, h₁, _, hiso⟩ :=
    exists_isGeodesicCurveOn_Ioo_isometry_domRestrict_Icc_of_isCompact_closedBall
      (I := I) hKx hpos le_rfl
  refine ⟨γ, hγ.mono (uniqueDiffOn_Icc hpos) hsub, h₀, h₁, fun t ht ↦ ?_⟩
  have ht0 : (0 : ℝ) ∈ Icc 0 (dist x y) := ⟨le_rfl, hpos.le⟩
  have hdist : dist (γ t) (γ 0) = t := by
    calc
      dist (γ t) (γ 0) = dist (⟨t, ht⟩ : Icc 0 (dist x y)) ⟨0, ht0⟩ :=
        hiso.dist_eq ⟨t, ht⟩ ⟨0, ht0⟩
      _ = t := by rw [Subtype.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  rw [h₀] at hdist
  exact mem_ball.mpr <| (dist_triangle (γ t) x p).trans_lt <| by
    rw [hdist, dist_comm x p]
    linarith [ht.2]

end TauCeti.Manifold
