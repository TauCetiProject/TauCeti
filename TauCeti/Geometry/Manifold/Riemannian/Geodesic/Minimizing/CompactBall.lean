/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Completeness
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
public import TauCeti.Geometry.Manifold.Riemannian.LengthSpace
public import TauCeti.Topology.MetricSpace.Length.CompactBall

/-!
# Unit-speed minimizing segments in compact intrinsic balls

Every point in a compact closed intrinsic ball distinct from its centre can be joined to the
centre by a unit-speed minimizing radial geodesic. The geodesic is defined on an open interval
containing the closed parameter segment, and every subsegment realizes the Riemannian distance.

## References

* M. P. do Carmo, *Riemannian Geometry*, Chapter 7, Section 2.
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

/-- A compact intrinsic closed ball supplies a unit initial velocity whose actual maximal
geodesic minimizes between every pair of times up to the chosen endpoint. -/
theorem exists_unit_maximalGeodesic_minimizing_of_isCompact_closedBall
    (hK : IsCompact (closedBall p R)) (hpos : 0 < dist p q) (hq : dist p q ≤ R) :
    ∃ u : TangentSpace I p, ‖u‖ = 1 ∧
      Icc (0 : ℝ) (dist p q) ⊆ geodesicInterval I M p u ∧
      maximalGeodesic I M p u (dist p q) = q ∧
      ∀ s ∈ Icc (0 : ℝ) (dist p q), ∀ t ∈ Icc (0 : ℝ) (dist p q),
        dist (maximalGeodesic I M p u s) (maximalGeodesic I M p u t) = |s - t| := by
  have : IsLengthSpace M := isLengthSpace I
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨δ, hδ, hKδ⟩ := IsLengthSpace.exists_isCompact_closedBall_add hK
  have hqδ : dist p q < R + δ := hq.trans_lt (lt_add_of_pos_right _ hδ)
  have hExp := closedBall_subset_expDomain_of_isCompact_closedBall (I := I) hKδ
  obtain ⟨v, hvq, hv⟩ := exists_riemannianExp_eq_and_norm_eq_dist_of_ball_subset_expDomain
    (I := I) (ball_subset_closedBall.trans hExp) hqδ
  have hvne : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact hpos.ne')
  let u := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hvne
  have hscale : dist p q • u = v := by
    dsimp [u]
    rw [← hv]
    exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hvne) v
  have hmin : dist p (riemannianExp I M p (dist p q • u)) = ‖dist p q • u‖ := by
    rw [hscale, hvq, hv]
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · intro t ht
    apply mem_geodesicInterval_iff_smul_mem_expDomain.mpr
    apply hExp
    rw [mem_closedBall, dist_zero_right, norm_smul, hu, mul_one, Real.norm_of_nonneg ht.1]
    exact ht.2.trans hqδ.le
  · rw [← riemannianExp_smul, hscale, hvq]
  · intro s hs t ht
    simpa only [riemannianExp_smul, hu, mul_one] using
      dist_riemannianExp_smul_riemannianExp_smul_of_mem_Icc hmin hs ht

/-- Points in a compact intrinsic closed ball, distinct from its centre, can be joined to it by a
unit-speed minimizing geodesic on an open interval containing the entire closed segment. -/
theorem exists_isGeodesicCurveOn_Ioo_minimizing_of_isCompact_closedBall
    (hK : IsCompact (closedBall p R)) (hpos : 0 < dist p q) (hq : dist p q ≤ R) :
    ∃ (γ : ℝ → M) (a b : ℝ), Icc (0 : ℝ) (dist p q) ⊆ Ioo a b ∧
      IsGeodesicCurveOn I γ (Ioo a b) ∧ γ 0 = p ∧ γ (dist p q) = q ∧
      (∀ t ∈ Icc (0 : ℝ) (dist p q), ‖curveVelocity I γ t‖ = 1) ∧
      ∀ s ∈ Icc (0 : ℝ) (dist p q), ∀ t ∈ Icc (0 : ℝ) (dist p q),
        dist (γ s) (γ t) = |s - t| := by
  obtain ⟨u, hu, hJ, hq', hd⟩ :=
    exists_unit_maximalGeodesic_minimizing_of_isCompact_closedBall (I := I) hK hpos hq
  obtain ⟨a₀, b₀, h₀, hsub₀⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_geodesicInterval.mem_nhds (hJ (left_mem_Icc.mpr hpos.le)))
  obtain ⟨a₁, b₁, h₁, hsub₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (isOpen_geodesicInterval.mem_nhds (hJ (right_mem_Icc.mpr hpos.le)))
  let a := a₀ / 2
  let b := (dist p q + b₁) / 2
  have ha : a < 0 := by dsimp [a]; linarith [h₀.1]
  have hb : dist p q < b := by dsimp [b]; linarith [h₁.2]
  have haJ : a ∈ geodesicInterval I M p u := hsub₀ ⟨by dsimp [a]; linarith [h₀.1],
    by linarith [h₀.2]⟩
  have hbJ : b ∈ geodesicInterval I M p u := hsub₁ ⟨by linarith [h₁.1],
    by dsimp [b]; linarith [h₁.2]⟩
  refine ⟨maximalGeodesic I M p u, a, b, ?_, ?_, maximalGeodesic_zero p u, hq', ?_, hd⟩
  · intro t ht
    exact ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  · exact (isGeodesicCurveOnFrom_maximalGeodesic p u).isGeodesicCurveOn.mono
      isOpen_Ioo.uniqueDiffOn
      (fun t ht ↦ ordConnected_geodesicInterval.out haJ hbJ (Ioo_subset_Icc_self ht))
  · intro t ht
    exact (norm_curveVelocity_maximalGeodesic (hJ ht)).trans hu

end TauCeti.Manifold
