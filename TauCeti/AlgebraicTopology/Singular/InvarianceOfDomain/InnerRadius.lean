/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Analysis.Normed.Module.Ball.InnerRadius
import TauCeti.Analysis.Normed.Module.Ball.ImageContainment
import TauCeti.Topology.MetricSpace.SeparatedBalls
import TauCeti.Topology.Homeomorph.CompactQuotient

/-!
# The inner radius and the image of a ball

Let `k : E → F` be continuous on the closed ball of radius `a` and injective on the open ball,
between real normed spaces of the same finite dimension, and let the image of the closed ball
contain `0`. By invariance of domain the image contains the centred closed ball of radius
`TauCeti.innerRadius k a`. When `E` is nontrivial and `k` is injective on the closed ball this is
the largest such ball, and the inner radius increases strictly from `a` to a larger radius `b` if
`k` is continuous and injective on the closed ball of radius `b`.

## Main results

* `TauCeti.closedBall_innerRadius_subset`: the image covers the ball of radius `innerRadius k a`.
* `TauCeti.closedBall_subset_image_iff_le_innerRadius`: it is the largest such radius.
* `TauCeti.innerRadius_lt_of_lt`: strict monotonicity in the radius.

## References

* J. M. Kister, *Microbundles are fibre bundles*, Ann. of Math. 80 (1964), 190–199.
* Ported from `Novikov/Microbundle/Kister.lean` of
  <https://github.com/FireflySentinel/novikov-conjecture> at commit `e7d14b0`, by Alex Gu,
  and generalised to maps between real normed spaces of the same finite dimension.
-/

public section

open Set Metric Module

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {k : E → F}

/-- Let `k` be a map between real normed spaces of the same finite dimension, continuous on the
closed ball of radius `a` and injective on the open ball. If the image of the closed ball contains
`0`, it covers the closed ball whose radius is the inner radius of `k`. -/
theorem closedBall_innerRadius_subset (hEF : finrank ℝ E = finrank ℝ F) {a : ℝ}
    (hk : ContinuousOn k (closedBall 0 a)) (hi : InjOn k (ball 0 a))
    (h0 : (0 : F) ∈ k '' closedBall 0 a) :
    closedBall 0 (innerRadius k a) ⊆ k '' closedBall 0 a := by
  rcases (innerRadius_nonneg k a).eq_or_lt with hm | hm
  · rwa [← hm, closedBall_zero, singleton_subset_iff]
  cases subsingleton_or_nontrivial E
  · rw [innerRadius_of_subsingleton] at hm
    exact absurd hm (lt_irrefl _)
  have : FiniteDimensional ℝ F := .of_finrank_pos (hEF ▸ finrank_pos)
  obtain ⟨z, hz, hkz⟩ := h0
  have hz' : z ∈ ball (0 : E) a := by
    refine mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).lt_of_ne fun h => ?_)
    exact (hm.trans_le (innerRadius_le h)).ne' (by rw [hkz, norm_zero])
  have hcl : IsClosed (k '' closedBall 0 a) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hk).isClosed
  have hopen : IsOpen (k '' ball 0 a) :=
    isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := F)
      (hk.mono ball_subset_closedBall) hi hEF
  have hball : ball 0 (innerRadius k a) ⊆ k '' ball 0 a :=
    hopen.ball_subset_image_ball hcl ⟨0, mem_ball_self hm, z, hz', hkz⟩ fun y hy hky =>
      (mem_ball_zero_iff.mp hky).not_ge (innerRadius_le (mem_sphere_zero_iff_norm.mp hy))
  rw [← closure_ball _ hm.ne']
  exact closure_minimal (hball.trans (image_mono ball_subset_closedBall)) hcl

/-- For a continuous injection of the closed ball of radius `a` whose image contains `0`, between
real normed spaces of the same finite dimension, the source nontrivial, the inner radius is the
radius of the largest centred closed ball inside the image. -/
theorem closedBall_subset_image_iff_le_innerRadius [Nontrivial E]
    (hEF : finrank ℝ E = finrank ℝ F) {a r : ℝ}
    (hk : ContinuousOn k (closedBall 0 a)) (hi : InjOn k (closedBall 0 a))
    (h0 : (0 : F) ∈ k '' closedBall 0 a) :
    closedBall 0 r ⊆ k '' closedBall 0 a ↔ r ≤ innerRadius k a := by
  have : FiniteDimensional ℝ F := .of_finrank_pos (hEF ▸ finrank_pos)
  have ha : 0 ≤ a := by
    obtain ⟨z, hz, -⟩ := h0
    exact (norm_nonneg z).trans (mem_closedBall_zero_iff.mp hz)
  refine ⟨fun h => ?_, fun h => (closedBall_subset_closedBall h).trans
    (closedBall_innerRadius_subset hEF hk (hi.mono ball_subset_closedBall) h0)⟩
  by_contra! hlt
  obtain ⟨x, hx, hkx⟩ := exists_innerRadius_eq ha
    ((isCompact_sphere _ _).image_of_continuousOn (hk.mono sphere_subset_closedBall))
  have hxa : x ∈ closedBall (0 : E) a := mem_closedBall_zero_iff.mpr hx.le
  let e := (isCompact_closedBall (0 : E) a).imageHomeomorph hk hi
  have hint : (e ⟨x, hxa⟩ : F) ∈ interior (k '' closedBall 0 a) := by
    rw [IsCompact.imageHomeomorph_apply]
    exact interior_maximal (ball_subset_closedBall.trans h) isOpen_ball
      (mem_ball_zero_iff.mpr (hkx.trans_lt hlt))
  rw [e.coe_apply_mem_interior_iff (E := E) (F := F) hEF, interior_closedBall',
    mem_ball_zero_iff] at hint
  exact hint.ne hx

/-- For a map between real normed spaces of the same finite dimension, the source nontrivial, the
inner radius increases strictly from radius `a` to a larger radius `b`, if the map is continuous and
injective on the closed ball of radius `b` and its image of the closed ball of radius `a` contains
`0`. -/
theorem innerRadius_lt_of_lt [Nontrivial E] (hEF : finrank ℝ E = finrank ℝ F) {a b : ℝ}
    (hab : a < b) (hk : ContinuousOn k (closedBall 0 b))
    (hi : InjOn k (closedBall 0 b)) (h0 : (0 : F) ∈ k '' closedBall 0 a) :
    innerRadius k a < innerRadius k b := by
  have : FiniteDimensional ℝ F := .of_finrank_pos (hEF ▸ finrank_pos)
  have hsa : closedBall (0 : E) a ⊆ closedBall 0 b := closedBall_subset_closedBall hab.le
  have hsub : closedBall 0 (innerRadius k a) ⊆ k '' ball 0 b :=
    (closedBall_innerRadius_subset hEF (hk.mono hsa) (hi.mono (ball_subset_closedBall.trans hsa))
      h0).trans (image_mono (closedBall_subset_ball hab))
  have hopen : IsOpen (k '' ball 0 b) :=
    isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := F)
      (hk.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall) hEF
  obtain ⟨r, hr, h⟩ := hopen.exists_gt_closedBall_subset hsub
  exact hr.trans_le ((closedBall_subset_image_iff_le_innerRadius hEF hk hi
    (image_mono hsa h0)).mp (h.trans (image_mono ball_subset_closedBall)))

end TauCeti
