/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain
public import TauCeti.Analysis.Normed.Module.Ball.InnerRadius
import TauCeti.Analysis.Normed.Module.Ball.ImageContainment
import TauCeti.Topology.Homeomorph.CompactQuotient

/-!
# The inner radius and the image of a ball

Let `k : E → F` be continuous and injective on the closed ball of radius `a ≥ 0`, with `k 0 = 0`,
between real normed spaces of the same finite dimension. By invariance of domain the image of the
ball contains the centred closed ball whose radius is `TauCeti.innerRadius k a`, which is the
largest such ball when `E` is nontrivial, and the inner radius increases strictly with `a`.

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
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {k : E → F}

/-- A continuous injection of the closed ball of radius `a ≥ 0` fixing `0` covers the closed ball
whose radius is its inner radius. -/
theorem closedBall_innerRadius_subset (hEF : finrank ℝ E = finrank ℝ F) {a : ℝ} (ha : 0 ≤ a)
    (hk : ContinuousOn k (closedBall 0 a)) (hi : InjOn k (closedBall 0 a)) (h0 : k 0 = 0) :
    closedBall 0 (innerRadius k a) ⊆ k '' closedBall 0 a := by
  have hzero : closedBall (0 : F) 0 ⊆ k '' closedBall 0 a := by
    rw [closedBall_zero, singleton_subset_iff]
    exact ⟨0, mem_closedBall_self ha, h0⟩
  cases subsingleton_or_nontrivial E
  · rwa [innerRadius_of_subsingleton]
  rcases ha.lt_or_eq with ha' | rfl
  swap
  · rwa [innerRadius_zero h0]
  have hm : 0 < innerRadius k a := innerRadius_pos_of_injOn ha' hk hi h0
  have hcl : IsClosed (k '' closedBall 0 a) :=
    ((isCompact_closedBall _ _).image_of_continuousOn hk).isClosed
  have hball : ball 0 (innerRadius k a) ⊆ k '' ball 0 a :=
    ball_subset_image_ball
      (isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := F)
        (hk.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall) hEF) hcl
      ⟨0, mem_ball_self hm, 0, mem_ball_self ha', h0⟩ fun z hz hkz =>
        (mem_ball_zero_iff.mp hkz).not_ge (innerRadius_le (mem_sphere_zero_iff_norm.mp hz))
  rw [← closure_ball _ hm.ne']
  exact closure_minimal (hball.trans (image_mono ball_subset_closedBall)) hcl

/-- For a continuous injection of the closed ball of radius `a ≥ 0` fixing `0`, on a nontrivial
space, the inner radius is the radius of the largest centred closed ball inside the image. -/
theorem closedBall_subset_image_iff_le_innerRadius [Nontrivial E]
    (hEF : finrank ℝ E = finrank ℝ F) {a r : ℝ} (ha : 0 ≤ a)
    (hk : ContinuousOn k (closedBall 0 a)) (hi : InjOn k (closedBall 0 a)) (h0 : k 0 = 0) :
    closedBall 0 r ⊆ k '' closedBall 0 a ↔ r ≤ innerRadius k a := by
  rcases lt_or_ge r 0 with hr | _
  · exact ⟨fun _ => hr.le.trans (innerRadius_nonneg _ _),
      fun _ => by rw [closedBall_eq_empty.mpr hr]; exact empty_subset _⟩
  refine ⟨fun h => ?_, fun h => (closedBall_subset_closedBall h).trans
    (closedBall_innerRadius_subset hEF ha hk hi h0)⟩
  by_contra! hlt
  obtain ⟨x, hx, hkx⟩ := exists_innerRadius_eq ha (hk.mono sphere_subset_closedBall)
  have hxa : x ∈ closedBall (0 : E) a := mem_closedBall_zero_iff.mpr hx.le
  let e := (isCompact_closedBall (0 : E) a).imageHomeomorph hk hi
  have hint : (e ⟨x, hxa⟩ : F) ∈ interior (k '' closedBall 0 a) := by
    rw [IsCompact.imageHomeomorph_apply]
    exact interior_maximal (ball_subset_closedBall.trans h) isOpen_ball
      (mem_ball_zero_iff.mpr (hkx.trans_lt hlt))
  rw [e.coe_apply_mem_interior_iff (E := E) (F := F) hEF, interior_closedBall',
    mem_ball_zero_iff] at hint
  exact hint.ne hx

/-- The inner radius of an injective map fixing `0` increases strictly with the radius. -/
theorem innerRadius_lt_of_lt [Nontrivial E] (hEF : finrank ℝ E = finrank ℝ F) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hk : ContinuousOn k (closedBall 0 b))
    (hi : InjOn k (closedBall 0 b)) (h0 : k 0 = 0) : innerRadius k a < innerRadius k b := by
  have hsa : closedBall (0 : E) a ⊆ closedBall 0 b := closedBall_subset_closedBall hab.le
  have hsub : closedBall 0 (innerRadius k a) ⊆ k '' ball 0 b :=
    (closedBall_innerRadius_subset hEF ha (hk.mono hsa) (hi.mono hsa) h0).trans
      (image_mono (closedBall_subset_ball hab))
  have hopen : IsOpen (k '' ball 0 b) :=
    isOpen_ball.image_of_continuousOn_of_injOn (E := E) (F := F)
      (hk.mono ball_subset_closedBall) (hi.mono ball_subset_closedBall) hEF
  obtain ⟨δ, hδ, h⟩ :=
    (isCompact_closedBall (0 : F) (innerRadius k a)).exists_cthickening_subset_open hopen hsub
  rw [cthickening_closedBall hδ.le (innerRadius_nonneg _ _)] at h
  have := (closedBall_subset_image_iff_le_innerRadius hEF (ha.trans hab.le) hk hi h0).mp
    (h.trans (image_mono ball_subset_closedBall))
  linarith

end TauCeti
