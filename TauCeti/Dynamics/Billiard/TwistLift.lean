/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ClosedCylinder
public import TauCeti.Dynamics.Billiard.Smooth
public import TauCeti.Dynamics.TwistMap.OpenStrip.Basic
public import TauCeti.Dynamics.TwistMap.TwistLift
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Dynamics.TwistMap.OpenStrip.OfClosed
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset

/-!
# The billiard map in the coordinates `(s, v)` is a negative twist map

Let `χ` be an arclength parametrization of the boundary of a strictly convex billiard table
(`TauCeti.StrictConvexBilliardTable`), with period `L`, and let
`B' = χ.closedNextCollisionHomeomorph` be its next-collision map extended to the closed strip
`ℝ × [-1, 1]` in the coordinates `(s, v)`, `v` the tangential component of the outgoing velocity.
The exit parameter `t(s, v)` decreases strictly in `v`
(`TauCeti.StrictConvexBilliardTable.strictAntiOn_closedNextParam`), so `B'` is a *negative* twist
lift: its inverse is a positive twist lift in the sense of `TauCeti.IsTwistLift`
(`TauCeti.StrictConvexBilliardTable.isTwistLift_closedNextCollisionHomeomorph_symm`).

For a `C²` table the next-collision map `B` is a `C¹` diffeomorphism of the open strip
`ℝ × (-1, 1)`, and its inverse is a monotone twist map in the sense of `TauCeti.IsMonotoneTwistMap`
(`TauCeti.StrictConvexBilliardTable.isMonotoneTwistMap_nextCollisionPartialDiffeomorph_symm`).

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Sections 9.2 and 9.3.
-/

public section

open Function Set Module
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fact (finrank ℝ E = 2)]

namespace StrictConvexBilliardTable

variable {o : Orientation ℝ E (Fin 2)} (χ : StrictConvexBilliardTable o)

/-- On every vertical of the closed strip, the extended exit parameter is strictly decreasing in
the tangential component `v`. -/
theorem strictAnti_closedNextCollisionHomeomorph_fst (s : ℝ) :
    StrictAnti fun v : Icc (-1 : ℝ) 1 => (χ.closedNextCollisionHomeomorph (s, v)).1 :=
  fun v w hvw => by
    simpa using χ.strictAntiOn_closedNextParam s v.property w.property hvw

/-- **The billiard map is a negative twist map in the coordinates `(s, v)`.** The extended
next-collision map `B'` of the closed strip `ℝ × [-1, 1]` commutes with the deck translation,
preserves both boundary lines and has strictly decreasing exit parameter on every vertical, so its
inverse is a positive twist lift with period `L` (`TauCeti.isTwistLift_symm_iff`). -/
theorem isTwistLift_closedNextCollisionHomeomorph_symm :
    IsTwistLift χ.period χ.closedNextCollisionHomeomorph.symm := by
  refine (isTwistLift_symm_iff χ.period_pos.ne').2 ⟨fun p => ?_, fun p hp => ?_, fun p hp => ?_,
    χ.strictAnti_closedNextCollisionHomeomorph_fst⟩
  · ext <;> simp
  · simp [hp]
  · simp [hp]

variable {n : ℕ∞ω}

/-- **The billiard map is a negative twist map of the open strip.** The inverse of the
next-collision map of the open strip `ℝ × (-1, 1)`, as the open partial homeomorphism underlying
`TauCeti.StrictConvexBilliardTable.nextCollisionPartialDiffeomorph`, is a positive twist lift with
period `L`. -/
theorem isOpenStripTwistLift_nextCollisionPartialDiffeomorph_symm (hχ : ContDiff ℝ (n + 1) χ) :
    IsOpenStripTwistLift χ.period (Ioo (-1) 1)
      (χ.nextCollisionPartialDiffeomorph hχ).toOpenPartialHomeomorph.symm :=
  χ.isTwistLift_closedNextCollisionHomeomorph_symm.isOpenStripTwistLift χ.period_pos (by norm_num)
    (χ.nextCollisionPartialDiffeomorph_target hχ) (χ.nextCollisionPartialDiffeomorph_source hχ)
    fun x y hy ↦ by
      have hy' : -(y : ℝ) ∈ Ioo (-1) 1 := ⟨neg_lt_neg hy.2, neg_lt.1 hy.1⟩
      simp only [coe_closedNextCollisionHomeomorph_symm, closedNextCollisionEquiv_symm_apply,
        χ.closedNextParam_of_mem_Ioo hy', χ.closedNextTangential_of_mem_Ioo hy',
        PartialDiffeomorph.coe_toOpenPartialHomeomorph_symm,
        PartialDiffeomorph.symm_toPartialEquiv, nextCollisionPartialDiffeomorph_symm_apply]

/-- **The billiard map of a `C²` table is a negative monotone twist map.** The inverse of the
next-collision map of the open strip `ℝ × (-1, 1)` is a monotone twist map with period `L`: a `C¹`
diffeomorphism of the strip whose first coordinate has a positive derivative along the verticals. -/
theorem isMonotoneTwistMap_nextCollisionPartialDiffeomorph_symm (hn : 1 ≤ n)
    (hχ : ContDiff ℝ (n + 1) χ) :
    IsMonotoneTwistMap χ.period (Ioo (-1) 1)
      (χ.nextCollisionPartialDiffeomorph hχ).toOpenPartialHomeomorph.symm := by
  have hF := χ.isOpenStripTwistLift_nextCollisionPartialDiffeomorph_symm hχ
  have hC : ContDiffOn ℝ 1 (χ.nextCollisionPartialDiffeomorph hχ).toOpenPartialHomeomorph.symm
      (univ ×ˢ Ioo (-1) 1) := by
    have h := (contMDiffOn_iff_contDiffOn.1
      (χ.nextCollisionPartialDiffeomorph hχ).contMDiffOn_invFun).of_le hn
    rwa [χ.nextCollisionPartialDiffeomorph_target hχ] at h
  refine ⟨hF, hC, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.symm_symm, PartialDiffeomorph.toFun'_toOpenPartialHomeomorph,
      coe_nextCollisionPartialDiffeomorph]
    exact (χ.contDiffOn_nextCollision hχ).of_le hn
  · rintro ⟨x, y⟩ hp
    have hy : -y ∈ Ioo (-1 : ℝ) 1 := ⟨neg_lt_neg hp.2.2, neg_lt.1 hp.2.1⟩
    -- The first coordinate of the inverse is `t(x, -y) - L`.
    have h : HasDerivAt
        (fun u ↦ ((χ.nextCollisionPartialDiffeomorph hχ).toOpenPartialHomeomorph.symm (x, u)).1)
        (-deriv (χ.nextParam x) (-y)) y := by
      simpa [comp_def] using ((χ.hasDerivAt_nextParam (s := x)
        hy).differentiableAt.hasDerivAt.comp y (hasDerivAt_neg y)).sub_const χ.period
    rw [(hasDerivAt_fst_slice_right ((hC.differentiableOn one_ne_zero).differentiableAt
      (hF.isOpen_strip.mem_nhds hp))).unique h]
    exact neg_pos.2 (χ.deriv_nextParam_neg hy)

end StrictConvexBilliardTable

end TauCeti
