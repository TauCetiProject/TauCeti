/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ClosedCylinder
public import TauCeti.Dynamics.TwistMap.TwistLift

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

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.2.
-/

public section

open Set Module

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

end StrictConvexBilliardTable

end TauCeti
