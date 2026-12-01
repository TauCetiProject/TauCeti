/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.ZLattice.TwoZTimesZ
public import TauCeti.Dynamics.HardSphere.PositionSpace.Torus
import TauCeti.Geometry.Euclidean.Volume.UnitBall

/-!
# The lattice torus of `2ℤ × ℤ`

The lattice `2ℤ × ℤ` of the Euclidean plane (`TauCeti.twoZTimesZ`) is the `ℤ`-span of
`(2, 0)` and `(0, 1)`. Its lattice torus is a flat torus that is not the unit torus:

* its covolume is `2`, so the torus has total mass `2`
  (`TauCeti.covolume_twoZTimesZ`, `TauCeti.HardSphere.volume_univ_twoZTimesZ`);
* its shortest nonzero vector is `(0, 1)`, so its first successive minimum is `1` and its
  injectivity radius is `1/2` (`TauCeti.successiveMin_twoZTimesZ`,
  `TauCeti.HardSphere.radius_twoZTimesZ`);
* the class of the ball `B(0, 1/4)` has the Lebesgue volume `π/16` of the ball, while the
  measure normalised to total mass `1` gives it `π/32`
  (`TauCeti.HardSphere.volume_image_mk_ball_twoZTimesZ`,
  `TauCeti.HardSphere.normalized_volume_image_mk_ball_twoZTimesZ`). So the normalised measure
  violates the local measure axiom `FlatPositionSpace.volume_image_cover` of a flat position space
  (`TauCeti.HardSphere.normalized_volume_image_mk_ball_twoZTimesZ_ne`): the torus measure is the
  lattice Haar measure, not a probability measure.
-/

public noncomputable section

open Metric Module Set MeasureTheory
open scoped ENNReal Real

namespace TauCeti.HardSphere

local notation "E[" n "]" => EuclideanSpace ℝ (Fin n)

/-- The lattice torus of `2ℤ × ℤ` has total mass `2`. -/
@[simp]
theorem volume_univ_twoZTimesZ : volume (univ : Set (LatticeTorus twoZTimesZ)) = 2 := by
  rw [LatticeTorus.volume_univ, covolume_twoZTimesZ, ENNReal.ofReal_ofNat]

/-- The injectivity radius of the lattice torus of `2ℤ × ℤ` is `1/2`. -/
theorem injectivityRadius_twoZTimesZ :
    LatticeTorus.injectivityRadius twoZTimesZ = ENNReal.ofReal (1 / 2) := by
  rw [LatticeTorus.injectivityRadius_eq_of_finrank_pos _ (by simp), successiveMin_twoZTimesZ]

/-- The position-space radius of the lattice torus of `2ℤ × ℤ` is `1/2`. -/
theorem radius_twoZTimesZ :
    FlatPositionSpace.radius 2 (LatticeTorus twoZTimesZ) = ENNReal.ofReal (1 / 2) := by
  rw [LatticeTorus.radius_eq, injectivityRadius_twoZTimesZ]

/-- The covering map of the lattice torus of `2ℤ × ℤ` is injective on the ball `B(0, 1/2)`. -/
theorem injOn_mk_ball_twoZTimesZ :
    InjOn (LatticeTorus.mk twoZTimesZ) (ball (0 : E[2]) (1 / 2)) :=
  LatticeTorus.injOn_mk_ball _ injectivityRadius_twoZTimesZ.ge

/-- The ball `B(0, 1/4)` of the plane has volume `π/16`. -/
private theorem volume_ball_quarter :
    volume (ball (0 : E[2]) (1 / 4)) = ENNReal.ofReal (π / 16) := by
  rw [EuclideanSpace.volume_ball_fin_two_eq_ofReal _ (by norm_num)]
  congr 1
  ring

/-- In the lattice torus of `2ℤ × ℤ` the class of the ball `B(0, 1/4)` has the Lebesgue volume
`π/16` of the ball. -/
theorem volume_image_mk_ball_twoZTimesZ :
    volume (LatticeTorus.mk twoZTimesZ '' ball (0 : E[2]) (1 / 4)) =
      ENNReal.ofReal (π / 16) := by
  rw [LatticeTorus.volume_image_mk _ measurableSet_ball
    (injOn_mk_ball_twoZTimesZ.mono (ball_subset_ball (by norm_num))), volume_ball_quarter]

/-- The measure of the lattice torus of `2ℤ × ℤ` normalised to total mass one gives the class of
the ball `B(0, 1/4)` the mass `π/32`. -/
theorem normalized_volume_image_mk_ball_twoZTimesZ :
    ((volume (univ : Set (LatticeTorus twoZTimesZ)))⁻¹ • volume)
        (LatticeTorus.mk twoZTimesZ '' ball (0 : E[2]) (1 / 4)) =
      ENNReal.ofReal (π / 32) := by
  rw [smul_apply, volume_image_mk_ball_twoZTimesZ, volume_univ_twoZTimesZ, smul_eq_mul,
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

/-- The measure of the lattice torus of `2ℤ × ℤ` normalised to total mass one violates the local
measure axiom of a flat position space: the class of the ball `B(0, 1/4)`, on which the covering
map is injective, does not get the Lebesgue volume of the ball. -/
theorem normalized_volume_image_mk_ball_twoZTimesZ_ne :
    ((volume (univ : Set (LatticeTorus twoZTimesZ)))⁻¹ • volume)
        (LatticeTorus.mk twoZTimesZ '' ball (0 : E[2]) (1 / 4)) ≠
      volume (ball (0 : E[2]) (1 / 4)) := by
  rw [normalized_volume_image_mk_ball_twoZTimesZ, volume_ball_quarter, Ne,
    ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)]
  nlinarith [Real.pi_pos]

end TauCeti.HardSphere
