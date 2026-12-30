/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.PolygonalTable.Flow
public import TauCeti.Examples.Dynamics.Billiard.UnitSquare.SingularSet

/-!
# The billiard flow of the unit square

The state `z₀` at the center `(1 + i)/2` of the unit square with direction `1` is regular
(`TauCeti.Examples.UnitSquare.mk_centerPoint_one_notMem_singularSet`): its line is horizontal at
height `1/2` and contains no lattice point. Under the billiard flow it bounces back and forth
between the midpoints of the two vertical sides:

* at the time `1/2` it is at `1 + i/2` with the reflected direction `−1`
  (`TauCeti.Examples.UnitSquare.half_vadd_centerState`), a state identified with the incoming
  direction `1`;
* at the time `1` it is back at the center with direction `−1`
  (`TauCeti.Examples.UnitSquare.one_vadd_centerState`);
* at the time `2` it is back at `z₀` (`TauCeti.Examples.UnitSquare.two_vadd_centerState`);
* at the time `-1` it is at the center with direction `−1`
  (`TauCeti.Examples.UnitSquare.neg_one_vadd_centerState`), which is also the state obtained by
  reversing `z₀`, flowing for the time `1` and reversing again
  (`TauCeti.Examples.UnitSquare.flip_one_vadd_flip_centerState`).

The computation uses the horizontal free flights of the square
(`TauCeti.Examples.UnitSquare.flightTime_one`, `TauCeti.Examples.UnitSquare.flightTime_neg_one`).
-/

open Complex Set

public noncomputable section

namespace TauCeti.Examples.UnitSquare

open PolygonalTable

/-! ### The right side -/

/-- The point `1 + i/2` of the right side, as a point of the table. -/
def rightPoint : unitSquareTable.carrier :=
  ⟨1 + I / 2, unitSquareTable.sideInterior_subset_carrier _ one_add_I_div_two_mem_sideInterior⟩

@[simp]
theorem coe_rightPoint : (rightPoint : ℂ) = 1 + I / 2 :=
  (rfl)

/-! ### The flow from the center -/

/-- The state at the center of the unit square with direction `1`. -/
abbrev centerState : unitSquareTable.PhaseSpace :=
  PhaseSpace.mk (centerPoint, 1)

/-- The inward representative of the state at the center with direction `1` is itself. -/
theorem inwardRep_centerState : centerState.inwardRep = (center, 1) := by
  rw [PhaseSpace.inwardRep_mk_of_pointsInward (by simpa using pointsInward_center_one),
    coe_centerPoint]

/-- The first reflection from the center in the direction `1` is at `1 + i/2`, with the reflected
direction `−1`. -/
private theorem bounce_center_one : unitSquareTable.bounce (center, 1) = (1 + I / 2, -1) := by
  rw [← collisionState_one, collisionState_center_one]

/-- The point `1 + i/2`, written as `x + iy`. -/
private theorem one_add_I_div_two_eq : (1 + I / 2 : ℂ) = ((1 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I := by
  push_cast
  ring

/-- The inward representative of the state at `1 + i/2` with direction `−1` is itself. -/
private theorem inwardRep_rightPoint :
    (PhaseSpace.mk (rightPoint, -1)).inwardRep = (1 + I / 2, -1) := by
  have h := ((notMem_singularSet_iff.1 mk_centerPoint_one_notMem_singularSet).1.bounce).pointsInward
  rw [inwardRep_centerState, bounce_center_one] at h
  rw [PhaseSpace.inwardRep_mk_of_pointsInward (by simpa using h), coe_rightPoint]

/-- **At the time `1/2` the state is at `1 + i/2` with the reflected direction `−1`.** -/
theorem half_vadd_centerState : (1 / 2 : ℝ) +ᵥ centerState = PhaseSpace.mk (rightPoint, -1) := by
  refine PhaseSpace.inwardRep_injective ?_
  rw [PhaseSpace.inwardRep_vadd mk_centerPoint_one_notMem_singularSet (by norm_num),
    inwardRep_centerState, ← flightTime_center_one, trajectory_flightTime, bounce_center_one,
    inwardRep_rightPoint]
  rw [bounce_center_one, one_add_I_div_two_eq,
    flightTime_neg_one zero_le_one le_rfl (by norm_num) (by norm_num)]
  norm_num

/-- **At the time `1` the state is back at the center, with direction `−1`.** -/
theorem one_vadd_centerState : (1 : ℝ) +ᵥ centerState = PhaseSpace.mk (centerPoint, -1) := by
  have hz : PhaseSpace.mk (rightPoint, -1) ∉ unitSquareTable.singularSet := by
    rw [← half_vadd_centerState, vadd_mem_singularSet_iff]
    exact mk_centerPoint_one_notMem_singularSet
  refine PhaseSpace.inwardRep_injective ?_
  rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, add_vadd, half_vadd_centerState,
    PhaseSpace.inwardRep_vadd hz (by norm_num), inwardRep_rightPoint,
    trajectory_of_mem_Ico_flightTime, PhaseSpace.inwardRep_mk_of_pointsInward
      (pointsInward_of_mem_interior (by simpa using center_mem_interior) _), coe_centerPoint]
  · ext1
    · simp only [Circle.coe_neg, Circle.coe_one, center]
      push_cast
      ring
    · rfl
  · rw [one_add_I_div_two_eq, flightTime_neg_one zero_le_one le_rfl (by norm_num) (by norm_num)]
    norm_num

/-- **At the time `2` the state is back where it started.** -/
theorem two_vadd_centerState : (2 : ℝ) +ᵥ centerState = centerState := by
  have hz : PhaseSpace.mk (centerPoint, -1) ∉ unitSquareTable.singularSet := by
    rw [← one_vadd_centerState, vadd_mem_singularSet_iff]
    exact mk_centerPoint_one_notMem_singularSet
  have hin : unitSquareTable.PointsInward center (-1) :=
    pointsInward_of_mem_interior center_mem_interior _
  have hτ : unitSquareTable.flightTime center (-1) = 1 / 2 := by
    rw [center_eq, flightTime_neg_one (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hτ' : unitSquareTable.flightTime (I / 2) 1 = 1 := by
    rw [show (I / 2 : ℂ) = ((0 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I by push_cast; ring,
      flightTime_one le_rfl zero_le_one (by norm_num) (by norm_num), sub_zero]
  -- The first reflection from the center in the direction `−1` is at `i/2`, reflected to `1`.
  have hb : unitSquareTable.bounce (center, -1) = (I / 2, 1) := by
    have hhit : unitSquareTable.hitPoint center (-1) = I / 2 := by
      rw [hitPoint_def, hτ, Circle.coe_neg, Circle.coe_one, center]
      push_cast
      ring
    refine Prod.ext (by rw [bounce_fst, hhit]) (Subtype.ext ?_)
    rw [bounce_snd, hhit, reflectAt_of_mem_sideInterior I_div_two_mem_sideInterior,
      Billiard.coe_directionReflection, Billiard.sideReflection_apply,
      coe_direction_squareSide_three]
    simp
  have hw : (1 / 2 : ℝ) +ᵥ PhaseSpace.mk (centerPoint, -1) ∉ unitSquareTable.singularSet := by
    rwa [vadd_mem_singularSet_iff]
  have hrep : ((1 / 2 : ℝ) +ᵥ PhaseSpace.mk (centerPoint, -1)).inwardRep = (I / 2, 1) := by
    rw [PhaseSpace.inwardRep_vadd hz (by norm_num),
      PhaseSpace.inwardRep_mk_of_pointsInward (by simpa using hin), coe_centerPoint, ← hτ,
      trajectory_flightTime, hb]
    rw [hb, hτ']
    exact one_pos
  refine PhaseSpace.inwardRep_injective ?_
  rw [show (2 : ℝ) = 1 / 2 + 1 / 2 + 1 by norm_num, add_vadd, add_vadd, one_vadd_centerState,
    PhaseSpace.inwardRep_vadd hw (by norm_num), hrep, trajectory_of_mem_Ico_flightTime,
    inwardRep_centerState]
  · ext1
    · simp only [Circle.coe_one, center]
      push_cast
      ring
    · rfl
  · rw [hτ']
    norm_num

/-- **At the time `-1` the state is at the center, with direction `−1`.** -/
theorem neg_one_vadd_centerState :
    (-1 : ℝ) +ᵥ centerState = PhaseSpace.mk (centerPoint, -1) := by
  calc (-1 : ℝ) +ᵥ centerState = (-1 : ℝ) +ᵥ ((2 : ℝ) +ᵥ centerState) := by
        rw [two_vadd_centerState]
    _ = (1 : ℝ) +ᵥ centerState := by rw [← add_vadd]; norm_num
    _ = _ := one_vadd_centerState

/-- **Reversibility at the center of the square**: reversing the state, flowing for the time `1` and
reversing again gives the state at the time `-1`. -/
theorem flip_one_vadd_flip_centerState :
    PhaseSpace.flip ((1 : ℝ) +ᵥ PhaseSpace.flip centerState) =
      PhaseSpace.mk (centerPoint, -1) := by
  rw [PhaseSpace.flip_vadd, PhaseSpace.flip_flip, neg_one_vadd_centerState]

end TauCeti.Examples.UnitSquare
