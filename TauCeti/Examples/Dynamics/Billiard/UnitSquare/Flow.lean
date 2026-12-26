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
* at the time `2` it is back at `z₀` (`TauCeti.Examples.UnitSquare.two_vadd_centerState`).

The computation uses the horizontal free flights of the square: from `x + iy`, the free flight
time is `1 - x` in the direction `1` and `x` in the direction `−1`
(`TauCeti.Examples.UnitSquare.flightTime_one`, `TauCeti.Examples.UnitSquare.flightTime_neg_one`).
-/

open Complex Set

public noncomputable section

namespace TauCeti.Examples.UnitSquare

open PolygonalTable

/-! ### Horizontal flights -/

/-- From a point `1 + iy` of the right side, the direction `1` leaves the unit square: no later
point lies on the frontier, and the free flight time is the junk value `0`. -/
private theorem flightTime_one_eq_zero {y : ℝ} :
    unitSquareTable.flightTime (1 + y * I) 1 = 0 := by
  rw [flightTime_def]
  refine (congrArg sInf (Set.eq_empty_of_forall_notMem fun t (htf : 0 < t ∧ _) => ?_)).trans
    Real.sInf_empty
  obtain ⟨ht, hf⟩ := htf
  have h := unitSquareTable.isClosed_carrier.frontier_subset hf
  rw [carrier_unitSquareTable, mem_rectangle_iff (by simp) (by simp)] at h
  simp only [add_re, one_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, Circle.coe_one] at h
  linarith [h.1.2]

/-- From a point `iy` of the left side, the direction `−1` leaves the unit square: no later point
lies on the frontier, and the free flight time is the junk value `0`. -/
private theorem flightTime_neg_one_eq_zero {y : ℝ} :
    unitSquareTable.flightTime ((0 : ℝ) + y * I) (-1) = 0 := by
  rw [flightTime_def]
  refine (congrArg sInf (Set.eq_empty_of_forall_notMem fun t (htf : 0 < t ∧ _) => ?_)).trans
    Real.sInf_empty
  obtain ⟨ht, hf⟩ := htf
  have h := unitSquareTable.isClosed_carrier.frontier_subset hf
  rw [carrier_unitSquareTable, mem_rectangle_iff (by simp) (by simp)] at h
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, Circle.coe_neg, Circle.coe_one, mul_neg, neg_re, one_re, zero_add, zero_re] at h
  linarith [h.1.1]

/-- From a point `x + iy` of the unit square with `0 ≤ x ≤ 1` and `0 < y < 1`, the free flight time
in the direction `1` is `1 - x`. -/
theorem flightTime_one {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y < 1) :
    unitSquareTable.flightTime (x + y * I) 1 = 1 - x := by
  rcases hx1.lt_or_eq with hx1 | rfl
  swap
  · rw [sub_self, ofReal_one]
    exact flightTime_one_eq_zero
  rw [flightTime_def]
  refine IsLeast.csInf_eq ⟨⟨by linarith, ?_⟩, fun t (htf : 0 < t ∧ _) => ?_⟩
  · rw [carrier_unitSquareTable, frontier_rectangle]
    refine Or.inr ⟨?_, ?_⟩ <;> simp [uIcc_of_le, hy.le, hy1.le]
  · obtain ⟨ht, hf⟩ := htf
    by_contra! h
    refine Set.disjoint_left.1 disjoint_interior_frontier ?_ hf
    rw [interior_carrier_unitSquareTable, mem_reProdIm]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith

/-- From a point `x + iy` of the unit square with `0 ≤ x ≤ 1` and `0 < y < 1`, the free flight time
in the direction `−1` is `x`. -/
theorem flightTime_neg_one {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 0 < y) (hy1 : y < 1) :
    unitSquareTable.flightTime (x + y * I) (-1) = x := by
  rcases hx.lt_or_eq with hx | rfl
  swap
  · exact flightTime_neg_one_eq_zero
  rw [flightTime_def]
  refine IsLeast.csInf_eq ⟨⟨hx, ?_⟩, fun t (htf : 0 < t ∧ _) => ?_⟩
  · rw [carrier_unitSquareTable, frontier_rectangle]
    refine Or.inr ⟨?_, ?_⟩ <;> simp [uIcc_of_le, hy.le, hy1.le]
  · obtain ⟨ht, hf⟩ := htf
    by_contra! h
    refine Set.disjoint_left.1 disjoint_interior_frontier ?_ hf
    rw [interior_carrier_unitSquareTable, mem_reProdIm]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp <;> linarith

/-- The left side of the unit square, from `i` to `0`, has direction `−i`. -/
theorem coe_direction_squareSide_three : ((squareSide 3).direction : ℂ) = -I := by
  simp [Side.coe_direction]

/-- The point `i/2` lies in the relative interior of the left side. -/
theorem I_div_two_mem_sideInterior : I / 2 ∈ unitSquareTable.sideInterior (squareSide 3) := by
  rw [sideInterior_eq_openSegment, start_squareSide, finish_squareSide, openSegment_eq_image']
  refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
  simp only [Fin.isValue, squarePolygon_three, show (3 + 1 : Fin 4) = 0 from rfl,
    squarePolygon_zero, zero_sub, real_smul]
  push_cast
  ring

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

/-- **The state at the center with direction `1` is regular**: its line is horizontal at height
`1/2`, so it contains no lattice point. -/
theorem mk_centerPoint_one_notMem_singularSet : centerState ∉ unitSquareTable.singularSet := by
  rw [mk_mem_singularSet_iff (by simpa using center_mem_interior)]
  rintro ⟨t, h⟩
  obtain ⟨a, b, h⟩ := isLatticePoint_iff.1 h
  have him := congrArg im h
  simp only [coe_centerPoint, center, add_im, div_ofNat_im, one_im, I_im, mul_im, ofReal_im,
    Circle.coe_one, intCast_re, intCast_im, zero_mul, add_zero, zero_add, mul_one] at him
  have h2 : ((2 * b : ℤ) : ℝ) = 1 := by push_cast; linarith
  norm_cast at h2
  omega

/-- The inward representative of the state at the center with direction `1` is itself. -/
theorem inwardRep_centerState : centerState.inwardRep = (center, 1) := by
  rw [PhaseSpace.inwardRep_mk, coe_centerPoint]
  exact PointsInward.inwardRep_eq (q := (center, 1)) pointsInward_center_one

/-- The center, written as `x + iy`. -/
private theorem center_eq : center = ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * I := by
  push_cast
  ring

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
  rw [PhaseSpace.inwardRep_mk, coe_rightPoint]
  exact PointsInward.inwardRep_eq (q := (1 + I / 2, -1)) h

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
    trajectory_of_mem_Ico_flightTime, PhaseSpace.inwardRep_mk, coe_centerPoint,
    PointsInward.inwardRep_eq (q := (center, -1))
      (pointsInward_of_mem_interior center_mem_interior _)]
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
    rw [PhaseSpace.inwardRep_vadd hz (by norm_num), PhaseSpace.inwardRep_mk, coe_centerPoint,
      PointsInward.inwardRep_eq (q := (center, -1)) hin, ← hτ, trajectory_flightTime, hb]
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

end TauCeti.Examples.UnitSquare
