/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Stabilizer
public import TauCeti.Geometry.Lie.Adjoint.Representation.Coadjoint.Basic
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.CoordinateRotation
public import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Checks: disconnected centralizers and stabilizers in `SO(3)` and `O(2)`

For a compact connected Lie group `K`, the adjoint stabilizer of every element of the Lie algebra
and the coadjoint stabilizer of every element of its dual are connected
(`TauCeti.Lie.isConnected_stabilizer_adjointRepresentation`,
`TauCeti.Lie.isConnected_stabilizer_coadjointRepresentation`). This file checks that neither the
restriction to elements of the Lie algebra nor the connectedness of `K` can be dropped.

* **Centralizers of group elements.** In the connected group `SO(3)`
  (`TauCeti.Matrix.instPathConnectedSpaceSpecialOrthogonalGroup`), the centralizer of the rotation
  `u = diag(1, -1, -1)` by the angle `π` is `O(2)`, embedded by `B ↦ diag(det B, B)`
  (`TauCeti.Examples.SpecialOrthogonalThree.centralizerHalfTurnContinuousMulEquiv`), and it is not
  connected (`TauCeti.Examples.SpecialOrthogonalThree.not_isConnected_centralizer_halfTurn`). So
  the statement for the centralizer of an element of the group, rather than the stabilizer of an
  element of the Lie algebra, is false.
* **Disconnected groups.** The orthogonal group `O(2)`, the unitary subgroup of `GL₂(ℝ)` with its
  structure of a compact Lie group, has coadjoint stabilizer of `0 ∈ 𝔬(2)*` equal to the whole
  group, which is not connected
  (`TauCeti.Examples.OrthogonalTwo.not_isConnected_stabilizer_coadjointRepresentation_zero`).
-/

public section

noncomputable section

open Matrix
open scoped Manifold Matrix.Norms.Operator

namespace TauCeti.Examples

namespace SpecialOrthogonalThree

/-- The rotation `diag(1, -1, -1)` of `ℝ³` by the angle `π` about the first coordinate axis: the
coordinate half-turn negating the coordinates `1` and `2`. -/
def halfTurn : specialOrthogonalGroup (Fin 3) ℝ :=
  TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn 1 2 (by decide)

@[simp]
theorem coe_halfTurn :
    (halfTurn : Matrix (Fin 3) (Fin 3) ℝ) = diagonal (Fin.cons 1 fun _ ↦ -1) :=
  ext_of_mulVec_single fun k ↦ funext fun l ↦ by
    rw [halfTurn, TauCeti.Matrix.SpecialOrthogonalGroup.coordinateHalfTurn_mulVec,
      mulVec_diagonal]
    refine Fin.cases ?_ (fun j ↦ ?_) l
    · simp
    · rw [Fin.cons_succ]
      fin_cases j <;> simp

/-- **The centralizer of `diag(1, -1, -1)` in `SO(3)` is `O(2)`**, as a topological group, through
`B ↦ diag(det B, B)`. -/
def centralizerHalfTurnContinuousMulEquiv :
    Subgroup.centralizer {halfTurn} ≃ₜ* orthogonalGroup (Fin 2) ℝ :=
  SpecialOrthogonalGroup.centralizerContinuousMulEquiv (IsRegular.of_ne_zero two_ne_zero)
    coe_halfTurn

/-- `centralizerHalfTurnContinuousMulEquiv` sends a matrix of the centralizer to its lower-right
block. -/
@[simp]
theorem coe_centralizerHalfTurnContinuousMulEquiv_apply (g : Subgroup.centralizer {halfTurn}) :
    (centralizerHalfTurnContinuousMulEquiv g : Matrix (Fin 2) (Fin 2) ℝ) =
      ((g : specialOrthogonalGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ).submatrix Fin.succ
        Fin.succ :=
  SpecialOrthogonalGroup.coe_centralizerContinuousMulEquiv_apply _ _ g

/-- The inverse of `centralizerHalfTurnContinuousMulEquiv` is `B ↦ diag(det B, B)`. -/
@[simp]
theorem coe_centralizerHalfTurnContinuousMulEquiv_symm_apply (B : orthogonalGroup (Fin 2) ℝ) :
    (centralizerHalfTurnContinuousMulEquiv.symm B : specialOrthogonalGroup (Fin 3) ℝ) =
      SpecialOrthogonalGroup.detBlockSucc ℝ 2 B :=
  SpecialOrthogonalGroup.coe_centralizerContinuousMulEquiv_symm_apply _ _ B

/-- **The centralizer of `diag(1, -1, -1)` in `SO(3)` is not connected**, although `SO(3)` is
connected: it is a copy of `O(2)`, whose determinant takes both values `±1`. -/
theorem not_isConnected_centralizer_halfTurn :
    ¬IsConnected (Subgroup.centralizer {halfTurn} : Set (specialOrthogonalGroup (Fin 3) ℝ)) :=
  fun h ↦ SpecialOrthogonalGroup.not_isPreconnected_centralizer (m := 2) coe_halfTurn h.2

end SpecialOrthogonalThree

namespace OrthogonalTwo

open TauCeti.Lie

-- The Lie group structure of the unitary matrix group is built for the topology of the `L∞`
-- operator norm, which is the entrywise topology by `rfl` (`Matrix.linftyOpTopologicalSpace_eq`).
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar

/-- The model space of the Lie group `O(2)`, the unitary subgroup of `GL₂(ℝ)`: its Lie algebra as a
subspace of the `2 × 2` real matrices. -/
abbrev Model : Type :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 2) (Fin 2) ℝ))
    (unitarySubgroup (GL (Fin 2) ℝ))).toSubmodule

/-- **The coadjoint stabilizer of `0` in `O(2)` is not connected.** It is the whole group, and
`O(2)` is not connected; so the connectedness of `K` cannot be dropped from
`TauCeti.Lie.isConnected_stabilizer_coadjointRepresentation`. -/
theorem not_isConnected_stabilizer_coadjointRepresentation_zero :
    ¬IsConnected
      ((coadjointRepresentation ℝ 𝓘(ℝ, Model) (unitarySubgroup (GL (Fin 2) ℝ))).stabilizer 0 :
        Set (unitarySubgroup (GL (Fin 2) ℝ))) := by
  rw [Representation.stabilizer_zero, Subgroup.coe_top, ← connectedSpace_iff_univ]
  exact GeneralLinearGroup.not_connectedSpace_unitarySubgroup

end OrthogonalTwo

end TauCeti.Examples
