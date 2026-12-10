/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Singular.Cubical.Triangulation.Chains
public import TauCeti.Geometry.Convex.ConvexSpace.PathConnectedSpaceStdSimplex

/-!
# The two staircase triangles of the square

The ordered triangulation of a singular `2`-cube (`TauCeti.SingularCube.orderedChain`) is the
difference of the cube on the two staircase simplices of the unit square
(`Equiv.Perm.staircaseSimplex`): the **lower triangle** of the identity ordering, with vertices
`(0, 0)`, `(1, 0)`, `(1, 1)`, minus the **left triangle** of the transposition, with vertices
`(0, 0)`, `(0, 1)`, `(1, 1)` (`TauCeti.SingularCube.orderedChain_two`). This file computes
their edges. The two triangles share their diagonal face
(`Equiv.Perm.staircaseSimplex_swap_comp_faceInclusion_one`), and their other faces are the four
edges of the square, each run in the direction of increasing coordinate, as the general exterior
faces of staircase simplices (`Equiv.Perm.staircaseSimplex_decompose_upper`,
`Equiv.Perm.staircaseSimplex_snocFin_lower`) specialize in dimension two:

* the lower triangle has the right edge `t ↦ (1, t)` opposite `(0, 0)`
  (`Equiv.Perm.staircaseSimplex_one_faceInclusion_zero`) and the bottom edge `t ↦ (t, 0)` opposite
  `(1, 1)` (`Equiv.Perm.staircaseSimplex_one_faceInclusion_two`);
* the left triangle has the top edge `t ↦ (t, 1)` opposite `(0, 0)`
  (`Equiv.Perm.staircaseSimplex_swap_faceInclusion_zero`) and the left edge `t ↦ (0, t)` opposite
  `(1, 1)` (`Equiv.Perm.staircaseSimplex_swap_faceInclusion_two`).

Edges are parametrized by the standard identification `StdSimplex.homeomorphI` of the
`1`-simplex with the unit interval. So the boundary of the triangulation of a cube is the cube on
the right and bottom edges minus the cube on the top and left edges, and the triangulation of a
cube whose opposite edges agree, a map of the torus, is a singular cycle. On a map of the torus
the two triangles compute its first Chern numbers through an obstruction cocycle
(`TauCeti.exists_addMonoidHom_freeLoopTorusClassHom_eq_freeLoopClutchingNumberHom`).
-/

public section

noncomputable section

open CategoryTheory Limits Convexity
open scoped unitInterval

namespace Equiv.Perm

/-- The two staircase triangles of the square share their diagonal face `t ↦ (t, t)`. -/
theorem staircaseSimplex_swap_comp_faceInclusion_one :
    (staircaseSimplex (swap (0 : Fin 2) 1)).comp (StdSimplex.faceInclusion 1) =
      (staircaseSimplex 1).comp (StdSimplex.faceInclusion 1) :=
  ContinuousMap.ext fun z ↦ by
    simpa using staircaseSimplex_mul_swap_face (1 : Perm (Fin 2)) 0 z

/-- The face of the lower staircase triangle opposite `(0, 0)` is the right edge `t ↦ (1, t)` of
the square. -/
theorem staircaseSimplex_one_faceInclusion_zero (t : I) :
    staircaseSimplex (1 : Perm (Fin 2))
      (StdSimplex.faceInclusion 0 (StdSimplex.homeomorphI.symm t)) = ![1, t] := by
  -- The identity ordering raises the coordinate `0` first.
  have h : (1 : Perm (Fin 2)) = consFin 0 1 := Equiv.ext fun i ↦
    Fin.cases (by simp [consFin_zero]) (fun k ↦ by rw [consFin_succ, Fin.fin_one_eq_zero k]; simp) i
  rw [h, StdSimplex.faceInclusion_apply, Fin.succAbove_zero, staircaseSimplex_decompose_upper,
    staircaseSimplex_one, Homeomorph.apply_symm_apply]
  ext j
  fin_cases j <;> rfl

/-- The face of the lower staircase triangle opposite `(1, 1)` is the bottom edge `t ↦ (t, 0)` of
the square. -/
theorem staircaseSimplex_one_faceInclusion_two (t : I) :
    staircaseSimplex (1 : Perm (Fin 2))
      (StdSimplex.faceInclusion 2 (StdSimplex.homeomorphI.symm t)) = ![t, 0] := by
  -- The identity ordering raises the coordinate `1` last.
  have h : (1 : Perm (Fin 2)) = snocFin 1 1 := Equiv.ext fun i ↦
    Fin.lastCases (by rw [snocFin_last]; simp)
      (fun k ↦ by rw [snocFin_castSucc, Fin.fin_one_eq_zero k]; simp) i
  rw [h, StdSimplex.faceInclusion_apply, show (2 : Fin 3) = Fin.last 2 from rfl,
    Fin.succAbove_last, staircaseSimplex_snocFin_lower, staircaseSimplex_one,
    Homeomorph.apply_symm_apply]
  ext j
  fin_cases j <;> rfl

/-- The face of the left staircase triangle opposite `(0, 0)` is the top edge `t ↦ (t, 1)` of
the square. -/
theorem staircaseSimplex_swap_faceInclusion_zero (t : I) :
    staircaseSimplex (swap (0 : Fin 2) 1)
      (StdSimplex.faceInclusion 0 (StdSimplex.homeomorphI.symm t)) = ![t, 1] := by
  -- The transposition raises the coordinate `1` first.
  have h : swap (0 : Fin 2) 1 = consFin 1 1 := Equiv.ext fun i ↦
    Fin.cases (by simp [consFin_zero]) (fun k ↦ by rw [consFin_succ, Fin.fin_one_eq_zero k]; simp) i
  rw [h, StdSimplex.faceInclusion_apply, Fin.succAbove_zero, staircaseSimplex_decompose_upper,
    staircaseSimplex_one, Homeomorph.apply_symm_apply]
  ext j
  fin_cases j <;> rfl

/-- The face of the left staircase triangle opposite `(1, 1)` is the left edge `t ↦ (0, t)` of
the square. -/
theorem staircaseSimplex_swap_faceInclusion_two (t : I) :
    staircaseSimplex (swap (0 : Fin 2) 1)
      (StdSimplex.faceInclusion 2 (StdSimplex.homeomorphI.symm t)) = ![0, t] := by
  -- The transposition raises the coordinate `0` last.
  have h : swap (0 : Fin 2) 1 = snocFin 0 1 := Equiv.ext fun i ↦
    Fin.lastCases (by rw [snocFin_last]; simp)
      (fun k ↦ by rw [snocFin_castSucc, Fin.fin_one_eq_zero k]; simp) i
  rw [h, StdSimplex.faceInclusion_apply, show (2 : Fin 3) = Fin.last 2 from rfl,
    Fin.succAbove_last, staircaseSimplex_snocFin_lower, staircaseSimplex_one,
    Homeomorph.apply_symm_apply]
  ext j
  fin_cases j <;> rfl

end Equiv.Perm

namespace TauCeti.SingularCube

open Equiv Equiv.Perm

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCoproducts.{w} C] {X : TopCat.{w}}

/-- **The ordered triangulation of a square** is the square on its lower staircase triangle minus
the square on its left staircase triangle. -/
theorem orderedChain_two (c : SingularCube X 2) (M : C) :
    orderedChain c M =
      (TopCat.toSSet.obj X).ιChainComplex
          ((X.toSSetObjEquiv _).symm (c.comp (staircaseSimplex 1))) -
        (TopCat.toSSet.obj X).ιChainComplex
          ((X.toSSetObjEquiv _).symm (c.comp (staircaseSimplex (swap 0 1)))) := by
  have hu : (Finset.univ : Finset (Perm (Fin 2))) = {1, swap 0 1} := by decide
  rw [orderedChain_eq_sum, hu, Finset.sum_pair (by decide), Perm.sign_one,
    sign_swap (by decide), one_smul, Units.neg_smul, one_smul, sub_eq_add_neg]

end TauCeti.SingularCube
