/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import TauCeti.AlgebraicTopology.SimplexCategory.JoinVertex
import TauCeti.AlgebraicTopology.TopologicalSimplex

/-!
# Moving to the final vertex of a topological simplex

`SimplexCategory.toTopMoveToLast` moves a point of a simplex along a straight line from its
image in the join with a final vertex to that vertex. It is jointly continuous and natural
for the simplex maps extended by `SimplexCategory.joinVertex`.
-/

public noncomputable section

open CategoryTheory Convexity Topology
open scoped Simplicial

universe u

namespace SimplexCategory

private def moveWeights {n : ℕ} (s : unitInterval) (t : StdSimplex ℝ (Fin (n + 1))) :
    StdSimplex ℝ (Fin (n + 2)) :=
  convexCombPair (R := ℝ) (unitInterval.symm s) s
    (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
    (t.map Fin.castSucc) (StdSimplex.single (Fin.last (n + 1)))

/-- The straight-line homotopy from the included simplex to the final vertex of its join. -/
def toTopMoveToLast {n : SimplexCategory} (s : unitInterval) (t : toTop.{u}.obj n) :
    toTop.{u}.obj ⦋n.len + 1⦌ :=
  ULift.up (moveWeights s t.down)

/-- The barycentric coordinates interpolate between the included point and the final vertex. -/
theorem toTopMoveToLast_down {n : SimplexCategory} (s : unitInterval) (t : toTop.{u}.obj n) :
    (toTopMoveToLast s t).down =
      convexCombPair (R := ℝ) (unitInterval.symm s) s
        (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp)
        (t.down.map Fin.castSucc) (StdSimplex.single (Fin.last (n.len + 1))) :=
  (rfl)

/-- The motion to the final vertex is jointly continuous in time and starting point. -/
theorem continuous_toTopMoveToLast (n : SimplexCategory) :
    Continuous (fun p : unitInterval × toTop.{u}.obj n ↦ toTopMoveToLast p.1 p.2) := by
  have hmap : Continuous (fun p : unitInterval × toTop.{u}.obj n ↦
      (p.1, p.2.down.map (Fin.castSucc : Fin (n.len + 1) → Fin (n.len + 2)))) :=
    continuous_fst.prodMk ((StdSimplex.continuous_map ℝ Fin.castSucc).comp
      (continuous_uliftDown.comp continuous_snd))
  have hmove : Continuous
      (fun p : unitInterval × toTop.{u}.obj n ↦ moveWeights p.1 p.2.down) := by
    unfold moveWeights
    simpa only [Function.comp_def, Function.uncurry_apply_pair] using
      (StdSimplex.continuous_uncurry_convexCombPair
        (StdSimplex.single (Fin.last (n.len + 1)))).comp hmap
  exact continuous_uliftUp.comp hmove

/-- The motion to the final vertex commutes with pushforward along extended simplex maps. -/
theorem toTopMoveToLast_map {m n : SimplexCategory} (f : m ⟶ n) (s : unitInterval)
    (t : toTop.{u}.obj m) :
    toTopMoveToLast s (toTop.map f t) = toTop.map (joinVertex.map f) (toTopMoveToLast s t) := by
  apply ULift.down_injective
  let g : Fin (m.len + 2) → Fin (n.len + 2) := (joinVertex.map f).toOrderHom
  have hcomp : g ∘ Fin.castSucc = Fin.castSucc ∘ f.toOrderHom :=
    funext (joinVertex_map_castSucc f)
  have hlast : g (Fin.last (m.len + 1)) = Fin.last (n.len + 1) := joinVertex_map_last f
  -- The unlifted simplex of the join is indexed by the length of the joined simplex.
  have hmap : (moveWeights s t.down).map g =
      (toTop.map (joinVertex.map f) (toTopMoveToLast s t)).down :=
    (toTop_map_down (joinVertex.map f) (toTopMoveToLast s t)).symm
  refine Eq.trans ?_ hmap
  change moveWeights s (toTop.map f t).down = (moveWeights s t.down).map g
  rw [toTop_map_down]
  simp only [moveWeights, (StdSimplex.isAffineMap_map ℝ g).map_convexCombPair,
    StdSimplex.map_single, hlast, ← StdSimplex.map_comp, hcomp]

/-- At time zero the motion is the inclusion of the face opposite the final vertex. -/
theorem toTopMoveToLast_zero {n : SimplexCategory} (t : toTop.{u}.obj n) :
    toTopMoveToLast 0 t = toTop.map (δ (Fin.last (n.len + 1))) t := by
  apply ULift.down_injective
  rw [toTopMoveToLast_down, toTop_map_down]
  have h (i : Fin (n.len + 1)) :
      (δ (Fin.last (n.len + 1))).toOrderHom i = i.castSucc :=
    (δ_apply (Fin.last (n.len + 1)) i).trans (Fin.succAbove_last_apply i)
  simp only [unitInterval.symm_zero, Set.Icc.coe_one, Set.Icc.coe_zero, convexCombPair_one]
  exact congrArg (fun g : Fin (n.len + 1) → Fin (n.len + 2) ↦ t.down.map g) (funext h).symm

/-- At time one the motion is at the final vertex. -/
theorem toTopMoveToLast_one {n : SimplexCategory} (t : toTop.{u}.obj n) :
    toTopMoveToLast 1 t = toTop.map (const ⦋0⦌ ⦋n.len + 1⦌ (Fin.last _)) default := by
  apply ULift.down_injective
  rw [toTopMoveToLast_down, toTop_map_down,
    Subsingleton.elim (default : toTop.{u}.obj ⦋0⦌).down (StdSimplex.single 0)]
  simp only [unitInterval.symm_one, Set.Icc.coe_zero, Set.Icc.coe_one, convexCombPair_zero,
    StdSimplex.map_single]
  exact congrArg (StdSimplex.single (R := ℝ)) (const_apply ⦋0⦌ ⦋n.len + 1⦌ _ 0).symm

end SimplexCategory
