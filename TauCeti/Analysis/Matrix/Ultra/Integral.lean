/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.Ultra
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Pi
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.Analysis.Matrix.Ultra.Mul

/-!
# Sup norms and integral matrix changes of basis

Over an ultrametric ring, invertible matrices over the closed unit ball act isometrically on
coordinates with the sup norm. Their finite Kronecker products do so as well, even for
nonconstant families of coordinate types.
-/

public section

open Matrix

namespace Matrix.GeneralLinearGroup

/-- An invertible matrix over the closed unit ball preserves the sup norm of vectors
when its entries are viewed in the ambient ultrametric ring. -/
theorem norm_mulVec_map_unitClosedBall {K d : Type*} [SeminormedRing K] [NormOneClass K]
    [IsUltrametricDist K] [Fintype d] [DecidableEq d] (g : GL d (Subring.unitClosedBall K))
    (v : d → K) : ‖g.val.map (Subring.unitClosedBall K).subtype *ᵥ v‖ = ‖v‖ := by
  let f := (Subring.unitClosedBall K).subtype
  have hcontract (u : GL d (Subring.unitClosedBall K)) (w : d → K) :
      ‖u.val.map f *ᵥ w‖ ≤ ‖w‖ := by
    simpa only [one_mul] using (u.val.map f).norm_mulVec_le_of_norm_le zero_le_one
      (fun i j ↦ Subring.mem_unitClosedBall.mp (u.val i j).property) w
  have hinv : (g⁻¹).val.map f * g.val.map f = 1 := by
    rw [← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.map_one _ (map_zero f) (map_one f)]
  refine le_antisymm (hcontract g v) ?_
  simpa only [mulVec_mulVec, hinv, one_mulVec] using hcontract g⁻¹ (g.val.map f *ᵥ v)

end Matrix.GeneralLinearGroup

namespace TauCeti

/-- The Kronecker product of a family of invertible matrices over the closed unit ball
preserves the sup norm of vectors over the ambient ultrametric ring. -/
theorem norm_kroneckerPi_mulVec_map_unitClosedBall {K I : Type*} [SeminormedCommRing K]
    [NormOneClass K] [IsUltrametricDist K] [Fintype I] [DecidableEq I]
    {d : I → Type*} [∀ i, Fintype (d i)] [∀ i, DecidableEq (d i)]
    (g : ∀ i, GL (d i) (Subring.unitClosedBall K)) (v : (∀ i, d i) → K) :
    ‖kroneckerPi (fun i ↦ (g i).val.map (Subring.unitClosedBall K).subtype) *ᵥ v‖ = ‖v‖ := by
  let G : GL (∀ i, d i) (Subring.unitClosedBall K) :=
    { val := kroneckerPi fun i ↦ (g i).val
      inv := kroneckerPi fun i ↦ ((g i)⁻¹).val
      val_inv := by rw [← kroneckerPi_mul]; simp only [Units.mul_inv, kroneckerPi_one]
      inv_val := by rw [← kroneckerPi_mul]; simp only [Units.inv_mul, kroneckerPi_one] }
  rw [← map_kroneckerPi]
  exact G.norm_mulVec_map_unitClosedBall v

end TauCeti
