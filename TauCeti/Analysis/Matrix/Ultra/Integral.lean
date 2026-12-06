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

/-- The Kronecker product of a family of changes of basis over the closed unit ball preserves
the sup norm of vectors over the ambient ultrametric ring. -/
theorem norm_kroneckerPi_mulVec_map_unitClosedBall {K I : Type*} [SeminormedCommRing K]
    [NormOneClass K] [IsUltrametricDist K] [Fintype I] [DecidableEq I]
    {d : I → Type*} [∀ i, Fintype (d i)]
    [∀ i, DecidableEq (d i)] (g : ∀ i, GL (d i) (Subring.unitClosedBall K)) (v : (∀ i, d i) → K) :
    ‖kroneckerPi (fun i ↦ (map (Subring.unitClosedBall K).subtype (g i) : Matrix (d i) (d i) K))
      *ᵥ v‖ = ‖v‖ := by
  let f := (Subring.unitClosedBall K).subtype
  let A (g : ∀ i, GL (d i) (Subring.unitClosedBall K)) :=
    kroneckerPi fun i ↦ (map f (g i) : Matrix (d i) (d i) K)
  have hcontract (g : ∀ i, GL (d i) (Subring.unitClosedBall K)) (v : (∀ i, d i) → K) :
      ‖A g *ᵥ v‖ ≤ ‖v‖ := by
    rw [← one_mul ‖v‖]
    apply Matrix.norm_mulVec_le_of_norm_le zero_le_one
    intro j k
    have heq : A g = (kroneckerPi fun i ↦ (g i).val).map f :=
      (map_kroneckerPi (fun i ↦ (g i).val) f).symm
    rw [heq]
    exact Subring.mem_unitClosedBall.mp ((kroneckerPi fun i ↦ (g i).val) j k).property
  have hinv : A (fun i ↦ (g i)⁻¹) * A g = 1 := by
    rw [← kroneckerPi_mul]
    simp only [← coe_mul, ← map_mul, inv_mul_cancel, map_one, coe_one, kroneckerPi_one]
  refine le_antisymm (hcontract g v) ?_
  simpa only [mulVec_mulVec, hinv, one_mulVec] using hcontract (fun i ↦ (g i)⁻¹) (A g *ᵥ v)

end Matrix.GeneralLinearGroup
