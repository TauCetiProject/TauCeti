/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Block

/-!
# Elimination of the Yang–Mills second derivatives

The time equation first recovers the second derivative of the time component in the
distinguished spatial direction. Its contribution must be subtracted from the spatial
equations before applying the inverse of the spatial block. All formulas act directly
on tuples with values in the fibre.
-/

public section

namespace TauCeti.YangMillsJet

open Matrix Sum
open scoped Matrix.Module Ring

variable {σ R V : Type*} [Fintype σ] [DecidableEq σ] [CommRing R] [AddCommGroup V]
  [Module R V] (p : σ) (g : Matrix (Unit ⊕ σ) (Unit ⊕ σ) R)

local notation "τ" => Sum.inl (α := Unit) (β := σ) ()

/-- The top row is a single pivot. -/
theorem principalMatrix_smul_time (z : Unit ⊕ σ → V) :
    (principalMatrix g (leaderAxis p) • z) τ = g.borderedMinors p p • z τ := by
  rw [principalMatrix_leaderAxis]
  simp [Matrix.Module.smul_apply, Fintype.sum_sum_type]

/-- Each spatial row contains a possible contribution from the time leader. -/
theorem principalMatrix_smul_spatial (z : Unit ⊕ σ → V) (i : σ) :
    (principalMatrix g (leaderAxis p) • z) (inr i) =
      coupling p g i • z τ + (g.borderedMinors • (fun j ↦ z (inr j))) i := by
  rw [principalMatrix_leaderAxis]
  simp [Matrix.Module.smul_apply, Fintype.sum_sum_type]

/-- Solve first for the time leader and then for the spatial leaders. The hypothesis
on the full matrix can be read off the metric by
`isUnit_principalMatrix_leaderAxis_iff`. -/
theorem inv_principalMatrix_smul (h : IsUnit (principalMatrix g (leaderAxis p)))
    (y : Unit ⊕ σ → V) :
    (principalMatrix g (leaderAxis p))⁻¹ • y =
      let t := (g.borderedMinors p p)⁻¹ʳ • y τ
      Sum.elim (fun _ ↦ t)
        (g.borderedMinors⁻¹ • (fun i ↦ y (inr i) - coupling p g i • t)) := by
  have hd := (isUnit_iff_isUnit_det _).mp h
  let z := (principalMatrix g (leaderAxis p))⁻¹ • y
  have hz : principalMatrix g (leaderAxis p) • z = y := by
    unfold z
    rw [← mul_smul, mul_nonsing_inv _ hd, one_smul]
  rw [principalMatrix_leaderAxis, det_fromBlocks_zero₁₂, det_unique, of_apply,
    IsUnit.mul_iff] at hd
  have ht : (g.borderedMinors p p)⁻¹ʳ • y τ = z τ := by
    rw [← hz, principalMatrix_smul_time, ← mul_smul, Ring.inverse_mul_cancel _ hd.1, one_smul]
  have hs : (fun i ↦ y (inr i) - coupling p g i • z τ) =
      g.borderedMinors • (fun i ↦ z (inr i)) := by
    funext i
    rw [← hz, principalMatrix_smul_spatial, add_sub_cancel_left]
  dsimp only
  rw [ht, hs, ← mul_smul, nonsing_inv_mul _ hd.2, one_smul]
  funext i
  cases i <;> rfl

end TauCeti.YangMillsJet
