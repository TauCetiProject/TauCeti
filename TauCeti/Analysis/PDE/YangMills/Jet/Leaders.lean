/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Jet.Block
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Elimination of the Yang–Mills second derivatives

The time equation first recovers the second derivative of the time component in the
distinguished spatial direction. Its contribution must be subtracted from the spatial
equations before applying the inverse of the spatial block. All formulas act directly
on tuples with values in the fibre.

## References

G. Barnich, F. Brandt and M. Henneaux, *Local BRST cohomology in gauge theories*,
Phys. Rep. 338 (2000), [§5.1.3, (5.10)–(5.13)](https://arxiv.org/abs/hep-th/0002245).
We extend the flat elimination of the selected derivatives to mixed metrics by
subtracting the contribution of the time leader in each spatial row.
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
      timeLeaderCoeff p g i • z τ + (g.borderedMinors • (fun j ↦ z (inr j))) i := by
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
        (g.borderedMinors⁻¹ • (fun i ↦ y (inr i) - timeLeaderCoeff p g i • t)) := by
  rw [principalMatrix_leaderAxis] at h ⊢
  obtain ⟨hb, hB⟩ := isUnit_fromBlocks_zero₁₂.mp h
  rw [inv_fromBlocks_zero₁₂_of_isUnit_iff _ _ _ (iff_of_true hb hB), inv_subsingleton]
  funext i
  cases i with
  | inl u => simp [Matrix.Module.smul_apply, Fintype.sum_sum_type]
  | inr i =>
    simp only [borderedMinors_apply, of_apply, Matrix.Module.smul_apply, Fintype.sum_sum_type,
      Finset.univ_unique, PUnit.default_eq_unit, fromBlocks_apply₂₁, Matrix.neg_apply,
      mul_diagonal, neg_smul, mul_smul, Finset.sum_neg_distrib, Finset.sum_singleton,
      fromBlocks_apply₂₂, add_comm, sub_eq_add_neg, elim_inr, smul_add, smul_neg]
    rw [Matrix.mul_apply, Finset.sum_smul, Finset.sum_add_distrib]
    simp only [of_apply, mul_smul, Finset.sum_neg_distrib]

/-- Solve the density-weighted system appearing in the inverse coordinate change.
The common density divides the response to the unscaled right hand side. -/
theorem inv_smul_principalMatrix_smul (ρ : R)
    (h : IsUnit (ρ • principalMatrix g (leaderAxis p)).det) (y : Unit ⊕ σ → V) :
    (ρ • principalMatrix g (leaderAxis p))⁻¹ • y =
      let t := (g.borderedMinors p p)⁻¹ʳ • y τ
      ρ⁻¹ʳ • Sum.elim (fun _ ↦ t)
        (g.borderedMinors⁻¹ • (fun i ↦ y (inr i) - timeLeaderCoeff p g i • t)) := by
  rw [det_smul, IsUnit.mul_iff, isUnit_pow_iff Fintype.card_ne_zero] at h
  let := h.1.invertible
  rw [Matrix.inv_smul _ ρ h.2, smul_assoc, Ring.inverse_invertible ρ,
    inv_principalMatrix_smul p g ((isUnit_iff_isUnit_det _).mpr h.2)]

end TauCeti.YangMillsJet
