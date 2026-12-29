/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.FreeModule.Int.Relation

/-!
# Discriminants of lattice intersections

Let `Y` be a finite family of columns over a commutative ring and `L` a `ℤ`-submodule.
If the pairing given by `G` takes values in the image of `ℤ` on `L ∩ ℤ·Y`, the Gram
determinant of `Y` times the relative index squared also lies in the image of `ℤ`.
Over `ℚ`, if the Gram determinant is positive and the index is finite, the product is at
least one. This applies to the discriminant of `L ∩ ℤ·Y` when `G` is positive definite
and the columns of `Y` are independent.

## Main results

* `Submodule.exists_int_eq_det_mul_relIndex_sq` gives the integral discriminant product.
* `Submodule.one_le_det_mul_relIndex_sq_of_det_pos` bounds the product below by one for
  positive rational Gram determinants and finite index.
* `Submodule.one_le_det_mul_relIndex_sq` gives the bound for independent rational columns
  in a positive definite pairing.
-/

public section

open Matrix Module

namespace Submodule

variable {C n : Type*} [Fintype C] [Fintype n] [DecidableEq n]

/-- If the pairing given by `G` takes values in the image of `ℤ` on `L ∩ ℤ·Y`, then the Gram
determinant of the columns of `Y` times the relative index squared also lies in the image
of `ℤ`. For infinite index the relative index is zero. -/
theorem exists_int_eq_det_mul_relIndex_sq {R : Type*} [CommRing R] (L : Submodule ℤ (C → R))
    {G : Matrix C C R} (Y : Matrix C n R)
    (hL : ∀ v ∈ L ⊓ span ℤ (Set.range Y.col), ∀ w ∈ L ⊓ span ℤ (Set.range Y.col),
      ∃ d : ℤ, v ⬝ᵥ (G *ᵥ w) = d) :
    ∃ d : ℤ, (d : R) = (Yᵀ * G * Y).det *
      (L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup : R) ^ 2 := by
  by_cases hfin : L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup = 0
  · exact ⟨0, by simp [hfin]⟩
  obtain ⟨b, hb⟩ := L.exists_basis_comap_natAbs_det_eq_relIndex Y.col hfin
  let U := (Pi.basisFun ℤ n).toMatrix ((↑) ∘ b)
  have hU : U.det.natAbs = L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup := by
    simpa only [U, Basis.det_apply] using hb
  let A := U.map (Int.castRingHom R)
  let W := Y * A
  have hW (j : n) : W.col j ∈ L ⊓ span ℤ (Set.range Y.col) := by
    have hcol : W.col j = Fintype.linearCombination ℤ Y.col (b j : n → ℤ) := by
      ext i
      simp only [W, A, col_apply', Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom,
        U, Basis.toMatrix_apply, Function.comp_apply, Pi.basisFun_repr,
        Fintype.linearCombination_apply, Finset.sum_apply,
        zsmul_eq_mul, Pi.mul_apply, Pi.intCast_apply, mul_comm]
    rw [hcol, ← Fintype.range_linearCombination]
    exact ⟨(b j).property, ⟨b j, rfl⟩⟩
  choose a ha using fun i j ↦ hL (W.col i) (hW i) (W.col j) (hW j)
  let B : Matrix n n ℤ := of a
  have hB : B.map (Int.castRingHom R) = Wᵀ * G * W := by
    ext i j
    have hentry := ha i j
    rw [← col_mul_eq_mulVec_col] at hentry
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simpa only [B, map_apply, of_apply, Int.coe_castRingHom, transpose_apply, col_apply',
      dotProduct] using hentry.symm
  have hAdet : (U.det : R) = A.det := (Int.castRingHom R).map_det U
  have hA : A.det ^ 2 =
      (L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup : R) ^ 2 := by
    have hsq : U.det ^ 2 = (U.det.natAbs : ℤ) ^ 2 := by rw [Int.natCast_natAbs, sq_abs]
    rw [← hAdet, ← Int.cast_pow, hsq, Int.cast_pow, Int.cast_natCast, hU]
  refine ⟨B.det, ?_⟩
  calc
    (B.det : R) = (B.map (Int.castRingHom R)).det := (Int.castRingHom R).map_det B
    _ = (Wᵀ * G * W).det := congrArg det hB
    _ = (Aᵀ * (Yᵀ * G * Y) * A).det := by simp only [W, transpose_mul, Matrix.mul_assoc]
    _ = (Yᵀ * G * Y).det * A.det ^ 2 := by
      rw [det_mul, det_mul, det_transpose]
      ring
    _ = _ := by rw [hA]

/-- If the rational Gram determinant of `Y` is positive, the pairing is integral on
`L ∩ ℤ·Y`, and the intersection has finite index in `ℤ·Y`, then the Gram determinant
times the relative index squared is at least one. -/
theorem one_le_det_mul_relIndex_sq_of_det_pos (L : Submodule ℤ (C → ℚ)) {G : Matrix C C ℚ}
    {Y : Matrix C n ℚ} (hdet : 0 < (Yᵀ * G * Y).det)
    (hL : ∀ v ∈ L ⊓ span ℤ (Set.range Y.col), ∀ w ∈ L ⊓ span ℤ (Set.range Y.col),
      ∃ d : ℤ, v ⬝ᵥ (G *ᵥ w) = d)
    (hfin : L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup ≠ 0) :
    1 ≤ (Yᵀ * G * Y).det *
      (L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup : ℚ) ^ 2 := by
  obtain ⟨d, hd⟩ := L.exists_int_eq_det_mul_relIndex_sq Y hL
  have hindex :
      0 < (L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup : ℚ) := by
    exact_mod_cast Nat.pos_of_ne_zero hfin
  have hpos : (0 : ℚ) < d := hd.symm ▸ mul_pos hdet (pow_pos hindex _)
  have hdpos : 0 < d := by exact_mod_cast hpos
  rw [← hd]
  exact_mod_cast Int.add_one_le_iff.mpr hdpos

/-- The discriminant of `L ∩ ℤ·Y` is at least one when the pairing is positive definite,
its restriction to the intersection is integral, the columns of `Y` are independent, and the
intersection has finite index in `ℤ·Y`. -/
theorem one_le_det_mul_relIndex_sq (L : Submodule ℤ (C → ℚ)) {G : Matrix C C ℚ}
    (hG : G.PosDef) {Y : Matrix C n ℚ} (hY : LinearIndependent ℚ Y.col)
    (hL : ∀ v ∈ L ⊓ span ℤ (Set.range Y.col), ∀ w ∈ L ⊓ span ℤ (Set.range Y.col),
      ∃ d : ℤ, v ⬝ᵥ (G *ᵥ w) = d)
    (hfin : L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup ≠ 0) :
    1 ≤ (Yᵀ * G * Y).det *
      (L.toAddSubgroup.relIndex (span ℤ (Set.range Y.col)).toAddSubgroup : ℚ) ^ 2 := by
  refine L.one_le_det_mul_relIndex_sq_of_det_pos ?_ hL hfin
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (hG.conjTranspose_mul_mul_same (mulVec_injective_iff.mpr hY)).det_pos

end Submodule
