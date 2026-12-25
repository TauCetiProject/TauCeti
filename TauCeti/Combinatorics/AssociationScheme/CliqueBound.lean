/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import Mathlib.Tactic.LinearCombination

/-!
# The clique bound for a class of an association scheme

On a nonempty clique of class `i`, the primitive idempotent `E j` has constant diagonal and
constant off-diagonal entries. Its quadratic form on the all-ones vector gives the clique
inequality. For the empty clique this reduces to the eigenvalue bound `P_ji ≤ v_i`.

See Godsil, *Association Schemes*, Lemma 3.4.1, and Brouwer and Haemers, *Spectra of Graphs*,
§11.7, Exercise 3.
-/

public section

open Finset Matrix

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- Every clique `C` of class `i` satisfies `(|C| - 1)(-P_ji) ≤ v_i`. For `P_ji < 0` this gives
the size bound `|C| ≤ 1 - v_i / P_ji`. -/
theorem card_sub_one_mul_neg_eigenmatrix_apply_le_valency {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) {i j : Fin (d + 1)}
    {C : Finset X} (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → rel x y = i) :
    ((#C : ℝ) - 1) * -eigenmatrix rel E j i ≤ valency rel i := by
  obtain rfl | hne := C.eq_empty_or_nonempty
  · simpa using (le_abs_self _).trans (abs_eigenmatrix_apply_le_valency h hE j i)
  have hv : 0 ≤ valency rel i := by
    rw [valency_def]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hpsd := hE.posSemidef h j
  have hsum : 0 ≤ ∑ x : C, ∑ y : C, E j x y := by
    simpa only [submatrix_apply] using
      (hpsd.submatrix (fun x : C ↦ (x : X))).sum_entries_nonneg
  -- Each row has one diagonal entry and exactly |C| - 1 entries of class i.
  have hrow (x : C) : (∑ y : C, dualEigenmatrix rel E (rel x y) j) =
      (E j).trace + ((#C : ℝ) - 1) * dualEigenmatrix rel E i j := by
    have hoff (y : C) (hy : y ∈ univ.erase x) :
        dualEigenmatrix rel E (rel x y) j = dualEigenmatrix rel E i j := by
      rw [hC x x.property y y.property (fun he ↦ ne_of_mem_erase hy (Subtype.ext he.symm))]
    rw [← add_sum_erase _ _ (mem_univ x), sum_eq_card_nsmul hoff]
    simp only [h.rel_self, dualEigenmatrix_apply_zero_left h, card_erase_of_mem (mem_univ x),
      card_univ, Fintype.card_coe, nsmul_eq_mul, Nat.cast_sub hne.card_pos, Nat.cast_one]
  simp_rw [hE.apply_eq_dualEigenmatrix h j, ← Finset.mul_sum, hrow] at hsum
  have hX : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h.nonempty)
  have hcard : 0 < (#C : ℝ) := Nat.cast_pos.mpr hne.card_pos
  simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hsum
  have hrow_nonneg := (mul_nonneg_iff_of_pos_left hcard).mp
    ((mul_nonneg_iff_of_pos_left (inv_pos.mpr hX)).mp hsum)
  have htr := hpsd.trace_nonneg.lt_of_ne (hE.trace_ne_zero j).symm
  have hscaled : 0 ≤ (E j).trace *
      (valency rel i + ((#C : ℝ) - 1) * eigenmatrix rel E j i) := by
    calc
      0 ≤ valency rel i * ((E j).trace + ((#C : ℝ) - 1) *
          dualEigenmatrix rel E i j) := mul_nonneg hv hrow_nonneg
      _ = _ := by
        linear_combination -((#C : ℝ) - 1) * trace_mul_eigenmatrix_apply h hE j i
  have hbound := (mul_nonneg_iff_of_pos_left htr).mp hscaled
  simpa only [mul_neg, neg_le_iff_add_nonneg] using hbound

end TauCeti
