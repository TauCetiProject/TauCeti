/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Discrepancy.Linear
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Countable
import TauCeti.MeasureTheory.Group.FundamentalDomain

/-!
# Determinant lower bounds for discrepancy

The absolute determinant of a nonempty square real matrix, raised to the reciprocal of its
size, is at most its linear discrepancy. Together with the rounding theorem, this gives the
Lovász–Spencer–Vesztergombi lower bound on hereditary discrepancy in terms of every square minor.

The volume argument uses integer translates of the body on which every row sum has absolute
value at most half the linear discrepancy. Rounding signs gives an integer approximation to
every real vector, so these translates cover the space. Their body's volume is therefore at
least the covolume of the integer lattice, namely one. Change of variables by the matrix gives
the determinant bound without losing an additional factor of two.

## References

* L. Lovász, J. Spencer and K. Vesztergombi, *Discrepancy of set-systems and matrices*,
  European J. Combin. 7 (1986), 151–160 (attribution).
* N. Bansal and A. Nikolov, *Discrepancy Theory: An Algorithmic and Geometric Perspective*,
  arXiv:2608.00140v1 (2026), Lemma 7.10 and Exercise 7.12. The periodic covering argument
  gives the sharper constant asked for in that exercise.
-/

public section

open Finset MeasureTheory Set
open scoped Pointwise

namespace Matrix

variable {ι V : Type*}

/-- The body of row errors at most half the linear discrepancy has volume at least one. -/
theorem one_le_volume_preimage_linearDiscrepancy [Finite ι] [Fintype V]
    (A : Matrix ι V ℝ) :
    1 ≤ volume (A.mulVecLin ⁻¹' Icc (fun _ : ι ↦ -A.linearDiscrepancy / 2)
      (fun _ ↦ A.linearDiscrepancy / 2)) := by
  classical
  let b := Pi.basisFun ℝ V
  let T := A.mulVecLin ⁻¹' Icc (fun _ : ι ↦ -A.linearDiscrepancy / 2)
    (fun _ ↦ A.linearDiscrepancy / 2)
  -- The covering lemma indexes translates by the `AddSubgroup` coercion of the lattice, whose
  -- `Countable` instance is not found through the `Submodule` one by reducible instance search.
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have hcov : ZSpan.fundamentalDomain b ⊆
      ⋃ z : (Submodule.span ℤ (Set.range b)).toAddSubgroup, z +ᵥ T := by
    intro w _
    obtain ⟨z, hz⟩ := A.exists_int_forall_abs_sum_mul_sub_le_linearDiscrepancy_div_two w
    have hmem : (fun j ↦ (z j : ℝ)) ∈ Submodule.span ℤ (Set.range b) := by
      exact (b.mem_span_iff_repr_mem ℤ _).2 fun j ↦ ⟨z j, by simp [b]⟩
    refine mem_iUnion.2 ⟨⟨_, hmem⟩, ?_⟩
    refine ⟨w - (fun j ↦ (z j : ℝ)), ?_, ?_⟩
    · exact ⟨fun i ↦ by simpa [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, neg_div]
          using (abs_le.1 (hz i)).1,
        fun i ↦ by simpa [T, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, neg_div]
          using (abs_le.1 (hz i)).2⟩
    · simp only [AddSubgroup.vadd_def, vadd_eq_add, add_sub_cancel]
  have h := (ZSpan.isAddFundamentalDomain' b volume).measure_le_of_subset_iUnion_vadd hcov
  have hb : Matrix.of b = 1 := by
    ext i j
    simp [b, Pi.basisFun_apply, Pi.single_apply, Matrix.one_apply, eq_comm]
  simpa [ZSpan.volume_fundamentalDomain, hb, T] using h

/-- The absolute determinant of a square real matrix is bounded by the linear discrepancy
raised to the number of columns. The empty matrix is included: both powers are one. -/
theorem abs_det_le_linearDiscrepancy_pow_card [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) : |A.det| ≤ A.linearDiscrepancy ^ Fintype.card V := by
  by_cases hA : A.det = 0
  · simpa [hA] using pow_nonneg A.linearDiscrepancy_nonneg (Fintype.card V)
  have hbox : volume (Icc (fun _ : V ↦ -A.linearDiscrepancy / 2)
      fun _ ↦ A.linearDiscrepancy / 2) = .ofReal (A.linearDiscrepancy ^ Fintype.card V) := by
    simp [Real.volume_Icc_pi, neg_div, ENNReal.ofReal_pow A.linearDiscrepancy_nonneg]
  have h := A.one_le_volume_preimage_linearDiscrepancy
  rw [Measure.addHaar_preimage_linearMap volume (by simpa using hA), Matrix.det_mulVecLin,
    hbox, ← ENNReal.ofReal_mul (abs_nonneg _), ENNReal.one_le_ofReal, abs_inv] at h
  simpa using (le_inv_mul_iff₀ (abs_pos.2 hA)).1 h

/-- **Volume bound** (Lovász–Spencer–Vesztergombi): for a nonempty square real matrix,
the absolute determinant raised to the reciprocal of the size is at most the linear
discrepancy. -/
theorem abs_det_rpow_le_linearDiscrepancy [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) :
    |A.det| ^ ((Fintype.card V : ℝ)⁻¹) ≤ A.linearDiscrepancy := by
  rw [Real.rpow_inv_le_iff_of_pos (abs_nonneg _) A.linearDiscrepancy_nonneg
    (Nat.cast_pos.2 Fintype.card_pos), Real.rpow_natCast]
  exact A.abs_det_le_linearDiscrepancy_pow_card

/-- **Determinant lower bound** (Lovász–Spencer–Vesztergombi): every nonempty square
submatrix bounds the hereditary discrepancy from below. The row and column selections may
repeat indices, in which case the determinant vanishes. -/
theorem abs_det_submatrix_rpow_div_two_le_hereditaryDiscrepancy [Finite ι] [Finite V]
    {κ : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (A : Matrix ι V ℝ) (f : κ → ι) (g : κ → V) :
    |(A.submatrix f g).det| ^ ((Fintype.card κ : ℝ)⁻¹) / 2 ≤
      A.hereditaryDiscrepancy := by
  have h := (A.submatrix f g).abs_det_rpow_le_linearDiscrepancy.trans
    (A.submatrix f g).linearDiscrepancy_le_two_mul_hereditaryDiscrepancy
  have hsub := A.hereditaryDiscrepancy_submatrix_le f g
  linarith

end Matrix
