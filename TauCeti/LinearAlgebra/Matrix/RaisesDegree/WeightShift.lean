/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.Algebra.Order.UpperLower
public import TauCeti.LinearAlgebra.Matrix.LDU
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree.WeightShift.Basic
import Mathlib.Algebra.Order.Group.OrderIso
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Algebra.Quasiregular
import TauCeti.Algebra.Ring.Commutator
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Weight shifts in an ordered group

Let `w : n → M` give a weight in an ordered group to each index. For a set `S` of positive elements
a matrix which shifts the weight into `S` (`Matrix.HasWeightShift`) is nilpotent, and if `S` is
moreover an upper set, `g⁻¹ - 1` shifts the weight into `S` whenever `g - 1` does.

## Main results

* For linearly ordered weights with right invariant order, nonnegative shifts characterize block
  triangularity for the reversed weights. Positive shifts of the difference from the identity
  characterize block unitriangularity.
* `Matrix.HasWeightShift.isNilpotent` and `Matrix.HasWeightShift.isNilpotent_of_addLeftMono`:
  a matrix with positive shifts is nilpotent under right strict or left order invariance.
* `Matrix.HasWeightShift.units_inv_sub_one`: passage to the inverse.
* `Matrix.HasWeightShift.commutator_sub_one`: the weight shifts of a commutator.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, Proposition 4.24.
-/

public section

open scoped Pointwise commutatorElement

namespace Matrix

variable {n M R : Type*} {w : n → M} {S T : Set M}

/-- Nonnegative weight shifts are equivalent to block triangularity for the reversed weights. -/
theorem hasWeightShift_Ici_zero_iff_blockTriangular [Zero R] [AddGroup M] [LinearOrder M]
    [AddRightMono M] {X : Matrix n n R} :
    HasWeightShift w (Set.Ici 0) X ↔ X.BlockTriangular (OrderDual.toDual ∘ w) := by
  simp only [hasWeightShift_iff, Set.mem_Ici, sub_nonneg, BlockTriangular,
    Function.comp_apply, OrderDual.toDual_lt_toDual]
  exact ⟨fun h i j hij ↦ by_contra fun hne ↦ (h i j hne).not_gt hij,
    fun h i j hne ↦ le_of_not_gt fun hlt ↦ hne (h hlt)⟩

/-- The difference from the identity has positive weight shifts exactly when the matrix is block
unitriangular for the reversed weights. -/
theorem hasWeightShift_Ioi_zero_iff_blockUnitriangular [AddGroupWithOne R] [DecidableEq n]
    [AddGroup M] [LinearOrder M] [AddRightStrictMono M] {X : Matrix n n R} :
    HasWeightShift w (Set.Ioi 0) (X - 1) ↔ X.BlockUnitriangular (OrderDual.toDual ∘ w) := by
  rw [blockUnitriangular_iff_forall_le]
  simp only [hasWeightShift_iff, Set.mem_Ioi, sub_pos, Matrix.sub_apply, sub_ne_zero,
    Function.comp_apply, OrderDual.toDual_le_toDual]
  exact ⟨fun h i j hij ↦ by_contra fun hne ↦ (h i j hne).not_ge hij,
    fun h i j hne ↦ lt_of_not_ge fun hle ↦ hne (h i j hle)⟩

section Ordered

variable [DecidableEq n]

section AddGroup

variable [AddGroup M] [Preorder M]

/-- If `X - 1` has nonnegative weight shifts, so has `X`. -/
theorem HasWeightShift.of_sub_one [AddGroupWithOne R] {X : Matrix n n R}
    (hX : HasWeightShift w S (X - 1)) (hS : S ⊆ Set.Ici 0) : HasWeightShift w (Set.Ici 0) X :=
  sub_add_cancel X 1 ▸ (hX.mono hS).add (hasWeightShift_one w Set.self_mem_Ici)

variable [Fintype n]

/-- A matrix with positive weight shifts is nilpotent for a right-invariant strict order. -/
theorem HasWeightShift.isNilpotent [AddRightStrictMono M] [Semiring R] {X : Matrix n n R}
    (hX : HasWeightShift w S X) (hS : S ⊆ Set.Ioi 0) : IsNilpotent X :=
  isNilpotent_of_weight_lt (OrderDual.toDual ∘ w) fun i j h ↦
    OrderDual.toDual_lt_toDual.mpr (sub_pos.mp (hS (hasWeightShift_iff.mp hX i j h)))

variable [AddLeftMono M]

/-- A matrix with positive weight shifts is nilpotent when left translation preserves order. -/
theorem HasWeightShift.isNilpotent_of_addLeftMono [Semiring R] {X : Matrix n n R}
    (hX : HasWeightShift w S X) (hS : S ⊆ Set.Ioi 0) : IsNilpotent X := by
  -- The negated weights increase along every nonzero entry.
  refine isNilpotent_of_weight_lt (fun i ↦ -w i) fun i j h ↦ ?_
  have hlt : w i + -w i < w i + -w j := by
    rw [add_neg_cancel, ← sub_eq_add_neg]
    exact hS (hasWeightShift_iff.mp hX i j h)
  exact (OrderIso.addLeft (w i)).lt_iff_lt.mp hlt

variable [Ring R]

/-- If `X - 1` and `Y - 1` shift the weight into an upper set of nonnegative elements, so does
`X * Y - 1`. -/
theorem HasWeightShift.mul_sub_one {X Y : Matrix n n R} (hX : HasWeightShift w S (X - 1))
    (hY : HasWeightShift w S (Y - 1)) (hS : IsUpperSet S) (h0 : S ⊆ Set.Ici 0) :
    HasWeightShift w S (X * Y - 1) := by
  rw [TauCeti.mul_sub_one_eq_add_add_mul]
  exact (hX.add hY).add ((hX.mul hY).mono (hS.add_subset_of_subset_Ici h0))

/-- If `g - 1` shifts the weight into an upper set of positive elements, so does `g⁻¹ - 1`. -/
theorem HasWeightShift.units_inv_sub_one {g : (Matrix n n R)ˣ}
    (hg : HasWeightShift w S ((g : Matrix n n R) - 1)) (hS : IsUpperSet S)
    (h0 : S ⊆ Set.Ioi 0) : HasWeightShift w S (((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) - 1) := by
  have hI : S ⊆ Set.Ici 0 := h0.trans Set.Ioi_subset_Ici_self
  set X : Matrix n n R := (g : Matrix n n R) - 1 with hX
  obtain ⟨N, hN⟩ := (hg.isNilpotent_of_addLeftMono h0).neg
  have hsum : HasWeightShift w (Set.Ici 0) (∑ k ∈ Finset.range N, (-X) ^ k) :=
    HasWeightShift.sum fun k _ ↦ (hg.neg.mono hI).pow Set.self_mem_Ici
      ((IsUpperSet.Ici 0).add_subset_of_subset_Ici subset_rfl) k
  have hinv : ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) = ∑ k ∈ Finset.range N, (-X) ^ k := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    have h := mul_neg_geom_sum (-X) N
    rwa [hN, sub_zero, sub_neg_eq_add, hX, add_sub_cancel] at h
  have : ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) - 1 =
      -X * ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) := by
    rw [hX, neg_sub, sub_mul, one_mul, Units.mul_inv]
  rw [this, hinv]
  exact (hg.neg.mul hsum).mono (hS.add_subset_of_subset_Ici subset_rfl)

end AddGroup

variable [Fintype n] [AddCommGroup M] [Preorder M] [IsOrderedAddMonoid M] [Ring R]

/-- Let `T` be an upper set. If `g - 1` and `h - 1` shift the weight into `S` and `T`, and `g⁻¹` and
`h⁻¹` have nonnegative weight shifts, then `⁅g, h⁆ - 1` shifts the weight into `S + T`. -/
theorem HasWeightShift.commutator_sub_one {g h : (Matrix n n R)ˣ}
    (hg : HasWeightShift w S ((g : Matrix n n R) - 1))
    (hh : HasWeightShift w T ((h : Matrix n n R) - 1)) (hT : IsUpperSet T)
    (hg' : HasWeightShift w (Set.Ici 0) ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R))
    (hh' : HasWeightShift w (Set.Ici 0) ((h⁻¹ : (Matrix n n R)ˣ) : Matrix n n R)) :
    HasWeightShift w (S + T) (((⁅g, h⁆ : (Matrix n n R)ˣ) : Matrix n n R) - 1) := by
  have hST : IsUpperSet (S + T) := hT.add_left
  have habs := hST.add_subset_of_subset_Ici (T := Set.Ici (0 : M)) subset_rfl
  rw [Units.commutator_sub_one_eq_mul_sub_mul]
  exact ((((hg.mul hh).sub (add_comm T S ▸ hh.mul hg)).mul hg').mono habs |>.mul hh').mono habs

end Ordered

end Matrix
