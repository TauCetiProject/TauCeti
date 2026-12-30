/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Commutator
public import Mathlib.RingTheory.Nilpotent.Defs
public import TauCeti.LinearAlgebra.Matrix.LDU
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree.WeightShift.Basic
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Algebra.Algebra.Quasiregular
import TauCeti.Algebra.Ring.Commutator
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Weight shifts and matrix inversion

Let `w : n → M` give a weight in an additive group to each index. If the set `S` of allowed
shifts is closed under addition and excludes zero, a matrix with shifts in `S` is nilpotent.
In particular, `g⁻¹ - 1` has shifts in `S` whenever `g - 1` does.

## Main results

* For linearly ordered weights with right invariant order, nonnegative shifts characterize block
  triangularity for the reversed weights. Positive shifts of the difference from the identity
  characterize block unitriangularity in
  `Matrix.hasWeightShift_Ioi_zero_sub_one_iff_blockUnitriangular`.
* `Matrix.HasWeightShift.isNilpotent` and `Matrix.HasWeightShift.isNilpotent_of_addLeftStrictMono`:
  strict monotonicity of either right or left translation makes positive shifts closed under
  addition, so the order-free nilpotency criterion applies.
* `Matrix.HasWeightShift.isNilpotent_of_zero_notMem`: nilpotency without an order on the weights.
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
theorem hasWeightShift_Ioi_zero_sub_one_iff_blockUnitriangular [AddGroupWithOne R] [DecidableEq n]
    [AddGroup M] [LinearOrder M] [AddRightStrictMono M] {X : Matrix n n R} :
    HasWeightShift w (Set.Ioi 0) (X - 1) ↔ X.BlockUnitriangular (OrderDual.toDual ∘ w) := by
  rw [blockUnitriangular_iff_forall_le]
  simp only [hasWeightShift_iff, Set.mem_Ioi, sub_pos, Matrix.sub_apply, sub_ne_zero,
    Function.comp_apply, OrderDual.toDual_le_toDual]
  exact ⟨fun h i j hij ↦ by_contra fun hne ↦ (h i j hne).not_ge hij,
    fun h i j hne ↦ lt_of_not_ge fun hle ↦ hne (h i j hle)⟩

section Shifts

variable [DecidableEq n]

section AddGroup

variable [AddGroup M]

variable [Fintype n]

/-- If `X - 1` and `Y - 1` shift the weight into an additively closed set, so does `X * Y - 1`. -/
theorem HasWeightShift.mul_sub_one [Ring R] {X Y : Matrix n n R}
    (hX : HasWeightShift w S (X - 1))
    (hY : HasWeightShift w S (Y - 1)) (hS : S + S ⊆ S) :
    HasWeightShift w S (X * Y - 1) := by
  rw [TauCeti.mul_sub_one_eq_add_add_mul]
  exact (hX.add hY).add ((hX.mul hY).mono hS)

end AddGroup

variable [AddGroup M] [Fintype n]

/-- A matrix with shifts in an additively closed set excluding zero is nilpotent. -/
theorem HasWeightShift.isNilpotent_of_zero_notMem [Semiring R] {X : Matrix n n R}
    (hX : HasWeightShift w S X) (hS : S + S ⊆ S) (h0 : 0 ∉ S) : IsNilpotent X := by
  let r (a b : M) := a - b ∈ S
  let _ : IsStrictOrder M r := {
    irrefl a := fun (ha : a - a ∈ S) ↦ h0 (sub_self a ▸ ha)
    trans a b c hab hbc := hS ⟨a - b, hab, b - c, hbc, sub_add_sub_cancel a b c⟩ }
  let _ := partialOrderOfSO r
  exact isNilpotent_of_weight_lt w (hasWeightShift_iff.mp hX)

section Ordered

variable [Preorder M]

/-- A matrix with positive weight shifts is nilpotent for a right-invariant strict order. -/
theorem HasWeightShift.isNilpotent [AddRightStrictMono M] [Semiring R] {X : Matrix n n R}
    (hX : HasWeightShift w S X) (hS : S ⊆ Set.Ioi 0) : IsNilpotent X :=
  (hX.mono hS).isNilpotent_of_zero_notMem
    (Set.add_subset_iff.mpr fun _ hx _ hy ↦ Right.add_pos hx hy) (lt_irrefl 0)

/-- A matrix with positive weight shifts is nilpotent when left translation preserves
strict order. -/
theorem HasWeightShift.isNilpotent_of_addLeftStrictMono [AddLeftStrictMono M] [Semiring R]
    {X : Matrix n n R}
    (hX : HasWeightShift w S X) (hS : S ⊆ Set.Ioi 0) : IsNilpotent X :=
  (hX.mono hS).isNilpotent_of_zero_notMem
    (Set.add_subset_iff.mpr fun _ hx _ hy ↦ Left.add_pos hx hy) (lt_irrefl 0)

end Ordered

variable [Ring R]

/-- If `g - 1` shifts the weight into an additively closed set excluding zero, so does `g⁻¹ - 1`. -/
theorem HasWeightShift.units_inv_sub_one {g : (Matrix n n R)ˣ}
    (hg : HasWeightShift w S ((g : Matrix n n R) - 1)) (hS : S + S ⊆ S)
    (h0 : 0 ∉ S) : HasWeightShift w S (((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) - 1) := by
  set X : Matrix n n R := (g : Matrix n n R) - 1 with hX
  obtain ⟨N, hN⟩ := (hg.isNilpotent_of_zero_notMem hS h0).neg
  have hinv : ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) = ∑ k ∈ Finset.range N, (-X) ^ k := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    have h := mul_neg_geom_sum (-X) N
    rwa [hN, sub_zero, sub_neg_eq_add, hX, add_sub_cancel] at h
  have heq : ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) - 1 =
      -X * ((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) := by
    rw [hX, neg_sub, sub_mul, one_mul, Units.mul_inv]
  rw [heq, hinv, Finset.mul_sum]
  refine HasWeightShift.sum fun k _ ↦ ?_
  rw [← pow_succ']
  exact hg.neg.pow_succ hS k

end Shifts

variable [Fintype n] [DecidableEq n] [AddCommGroup M] [Ring R]

/-- If both increments and their inverse increments shift into the respective additively closed
sets `S` and `T`, the commutator minus one shifts into `S + T`. -/
theorem HasWeightShift.commutator_sub_one {g h : (Matrix n n R)ˣ}
    (hg : HasWeightShift w S ((g : Matrix n n R) - 1))
    (hh : HasWeightShift w T ((h : Matrix n n R) - 1)) (hS : S + S ⊆ S) (hT : T + T ⊆ T)
    (hg' : HasWeightShift w S (((g⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) - 1))
    (hh' : HasWeightShift w T (((h⁻¹ : (Matrix n n R)ˣ) : Matrix n n R) - 1)) :
    HasWeightShift w (S + T) (((⁅g, h⁆ : (Matrix n n R)ˣ) : Matrix n n R) - 1) := by
  rw [Units.val_commutatorElement_sub_one_eq_mul_sub_mul]
  have hgs : S + T + S ⊆ S + T := by
    rw [add_right_comm]
    exact Set.add_subset_add_right hS
  have hht : S + T + T ⊆ S + T := by
    rw [add_assoc]
    exact Set.add_subset_add_left hT
  have hcomm := (hg.mul hh).sub (add_comm T S ▸ hh.mul hg)
  have mul_right {U V : Set M} {A B : Matrix n n R} (hA : HasWeightShift w U A)
      (hB : HasWeightShift w V (B - 1)) (hUV : U + V ⊆ U) : HasWeightShift w U (A * B) := by
    have h := ((hA.mul hB).mono hUV).add hA
    rwa [_root_.mul_sub_one, sub_add_cancel] at h
  exact mul_right (mul_right hcomm hg' hgs) hh' hht

end Matrix
