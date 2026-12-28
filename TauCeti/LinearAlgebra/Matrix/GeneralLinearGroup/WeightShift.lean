/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree.WeightShift

/-!
# Subgroups of the general linear group cut out by a weight shift

Let `w : n → M` give a weight in an ordered group to each index. For an upper set `S` of
nonnegative elements, the matrices `X` such that `X - 1` shifts the weight into `S` form a
submonoid. Its units are the invertible matrices `g` such that `g - 1` and `g⁻¹ - 1` shift the
weight into `S`. If `M` is abelian, the commutator of the subgroups for `S` and `T` lies in the
subgroup for `S + T`. If the elements of `S` are positive, the condition on `g⁻¹` is automatic.

With `S = Set.Ici s` this is the filtration of a filtration-preserving matrix group by the amount
by which `g - 1` raises the weight. The subgroup for `S = Set.Ici 0` is the parabolic subgroup of
the filtration. For linearly ordered weights and commutative coefficients, the positive shifts
give the block unitriangular subgroup.

## Main definitions and results

* `TauCeti.weightShiftSubmonoid`: the submonoid of the matrix ring.
* `TauCeti.weightShiftSubgroup`: the subgroup of its units.
* `TauCeti.mem_weightShiftSubgroup_iff_of_subset_Ioi`: membership for positive shifts.
* `TauCeti.weightShiftSubgroup_Ici_zero_eq_blockTriangularGroup` and
  `TauCeti.weightShiftSubgroup_Ioi_zero_eq_unitriangularSubgroup`: for linearly ordered weights
  and a commutative ring, the two subgroups are the block triangular and unitriangular groups
  for the reverse order of the weights.
* `TauCeti.commutator_weightShiftSubgroup_le`: the commutator bound.
* `TauCeti.commutator_weightShiftSubgroup_Ici_zero_le`: the subgroup for `Set.Ici 0` normalizes
  the subgroup for `S`.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, Proposition 4.24.
-/

public section

open Matrix
open scoped Pointwise commutatorElement

namespace TauCeti

variable {n M R : Type*} [Fintype n] [DecidableEq n] {w : n → M} {S T : Set M}

section AddGroup

variable [AddGroup M] [Preorder M] [AddLeftMono M] [Ring R]

variable (w) in
/-- The matrices `X` such that `X - 1` shifts the weight `w` into the upper set `S` of nonnegative
elements. -/
def weightShiftSubmonoid (S : Set M) (hS : IsUpperSet S) (h0 : S ⊆ Set.Ici 0) :
    Submonoid (Matrix n n R) where
  carrier := {X | HasWeightShift w S (X - 1)}
  one_mem' := by simp
  mul_mem' hX hY := hX.mul_sub_one hY hS h0

/-- Membership in `weightShiftSubmonoid`. -/
@[simp]
theorem mem_weightShiftSubmonoid {hS : IsUpperSet S} {h0 : S ⊆ Set.Ici 0} {X : Matrix n n R} :
    X ∈ weightShiftSubmonoid w S hS h0 ↔ HasWeightShift w S (X - 1) :=
  Iff.rfl

variable (w) in
/-- The invertible matrices `g` such that `g - 1` and `g⁻¹ - 1` shift the weight `w` into the upper
set `S` of nonnegative elements. -/
def weightShiftSubgroup (S : Set M) (hS : IsUpperSet S) (h0 : S ⊆ Set.Ici 0) :
    Subgroup (GL n R) :=
  (weightShiftSubmonoid w S hS h0).units

/-- Membership in `weightShiftSubgroup`. -/
@[simp]
theorem mem_weightShiftSubgroup {hS : IsUpperSet S} {h0 : S ⊆ Set.Ici 0} {g : GL n R} :
    g ∈ weightShiftSubgroup w S hS h0 ↔ HasWeightShift w S ((g : Matrix n n R) - 1) ∧
      HasWeightShift w S (((g⁻¹ : GL n R) : Matrix n n R) - 1) :=
  Submonoid.mem_units_iff _ _

/-- For a set `S` of positive shifts, membership in `weightShiftSubgroup` is a condition on `g - 1`
only. -/
theorem mem_weightShiftSubgroup_iff_of_subset_Ioi {hS : IsUpperSet S}
    {h0 : S ⊆ Set.Ici 0} (h : S ⊆ Set.Ioi 0) {g : GL n R} :
    g ∈ weightShiftSubgroup w S hS h0 ↔ HasWeightShift w S ((g : Matrix n n R) - 1) :=
  mem_weightShiftSubgroup.trans (and_iff_left_of_imp fun hg ↦ hg.units_inv_sub_one hS h)

/-- A smaller set of shifts gives a smaller subgroup. -/
theorem weightShiftSubgroup_mono {hS : IsUpperSet S} {h0 : S ⊆ Set.Ici 0} {hT : IsUpperSet T}
    {h0' : T ⊆ Set.Ici 0} (h : S ⊆ T) :
    weightShiftSubgroup (R := R) w S hS h0 ≤ weightShiftSubgroup w T hT h0' :=
  Submonoid.units_mono fun _ hX ↦
    mem_weightShiftSubmonoid.2 ((mem_weightShiftSubmonoid.1 hX).mono h)

end AddGroup

section BlockGroups

variable [AddGroup M] [LinearOrder M] [AddLeftMono M] [AddRightStrictMono M] [CommRing R]

/-- The nonnegative weight shifts give the block triangular group for the reversed weights. -/
theorem weightShiftSubgroup_Ici_zero_eq_blockTriangularGroup (w : n → M) :
    weightShiftSubgroup (R := R) w (Set.Ici 0) (IsUpperSet.Ici 0) subset_rfl =
      blockTriangularGroup R (OrderDual.toDual ∘ w) := by
  have := addRightMono_of_addRightStrictMono M
  have shift (X : Matrix n n R) :
      HasWeightShift w (Set.Ici 0) (X - 1) ↔ X.BlockTriangular (OrderDual.toDual ∘ w) := by
    rw [← BlockTriangular.sub_iff_left blockTriangular_one]
    simp only [hasWeightShift_iff, Set.mem_Ici, sub_nonneg, BlockTriangular,
      Function.comp_apply, OrderDual.toDual_lt_toDual]
    exact forall₂_congr fun _ _ ↦ by
      rw [← not_lt]
      exact ⟨fun h hbad ↦ by_contra fun hne ↦ h hne hbad,
        fun h hne hbad ↦ hne (h hbad)⟩
  apply Subgroup.ext
  intro g
  rw [mem_weightShiftSubgroup, shift, shift, mem_blockTriangularGroup_iff]
  exact and_iff_left_of_imp fun hg ↦ mem_blockTriangularGroup_iff.mp
    ((blockTriangularGroup R (OrderDual.toDual ∘ w)).inv_mem (mem_blockTriangularGroup_iff.mpr hg))

/-- The positive weight shifts give the block unitriangular group for the reversed weights. -/
theorem weightShiftSubgroup_Ioi_zero_eq_unitriangularSubgroup (w : n → M) :
    weightShiftSubgroup (R := R) w (Set.Ioi 0) (IsUpperSet.Ioi 0) Set.Ioi_subset_Ici_self =
      unitriangularSubgroup (OrderDual.toDual ∘ w) R := by
  apply Subgroup.ext
  intro g
  rw [mem_weightShiftSubgroup_iff_of_subset_Ioi subset_rfl, mem_unitriangularSubgroup,
    blockUnitriangular_iff_forall_le]
  simp only [hasWeightShift_iff, Set.mem_Ioi, sub_pos, Matrix.sub_apply, sub_ne_zero,
    Function.comp_apply, OrderDual.toDual_le_toDual]
  exact forall₂_congr fun _ _ ↦ by
    rw [← not_le]
    exact ⟨fun h hbad ↦ by_contra fun hne ↦ h hne hbad,
      fun h hne hbad ↦ hne (h hbad)⟩

end BlockGroups

variable [AddCommGroup M] [Preorder M] [IsOrderedAddMonoid M] [Ring R]

/-- The commutator of the subgroups for the shifts `S` and `T` lies in the subgroup for `S + T`. -/
theorem commutator_weightShiftSubgroup_le (hS : IsUpperSet S) (h0 : S ⊆ Set.Ici 0)
    (hT : IsUpperSet T) (h0' : T ⊆ Set.Ici 0) :
    ⁅weightShiftSubgroup (R := R) w S hS h0, weightShiftSubgroup (R := R) w T hT h0'⁆ ≤
      weightShiftSubgroup (R := R) w (S + T) hT.add_left
        ((hS.add_subset_of_subset_Ici h0').trans h0) := by
  rw [Subgroup.commutator_le]
  intro g hg h hh
  rw [mem_weightShiftSubgroup] at hg hh
  have hg' := hg.2.of_sub_one h0
  have hh' := hh.2.of_sub_one h0'
  refine mem_weightShiftSubgroup.2 ⟨hg.1.commutator_sub_one hh.1 hT hg' hh', ?_⟩
  rw [commutatorElement_inv]
  exact add_comm T S ▸ hh.1.commutator_sub_one hg.1 hS hh' hg'

/-- The subgroup for the shifts `Set.Ici 0` normalizes the subgroup for `S`: their commutator lies
in the subgroup for `S`. -/
theorem commutator_weightShiftSubgroup_Ici_zero_le (hS : IsUpperSet S) (h0 : S ⊆ Set.Ici 0) :
    ⁅weightShiftSubgroup (R := R) w (Set.Ici 0) (IsUpperSet.Ici 0) subset_rfl,
      weightShiftSubgroup (R := R) w S hS h0⁆ ≤ weightShiftSubgroup (R := R) w S hS h0 :=
  (commutator_weightShiftSubgroup_le _ _ hS h0).trans <| weightShiftSubgroup_mono <|
    add_comm S (Set.Ici 0) ▸ hS.add_subset_of_subset_Ici subset_rfl

end TauCeti
