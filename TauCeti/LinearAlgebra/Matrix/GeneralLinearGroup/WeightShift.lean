/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Submonoid.Units
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.Algebra.Order.UpperLower
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.RaisesDegree.WeightShift

/-!
# Subgroups of the general linear group cut out by a weight shift

Let `w : n → M` give a weight in an additive group to each index. For an additively closed
set `S`, the matrices `X` such that `X - 1` shifts the weight into `S` form a
submonoid. Its units are the invertible matrices `g` such that `g - 1` and `g⁻¹ - 1` shift the
weight into `S`. For abelian weights the commutator of the subgroups for two additively closed
sets `S` and `T` lies in the subgroup for `S + T`. If `0 ∉ S`, the condition on `g⁻¹` is automatic.

With `S = Set.Ici s` this is the filtration of a filtration-preserving matrix group by the amount
by which `g - 1` raises the weight. For linearly ordered weights with right-invariant
order and a commutative coefficient ring, the subgroup for `S = Set.Ici 0` is the parabolic
subgroup of the filtration. The positive shifts then give the block unitriangular subgroup.

## Main definitions and results

* `TauCeti.weightShiftSubmonoid`: the submonoid of the matrix ring.
* `TauCeti.weightShiftSubgroup`: the subgroup of its units.
* `TauCeti.mem_weightShiftSubgroup_iff_of_zero_notMem`: membership for additively closed sets
  excluding zero.
* `TauCeti.weightShiftSubgroup_Ici_zero_eq_blockTriangularGroup` and
  `TauCeti.weightShiftSubgroup_Ioi_zero_eq_unitriangularSubgroup`: for linearly ordered weights
  and a commutative ring, the two subgroups are the block triangular and unitriangular groups
  for the reverse order of the weights.
* `TauCeti.commutator_weightShiftSubgroup_le`: the commutator bound.
* `IsUpperSet.commutator_weightShiftSubgroup_Ici_zero_le`: the subgroup for `Set.Ici 0` normalizes
  the subgroup for an upper set `S` of nonnegative shifts.

## References

* P. Ziegler, *Graded and filtered fiber functors on Tannakian categories*, Proposition 4.24.
-/

public section

open Matrix
open scoped Pointwise commutatorElement

namespace TauCeti

variable {n M R : Type*} [Fintype n] [DecidableEq n] {w : n → M} {S T : Set M}

section AddGroup

variable [AddGroup M] [Ring R]

variable (w) in
/-- The matrices `X` such that `X - 1` shifts the weight `w` into the additively closed set `S`. -/
def weightShiftSubmonoid (S : Set M) (hS : S + S ⊆ S) :
    Submonoid (Matrix n n R) where
  carrier := {X | HasWeightShift w S (X - 1)}
  one_mem' := by simp
  mul_mem' hX hY := hX.mul_sub_one hY hS

/-- Membership in `weightShiftSubmonoid`. -/
@[simp]
theorem mem_weightShiftSubmonoid {hS : S + S ⊆ S} {X : Matrix n n R} :
    X ∈ weightShiftSubmonoid w S hS ↔ HasWeightShift w S (X - 1) :=
  Iff.rfl

variable (w) in
/-- The invertible matrices `g` such that `g - 1` and `g⁻¹ - 1` shift the weight `w` into the
additively closed set `S`. -/
def weightShiftSubgroup (S : Set M) (hS : S + S ⊆ S) :
    Subgroup (GL n R) :=
  (weightShiftSubmonoid w S hS).units

/-- The shift subgroup consists of the units of the shift submonoid. -/
theorem weightShiftSubgroup_eq_units (w : n → M) (S : Set M) (hS : S + S ⊆ S) :
    weightShiftSubgroup (R := R) w S hS = (weightShiftSubmonoid w S hS).units :=
  Subgroup.ext fun _ => Iff.rfl

/-- Membership in `weightShiftSubgroup`. -/
@[simp]
theorem mem_weightShiftSubgroup {hS : S + S ⊆ S} {g : GL n R} :
    g ∈ weightShiftSubgroup w S hS ↔ HasWeightShift w S ((g : Matrix n n R) - 1) ∧
      HasWeightShift w S (((g⁻¹ : GL n R) : Matrix n n R) - 1) :=
  Submonoid.mem_units_iff _ _

/-- For an additively closed set excluding zero, only the shift of `g - 1` needs to be checked. -/
theorem mem_weightShiftSubgroup_iff_of_zero_notMem {hS : S + S ⊆ S} (h : 0 ∉ S) {g : GL n R} :
    g ∈ weightShiftSubgroup w S hS ↔ HasWeightShift w S ((g : Matrix n n R) - 1) :=
  mem_weightShiftSubgroup.trans (and_iff_left_of_imp fun hg ↦ hg.units_inv_sub_one hS h)

/-- A smaller set of shifts gives a smaller subgroup. -/
theorem weightShiftSubgroup_mono {hS : S + S ⊆ S} {hT : T + T ⊆ T} (h : S ⊆ T) :
    weightShiftSubgroup (R := R) w S hS ≤ weightShiftSubgroup w T hT :=
  Submonoid.units_mono fun _ hX ↦
    mem_weightShiftSubmonoid.2 ((mem_weightShiftSubmonoid.1 hX).mono h)

end AddGroup

section BlockGroups

variable [AddGroup M] [LinearOrder M] [CommRing R]

/-- The nonnegative weight shifts give the block triangular group for the reversed weights. -/
theorem weightShiftSubgroup_Ici_zero_eq_blockTriangularGroup [AddRightMono M] (w : n → M) :
    weightShiftSubgroup (R := R) w (Set.Ici 0)
      (Set.add_subset_iff.mpr fun _ hx _ hy ↦ Right.add_nonneg hx hy) =
      blockTriangularGroup R (OrderDual.toDual ∘ w) := by
  have shift (X : Matrix n n R) :
      HasWeightShift w (Set.Ici 0) (X - 1) ↔ X.BlockTriangular (OrderDual.toDual ∘ w) := by
    rw [hasWeightShift_Ici_zero_iff_blockTriangular,
      BlockTriangular.sub_iff_left blockTriangular_one]
  apply Subgroup.ext
  intro g
  rw [mem_weightShiftSubgroup, shift, shift, mem_blockTriangularGroup_iff]
  exact and_iff_left_of_imp fun hg ↦ mem_blockTriangularGroup_iff.mp
    ((blockTriangularGroup R (OrderDual.toDual ∘ w)).inv_mem (mem_blockTriangularGroup_iff.mpr hg))

/-- The positive weight shifts give the block unitriangular group for the reversed weights. -/
theorem weightShiftSubgroup_Ioi_zero_eq_unitriangularSubgroup [AddRightStrictMono M] (w : n → M) :
    weightShiftSubgroup (R := R) w (Set.Ioi 0)
      (Set.add_subset_iff.mpr fun _ hx _ hy ↦ Right.add_pos hx hy) =
      unitriangularSubgroup (OrderDual.toDual ∘ w) R := by
  apply Subgroup.ext
  intro g
  rw [mem_weightShiftSubgroup_iff_of_zero_notMem (lt_irrefl 0),
    hasWeightShift_Ioi_zero_sub_one_iff_blockUnitriangular, mem_unitriangularSubgroup]

end BlockGroups

variable [AddCommGroup M] [Ring R]

/-- The commutator of the subgroups for additively closed sets `S` and `T` lies in the subgroup
for `S + T`. -/
theorem commutator_weightShiftSubgroup_le (hS : S + S ⊆ S) (hT : T + T ⊆ T) :
    ⁅weightShiftSubgroup (R := R) w S hS, weightShiftSubgroup (R := R) w T hT⁆ ≤
      weightShiftSubgroup (R := R) w (S + T)
        (by rw [add_add_add_comm]; exact Set.add_subset_add hS hT) := by
  rw [Subgroup.commutator_le]
  intro g hg h hh
  rw [mem_weightShiftSubgroup] at hg hh
  refine mem_weightShiftSubgroup.2 ⟨hg.1.commutator_sub_one hh.1 hS hT hg.2 hh.2, ?_⟩
  rw [commutatorElement_inv]
  exact add_comm T S ▸ hh.1.commutator_sub_one hg.1 hT hS hh.2 hg.2

variable [Preorder M] [IsOrderedAddMonoid M]

/-- The subgroup for `Set.Ici 0` normalizes the subgroup for any upper set `S` of nonnegative
shifts. -/
theorem _root_.IsUpperSet.commutator_weightShiftSubgroup_Ici_zero_le
    (hS : IsUpperSet S) (h0 : S ⊆ Set.Ici 0) :
    ⁅weightShiftSubgroup (R := R) w (Set.Ici 0)
      ((IsUpperSet.Ici 0).add_subset_of_subset_Ici subset_rfl),
      weightShiftSubgroup (R := R) w S (hS.add_subset_of_subset_Ici h0)⁆ ≤
      weightShiftSubgroup (R := R) w S (hS.add_subset_of_subset_Ici h0) :=
  (commutator_weightShiftSubgroup_le (w := w) (R := R)
    ((IsUpperSet.Ici 0).add_subset_of_subset_Ici subset_rfl)
    (hS.add_subset_of_subset_Ici h0)).trans <|
    weightShiftSubgroup_mono <|
    add_comm S (Set.Ici 0) ▸ hS.add_subset_of_subset_Ici subset_rfl

end TauCeti
