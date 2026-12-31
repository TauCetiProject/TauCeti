/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.GroupTheory.PGroup
public import Mathlib.LinearAlgebra.Matrix.CharP
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.Basic

/-!
# Unitriangular groups in prime characteristic

Let `R` be a ring of prime characteristic `p` and `m` a finite index type, with a ranking of the
indices in a linear order. For a block unitriangular matrix `M`, the matrix `M - 1` is strictly
block triangular, so its `Fintype.card m`th power vanishes; since `1` commutes with `M - 1`, the
Frobenius identity then gives `M ^ p ^ Fintype.card m = 1`. Hence the block unitriangular group
`TauCeti.unitriangularSubgroup b R` over a commutative ring is a `p`-group, and so is the
upper-unitriangular group `TauCeti.upperUnitriangularGroup m R` for a linearly ordered `m`.
-/

public section

namespace Matrix

variable {m R : Type*} [Fintype m]

/-- A block unitriangular `m × m` matrix over a ring of prime characteristic `p` has order dividing
`p ^ Fintype.card m`. -/
theorem BlockUnitriangular.pow_eq_one [DecidableEq m] {α : Type*} [LinearOrder α] [Ring R] {p : ℕ}
    [hp : Fact p.Prime] [CharP R p] {b : m → α} {M : Matrix m m R}
    (hM : M.BlockUnitriangular b) : M ^ p ^ Fintype.card m = 1 := by
  -- the characteristic of the matrix ring is only available over a nonempty index type
  cases isEmpty_or_nonempty m
  · exact Subsingleton.elim _ _
  have hnil : (M - 1) ^ p ^ Fintype.card m = 0 :=
    pow_eq_zero_of_le (Nat.lt_pow_self hp.out.one_lt).le
      (pow_card_eq_zero_of_apply_eq_zero_of_le fun i j hij ↦
        sub_eq_zero.mpr (blockUnitriangular_iff_forall_le.mp hM i j hij))
  rw [← add_sub_cancel 1 M, add_pow_char_pow_of_commute p (Fintype.card m) (Commute.one_left _),
    one_pow, hnil, add_zero]

/-- An upper-unitriangular `m × m` matrix over a ring of prime characteristic `p` has order
dividing `p ^ Fintype.card m`. -/
theorem IsUpperUnitriangular.pow_eq_one [LinearOrder m] [Ring R] {p : ℕ} [Fact p.Prime]
    [CharP R p] {M : Matrix m m R} (hM : M.IsUpperUnitriangular) : M ^ p ^ Fintype.card m = 1 := by
  obtain ⟨htri, hdiag⟩ := (isUpperUnitriangular_def _).mp hM
  refine BlockUnitriangular.pow_eq_one (b := id) (blockUnitriangular_iff.mpr ⟨htri, ?_⟩)
  rintro i _ rfl
  rw [id_eq, hdiag, one_apply_eq]

end Matrix

namespace TauCeti

variable {m R : Type*} [Fintype m]

/-- Over a commutative ring of prime characteristic `p`, the block upper unitriangular matrices form
a `p`-group. -/
theorem isPGroup_unitriangularSubgroup [DecidableEq m] {α : Type*} [LinearOrder α] (b : m → α)
    [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] :
    IsPGroup p (unitriangularSubgroup b R) := fun g ↦
  ⟨Fintype.card m, Subtype.ext (Units.ext (by
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    exact ((mem_unitriangularSubgroup b).mp g.property).pow_eq_one))⟩

/-- Over a ring of prime characteristic `p`, the upper-unitriangular group is a `p`-group. -/
theorem isPGroup_upperUnitriangularGroup [LinearOrder m] [Ring R] {p : ℕ} [Fact p.Prime]
    [CharP R p] : IsPGroup p (upperUnitriangularGroup m R) := fun g ↦
  ⟨Fintype.card m, Subtype.ext (Units.ext (by
    rw [Subgroup.coe_pow, Units.val_pow_eq_pow_val]
    exact (UpperUnitriangularGroup.isUpperUnitriangular g).pow_eq_one))⟩

end TauCeti
