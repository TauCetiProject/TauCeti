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
import TauCeti.GroupTheory.PGroup.Basic

/-!
# Unitriangular groups as `p`-groups

Let `R` be a ring and `m` a finite index type, with a ranking of the indices in a linear order. For
a block unitriangular matrix `M`, the matrix `M - 1` is strictly block triangular, so its
`Fintype.card m`th power vanishes. Hence, if `p` is nilpotent in `R`, for instance for `R = ℤ/p²ℤ`,
a group of block unitriangular matrices is a `p`-group
(`TauCeti.isPGroup_of_forall_blockUnitriangular`). This applies to the block unitriangular group
`TauCeti.unitriangularSubgroup b R` over a commutative ring and to the upper-unitriangular group
`TauCeti.upperUnitriangularGroup m R` for a linearly ordered `m`.

If `R` has prime characteristic `p`, then, since `1` commutes with `M - 1`, the Frobenius identity
gives the exponent `M ^ p ^ Fintype.card m = 1`.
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
    [CharP R p] {M : Matrix m m R} (hM : M.IsUpperUnitriangular) : M ^ p ^ Fintype.card m = 1 :=
  ((blockUnitriangular_iff_isUpperUnitriangular strictMono_id).mpr hM).pow_eq_one

end Matrix

open Matrix

namespace TauCeti

variable {m R : Type*} [Fintype m]

/-- Let `p` be nilpotent in a ring `R`, for instance `R = ℤ/pⁿℤ` or `R` of characteristic `p`. A
group of invertible matrices over `R` which are all block upper unitriangular, for one ranking of
the indices, is a `p`-group. -/
theorem isPGroup_of_forall_blockUnitriangular [DecidableEq m] {α : Type*} [LinearOrder α]
    {b : m → α} [Ring R] {p : ℕ} (hp : IsNilpotent (p : R)) {U : Subgroup (GL m R)}
    (hU : ∀ g ∈ U, (g : Matrix m m R).BlockUnitriangular b) : IsPGroup p U := by
  have hpM : IsNilpotent (p : Matrix m m R) := by
    simpa only [map_natCast] using hp.map (scalar m)
  exact .of_isNilpotent_sub_one hpM fun g hg ↦
    isNilpotent_of_apply_eq_zero_of_le (b := b) fun i j hij ↦
      sub_eq_zero.mpr (blockUnitriangular_iff_forall_le.mp (hU g hg) i j hij)

/-- Over a commutative ring in which `p` is nilpotent, the block upper unitriangular matrices form a
`p`-group. -/
theorem isPGroup_unitriangularSubgroup [DecidableEq m] {α : Type*} [LinearOrder α] (b : m → α)
    [CommRing R] {p : ℕ} (hp : IsNilpotent (p : R)) : IsPGroup p (unitriangularSubgroup b R) :=
  isPGroup_of_forall_blockUnitriangular hp fun _ hg ↦ (mem_unitriangularSubgroup b).mp hg

/-- Over a ring in which `p` is nilpotent, the upper-unitriangular group is a `p`-group. -/
theorem isPGroup_upperUnitriangularGroup [LinearOrder m] [Ring R] {p : ℕ}
    (hp : IsNilpotent (p : R)) : IsPGroup p (upperUnitriangularGroup m R) :=
  isPGroup_of_forall_blockUnitriangular (b := id) hp fun _ hg ↦
    (blockUnitriangular_iff_isUpperUnitriangular strictMono_id).mpr
      (UpperUnitriangularGroup.mem_iff.mp hg)

end TauCeti
