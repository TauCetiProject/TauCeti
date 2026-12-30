/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.Transvection.Basic

/-!
# Upper transvections

This file records that an upper transvection belongs to the upper-triangular subgroup, and, over
any ring, to the upper-unitriangular subgroup. This lets upper transvections be used as elements
of the Borel subgroup `B` in the construction of the standard Tits system of `GLₙ₊₁`: they appear
when an element of `B` is factored as a product with a transvection at a simple root, and,
together with their conjugates by permutation matrices, in the proof that `B` and the permutation
matrices generate `GLₙ(k)`. The factorization is
`TauCeti.UpperTriangularGroup.exists_eq_mul_transvectionUnit`. As elements of the
upper-unitriangular group they detect its centre.

Over a commutative ring, `TauCeti.transvectionUnit_mem_upperUnitriangularCongruenceSubgroup_iff`
characterizes membership of any transvection `x_{ij}(a)` (`i ≠ j`) in the upper-unitriangular
congruence subgroup modulo an ideal `I` as `i < j ∨ a ∈ I`; this underlies the pro-`p` Iwahori
transvection criterion in
`TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation`. The same
condition characterizes membership in the upper-triangular congruence subgroup
(`TauCeti.transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff`).
-/

public section

open Matrix

namespace TauCeti

universe u v

variable {m : Type v} [Fintype m] [LinearOrder m] {R : Type u}

/-- A transvection `x_{ij}(c)` with `i < j` is upper triangular. -/
theorem transvectionUnit_mem_upperTriangularGroup [CommRing R] {i j : m} (hij : i < j) (c : R) :
    transvectionUnit hij.ne c ∈ upperTriangularGroup m R := by
  rw [UpperTriangularGroup.mem_iff, coe_transvectionUnit]
  exact Matrix.blockTriangular_transvection (le_of_lt hij) c

/-- For `i ≠ j`, an upper-triangular matrix is a product of one whose `(i, j)` entry vanishes and a
transvection at `(i, j)`. If `i > j`, the transvection is trivial. -/
theorem UpperTriangularGroup.exists_eq_mul_transvectionUnit [CommRing R] {i j : m} (hij : i ≠ j)
    {x : GL m R} (hx : x ∈ upperTriangularGroup m R) :
    ∃ y ∈ upperTriangularGroup m R, (y : Matrix m m R) i j = 0 ∧
      ∃ c : R, x = y * transvectionUnit hij c := by
  obtain hlt | hlt := hij.lt_or_gt.symm
  · exact ⟨x, hx, UpperTriangularGroup.mem_iff.1 hx hlt, 0, by rw [transvectionUnit_zero, mul_one]⟩
  let t := UpperTriangularGroup.diag ⟨x, hx⟩ i
  have ht : (t : R) = (x : Matrix m m R) i i := UpperTriangularGroup.diag_apply_val _ _
  let c : R := ↑t⁻¹ * (x : Matrix m m R) i j
  refine ⟨x * transvectionUnit hij (-c), (upperTriangularGroup m R).mul_mem hx
    (transvectionUnit_mem_upperTriangularGroup hlt _), ?_, c, ?_⟩
  · rw [Units.val_mul, coe_transvectionUnit_eq_one_add_single]
    exact Matrix.mul_one_add_single_neg_inv_mul_apply_eq_zero (x : Matrix m m R) ht.symm
  · rw [mul_assoc, ← transvectionUnit_add, neg_add_cancel, transvectionUnit_zero, mul_one]

/-- A transvection `e_ij(c) = 1 + c Eᵢⱼ` with `i < j` is upper unitriangular. -/
theorem transvectionUnit_mem_upperUnitriangularGroup [Ring R] {i j : m} (hij : i < j) (c : R) :
    transvectionUnit hij.ne c ∈ upperUnitriangularGroup m R := by
  rw [UpperUnitriangularGroup.mem_iff, coe_transvectionUnit_eq_one_add_single,
    isUpperUnitriangular_iff]
  refine ⟨fun a b hba ↦ ?_, fun k ↦ ?_⟩
  · have hab : ¬ (i = a ∧ j = b) := by
      rintro ⟨rfl, rfl⟩
      exact lt_asymm hij hba
    rw [Matrix.add_apply, Matrix.one_apply_ne hba.ne', Matrix.single_apply_of_ne (h := hab),
      add_zero]
  · rw [Matrix.add_apply, Matrix.one_apply_eq,
      Matrix.single_apply_of_ne
        (h := fun h : i = k ∧ j = k ↦ hij.ne (h.1.trans h.2.symm)), add_zero]

/-- A transvection `x_{ij}(a)` (`i ≠ j`) over a commutative ring lies in the upper-unitriangular
congruence subgroup modulo `I` iff `i < j` or `a ∈ I`. -/
theorem transvectionUnit_mem_upperUnitriangularCongruenceSubgroup_iff [CommRing R]
    {I : Ideal R} {i j : m} (hij : i ≠ j) (a : R) :
    transvectionUnit hij a ∈ upperUnitriangularCongruenceSubgroup m I ↔ i < j ∨ a ∈ I := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact Or.inl hlt
    · exact Or.inr (by
        simpa [coe_transvectionUnit_apply_same] using
          (mem_upperUnitriangularCongruenceSubgroup_iff.mp h).1 hgt)
  · rw [← map_mem_upperUnitriangularGroup_iff, map_transvectionUnit]
    rintro (hlt | ha)
    · exact transvectionUnit_mem_upperUnitriangularGroup hlt _
    · rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha, transvectionUnit_zero]
      exact one_mem _

/-- A transvection `x_{ij}(a)` (`i ≠ j`) over a commutative ring lies in the upper-triangular
congruence subgroup modulo `I` iff `i < j` or `a ∈ I`. -/
theorem transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff [CommRing R]
    {I : Ideal R} {i j : m} (hij : i ≠ j) (a : R) :
    transvectionUnit hij a ∈ upperTriangularCongruenceSubgroup m I ↔ i < j ∨ a ∈ I := by
  refine ⟨fun h ↦ hij.lt_or_gt.imp_right fun hgt ↦ ?_, fun h ↦
    upperUnitriangularCongruenceSubgroup_le_upperTriangularCongruenceSubgroup
      ((transvectionUnit_mem_upperUnitriangularCongruenceSubgroup_iff hij a).2 h)⟩
  simpa [coe_transvectionUnit_apply_same] using
    mem_upperTriangularCongruenceSubgroup_iff.1 h hgt

end TauCeti
