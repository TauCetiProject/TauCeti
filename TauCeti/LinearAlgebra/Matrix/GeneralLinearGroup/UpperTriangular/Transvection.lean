/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Congruence
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection.Conjugation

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
(`TauCeti.transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff`). If `I` lies in the Jacobson
radical, a transvection at any position off the diagonal splits off from an element of this subgroup
(`TauCeti.exists_eq_mul_transvectionUnit_of_mem_upperTriangularCongruenceSubgroup`).

Conjugating `x_{ij}(c)` by an upper-triangular matrix multiplies its `(i, j)` entry by a ratio of
diagonal entries (`TauCeti.UpperTriangularGroup.coe_inv_mul_transvectionUnit_mul_apply_same`).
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

/-- For `b` upper triangular with diagonal `t` and `i ≠ j`, the entry of `b⁻¹ x_{ij}(c) b` at
`(i, j)` is `tᵢ⁻¹ c tⱼ`. -/
theorem UpperTriangularGroup.coe_inv_mul_transvectionUnit_mul_apply_same [CommRing R] {i j : m}
    (hij : i ≠ j) (b : upperTriangularGroup m R) (c : R) :
    (((b : GL m R)⁻¹ * transvectionUnit hij c * b : GL m R) : Matrix m m R) i j =
      ((diag b i)⁻¹ : Rˣ) * c * diag b j := by
  have hi : (((b : GL m R)⁻¹ : GL m R) : Matrix m m R) i i = ((diag b i)⁻¹ : Rˣ) := by
    rw [← Subgroup.coe_inv, ← diag_apply_val, map_inv, Pi.inv_apply]
  rw [TauCeti.coe_inv_mul_transvectionUnit_mul_apply, one_apply_ne hij, zero_add, hi,
    diag_apply_val]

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

/-- Let `I` be an ideal in the Jacobson radical and let `a ≠ b`. An element of the upper-triangular
congruence subgroup modulo `I` is the product of an element of this subgroup whose entry at
`(a, b)` vanishes and a transvection `x_{ab}(c)`. -/
theorem exists_eq_mul_transvectionUnit_of_mem_upperTriangularCongruenceSubgroup [CommRing R]
    {I : Ideal R} (hI : I ≤ Ring.jacobson R) {a b : m} (hab : a ≠ b) {g : GL m R}
    (hg : g ∈ upperTriangularCongruenceSubgroup m I) :
    ∃ y ∈ upperTriangularCongruenceSubgroup m I, y a b = 0 ∧
      ∃ c, g = y * transvectionUnit hab c := by
  obtain ⟨e, he⟩ := isUnit_diag_of_mem_upperTriangularCongruenceSubgroup hI hg a
  refine ⟨g * transvectionUnit hab (-(↑e⁻¹ * g a b)), mul_mem hg ?_, ?_, ↑e⁻¹ * g a b, ?_⟩
  · refine (transvectionUnit_mem_upperTriangularCongruenceSubgroup_iff hab _).2 ?_
    exact hab.lt_or_gt.imp_right fun h ↦ neg_mem
      (Ideal.mul_mem_left _ _ (mem_upperTriangularCongruenceSubgroup_iff.1 hg h))
  · rw [coe_mul_transvectionUnit_apply, ite_eq_left rfl, ← he]
    simp
  · rw [← transvectionUnit_inv, inv_mul_cancel_right]

/-- For `i ≠ j`, an upper-triangular matrix is a product of one whose `(i, j)` entry vanishes and a
transvection at `(i, j)`. If `i > j`, the transvection is trivial. -/
theorem UpperTriangularGroup.exists_eq_mul_transvectionUnit [CommRing R] {i j : m} (hij : i ≠ j)
    {x : GL m R} (hx : x ∈ upperTriangularGroup m R) :
    ∃ y ∈ upperTriangularGroup m R, (y : Matrix m m R) i j = 0 ∧
      ∃ c : R, x = y * transvectionUnit hij c := by
  rw [← upperTriangularCongruenceSubgroup_bot] at hx ⊢
  exact exists_eq_mul_transvectionUnit_of_mem_upperTriangularCongruenceSubgroup bot_le hij hx

end TauCeti
