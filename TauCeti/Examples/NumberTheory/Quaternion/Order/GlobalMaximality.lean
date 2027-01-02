/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Order.GlobalMaximality
import TauCeti.NumberTheory.Quaternion.Order.Hurwitz.Basic
import TauCeti.NumberTheory.Quaternion.Ramification.Examples

/-!
# Examples for the maximality criterion over `ℚ`

In the indefinite algebra `ℍ[ℚ,3,-1]`, ramified at `2` and `3`, the lattice with basis
`1, i, j, (1 + i + j + k) / 2` is an order `O₆` with reduced discriminant `6 ℤ`, so it is maximal.
In Hamilton's quaternions over `ℚ`, of discriminant `2`, the criterion recognizes the Hurwitz order,
with reduced discriminant `2 ℤ`, as maximal, and the Lipschitz order, with reduced discriminant
`4 ℤ`, as not maximal.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288 (2021), §15.5.
-/

public section

open Module QuaternionAlgebra Submodule TauCeti.IntegralOrder
open scoped Quaternion

namespace TauCeti.QuaternionAlgebra.GlobalMaximalityExample

/-- The order `O₆` of `ℍ[ℚ,3,-1]`: the quaternions `p + q i + r j + s (1 + i + j + k) / 2` with
integers `p, q, r, s`. -/
def orderSix : Subalgebra ℤ ℍ[ℚ,3,-1] where
  carrier := {x | ∃ p q r s : ℤ, x = ⟨p + s / 2, q + s / 2, r + s / 2, s / 2⟩}
  mul_mem' := by
    rintro _ _ ⟨p, q, r, s, rfl⟩ ⟨p', q', r', s', rfl⟩
    refine ⟨p * p' + 3 * q * q' - r * r' - q * r' + r * q' + q * s' + 2 * s * q' - s * r' + s * s',
      p * q' + q * p' - q * r' + r * q' + s * q' + r * s' - s * r',
      p * r' + r * p' - q * r' + r * q' + q * s' - s * q' + r * s',
      p * s' + s * p' + 2 * q * r' - 2 * r * q' + q * s' - s * q' - r * s' + s * r' + s * s', ?_⟩
    ext <;> simp <;> ring
  add_mem' := by
    rintro _ _ ⟨p, q, r, s, rfl⟩ ⟨p', q', r', s', rfl⟩
    exact ⟨p + p', q + q', r + r', s + s', by ext <;> simp <;> ring⟩
  algebraMap_mem' n := ⟨n, 0, 0, 0, by ext <;> simp⟩

/-- The elements of `O₆` are the quaternions `p + q i + r j + s (1 + i + j + k) / 2` with integers
`p, q, r, s`. -/
theorem mem_orderSix_iff {x : ℍ[ℚ,3,-1]} :
    x ∈ orderSix ↔ ∃ p q r s : ℤ, x = ⟨p + s / 2, q + s / 2, r + s / 2, s / 2⟩ :=
  Iff.rfl

/-- `O₆` is the lattice with basis `1, i, j, (1 + i + j + k) / 2`. -/
theorem toSubmodule_orderSix :
    Subalgebra.toSubmodule orderSix = span ℤ (Set.range ![(1 : ℍ[ℚ,3,-1]), ⟨0, 1, 0, 0⟩,
      ⟨0, 0, 1, 0⟩, ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩]) := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_orderSix_iff, mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨p, q, r, s, rfl⟩
    exact ⟨![p, q, r, s], by ext <;> simp [Fin.sum_univ_four, div_eq_mul_inv]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, c 1, c 2, c 3, by ext <;> simp [Fin.sum_univ_four, div_eq_mul_inv]⟩

/-- `O₆` contains the standard order `ℤ⟨i, j⟩`. -/
theorem standardOrder_le_orderSix : standardOrder ℤ (3 : ℚ) 0 (-1) ≤ orderSix :=
  standardOrder_le_iff.2 ⟨mem_orderSix_iff.2 ⟨0, 1, 0, 0, by simp⟩,
    mem_orderSix_iff.2 ⟨0, 0, 1, 0, by simp⟩⟩

/-- `O₆` is an order. -/
theorem isOrder_orderSix : IsOrder ℚ orderSix := by
  have : Module.Finite ℤ orderSix :=
    (Module.Finite.iff_fg (N := Subalgebra.toSubmodule orderSix)).2 <|
      toSubmodule_orderSix ▸ fg_span (Set.finite_range _)
  exact (isOrder_standardOrder ⟨3, by simp⟩ ⟨0, by simp⟩ ⟨-1, by simp⟩).of_le
    standardOrder_le_orderSix

/-- The reduced discriminant of `O₆` is `6 ℤ`. -/
theorem latticeCubic_orderSix :
    latticeCubic (Subalgebra.toSubmodule orderSix) = span ℤ {6} := by
  rw [toSubmodule_orderSix, latticeCubic_span_range (by simp), cubicForm_eq_det,
    QuadraticAlgebra.discr_def]
  norm_num [Matrix.det_fin_three]

/-- The reduced discriminant of `O₆`, as a natural number, is `6`. -/
theorem discrdNat_orderSix : orderSix.discrdNat = 6 :=
  (Subalgebra.discrdNat_eq_iff isOrder_orderSix).2 (by exact_mod_cast latticeCubic_orderSix)

/-- `O₆` is a maximal order of `ℍ[ℚ,3,-1]`: its reduced discriminant `6` is that of the algebra. -/
theorem isMaximalOrder_orderSix : IsMaximalOrder ℚ orderSix :=
  (isMaximalOrder_iff_discrdNat_eq (a := Units.mk0 3 (by norm_num)) (b := -1) isOrder_orderSix).2 <|
    discrdNat_orderSix.trans discNat_three_neg_one.symm

/-- The Hurwitz order is maximal, by its reduced discriminant. -/
example : IsMaximalOrder ℚ hurwitzOrder := by
  refine (isMaximalOrder_iff_latticeCubic_eq_span_discNat (a := -1) (b := -1)
    isOrder_hurwitzOrder).2 ?_
  rw [discNat_neg_one_neg_one]
  exact_mod_cast latticeCubic_hurwitzOrder

/-- The Lipschitz order is not maximal: its reduced discriminant is `4 ℤ`, not `2 ℤ`. -/
example : ¬IsMaximalOrder ℚ (standardOrder ℤ (-1 : ℚ) 0 (-1)) := by
  intro h
  have h' := (isMaximalOrder_iff_latticeCubic_eq_span_discNat (a := -1) (b := -1) h.isOrder).1 h
  rw [discNat_neg_one_neg_one] at h'
  replace h' := (latticeCubic_standardOrder_symbol ⟨-1, by simp⟩ ⟨-1, by simp⟩).symm.trans h'
  obtain ⟨n, hn⟩ := mem_span_singleton.1 (h' ▸ mem_span_singleton_self ((2 : ℕ) : ℚ))
  have hn' : n * 4 = 2 := by
    have : (n : ℚ) * 4 = 2 := by simpa using hn
    exact_mod_cast this
  omega

end TauCeti.QuaternionAlgebra.GlobalMaximalityExample
