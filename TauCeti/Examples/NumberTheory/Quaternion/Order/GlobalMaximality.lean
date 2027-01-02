/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Order.GlobalMaximality
public import TauCeti.NumberTheory.Quaternion.Order.Six
import TauCeti.NumberTheory.Quaternion.Order.Hurwitz.Basic
import TauCeti.NumberTheory.Quaternion.Ramification.Examples

/-!
# Examples for the maximality criterion over `ℚ`

In the indefinite algebra `ℍ[ℚ,3,-1]`, ramified at `2` and `3`, the lattice with basis
`1, i, j, (1 + i + j + k) / 2` is an order `O₆` (`TauCeti.QuaternionAlgebra.orderSix`) with
reduced discriminant `6 ℤ`, so it is maximal. In Hamilton's quaternions over `ℚ`, of discriminant
`2`, the criterion recognizes the Hurwitz order, with reduced discriminant `2 ℤ`, as maximal, and
the Lipschitz order, with reduced discriminant `4 ℤ`, as not maximal.

## References

* J. Voight, *Quaternion Algebras*, Graduate Texts in Mathematics 288 (2021), §15.5.
-/

public section

open Module QuaternionAlgebra Submodule TauCeti.IntegralOrder
open scoped Quaternion

namespace TauCeti.QuaternionAlgebra.GlobalMaximalityExample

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
