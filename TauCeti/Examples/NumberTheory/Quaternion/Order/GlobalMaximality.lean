/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Quaternion.Order.GlobalMaximality
import TauCeti.Algebra.Quaternion.CubicForm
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

/-- The basis `1, i, j, (1 + i + j + k) / 2` of `O₆`. -/
private def v : Fin 4 → ℍ[ℚ,3,-1] :=
  ![1, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩]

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
private theorem toSubmodule_orderSix :
    Subalgebra.toSubmodule orderSix = span ℤ (Set.range v) := by
  ext x
  rw [Subalgebra.mem_toSubmodule, mem_orderSix_iff, mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨p, q, r, s, rfl⟩
    exact ⟨![p, q, r, s], by ext <;> simp [v, Fin.sum_univ_four, div_eq_mul_inv]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c 0, c 1, c 2, c 3, by ext <;> simp [v, Fin.sum_univ_four, div_eq_mul_inv]⟩

/-- `O₆` is an order. -/
theorem isOrder_orderSix : IsOrder ℚ orderSix := by
  refine isOrder_iff.2 ⟨(Module.Finite.iff_fg (N := Subalgebra.toSubmodule orderSix)).2 ?_, ?_⟩
  · rw [toSubmodule_orderSix]
    exact fg_span (Set.finite_range v)
  · refine eq_top_iff.2 fun x _ ↦ ?_
    have hv (i : Fin 4) : v i ∈ span ℚ (orderSix : Set ℍ[ℚ,3,-1]) :=
      subset_span <| (Subalgebra.mem_toSubmodule _).1 <|
        toSubmodule_orderSix ▸ subset_span (Set.mem_range_self i)
    have hx : x = ∑ i, ![x.re - x.imK, x.imI - x.imK, x.imJ - x.imK, 2 * x.imK] i • v i := by
      ext <;> simp [v, Fin.sum_univ_four] <;> ring
    rw [hx]
    exact sum_mem fun i _ ↦ smul_mem _ _ (hv i)

/-- The reduced discriminant of `O₆` is `6 ℤ`. -/
theorem latticeCubic_orderSix :
    latticeCubic (Subalgebra.toSubmodule orderSix) = span ℤ {6} := by
  rw [toSubmodule_orderSix, latticeCubic_span_range (by simp [v]), cubicForm_eq_det,
    QuadraticAlgebra.discr_def]
  norm_num [v, Matrix.det_fin_three]

/-- `O₆` is a maximal order of `ℍ[ℚ,3,-1]`: its reduced discriminant `6 ℤ` is that of the
algebra. -/
theorem isMaximalOrder_orderSix : IsMaximalOrder ℚ orderSix := by
  refine (isMaximalOrder_iff_latticeCubic_eq_span_discNat (a := Units.mk0 3 (by norm_num))
    (b := -1) isOrder_orderSix).2 ?_
  rw [discNat_three_neg_one]
  exact_mod_cast latticeCubic_orderSix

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
