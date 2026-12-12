/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Quaternion.NormForm
public import TauCeti.NumberTheory.Quaternion.Order.Hurwitz.Basic
public import TauCeti.NumberTheory.Quaternion.Order.Units
import TauCeti.Algebra.Quaternion.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Qify

/-!
# The Hurwitz order in `ℍ[R,-1,-1]`

Writing a Hurwitz quaternion as `⟨A/2, B/2, C/2, D/2⟩` with integers `A, B, C, D`, the assignment
`⟨A/2, B/2, C/2, D/2⟩ ↦ ⅟2 • ⟨A, B, C, D⟩` is a ring homomorphism `O_H →+* ℍ[R,-1,-1]` for every
commutative ring `R` in which `2` is invertible: the doubled coordinates of a product are integer
polynomials in the doubled coordinates of its factors. For `R = ZMod n` with `n` odd it is
reduction modulo `n`. It carries the reduced norm of `O_H` to the norm form of `ℍ[R,-1,-1]`.

## Main definitions

* `TauCeti.QuaternionAlgebra.hurwitzOrderHom R`: the ring homomorphism `O_H →+* ℍ[R,-1,-1]`,
  for `R` a commutative ring with `2` invertible.

## Main results

* `TauCeti.QuaternionAlgebra.hurwitzOrderHom_apply`: `hurwitzOrderHom` in doubled coordinates.
* `TauCeti.QuaternionAlgebra.normForm_hurwitzOrderHom`: `hurwitzOrderHom` carries the reduced norm
  of `O_H` to the norm form of `ℍ[R,-1,-1]`.

## References

* J. Voight, *Quaternion algebras*, Graduate Texts in Mathematics 288 (2021), Section 11.2.
-/

public section

open TauCeti.IntegralOrder QuaternionAlgebra

open scoped Quaternion

namespace TauCeti.QuaternionAlgebra

variable (R : Type*) [CommRing R] [Invertible (2 : R)]

/-- The ring homomorphism from the Hurwitz order to `ℍ[R,-1,-1]`, for a commutative ring `R` in
which `2` is invertible: it sends `⟨A/2, B/2, C/2, D/2⟩` to `⅟2 • ⟨A, B, C, D⟩`
(`TauCeti.QuaternionAlgebra.hurwitzOrderHom_apply`). For `R = ZMod n` with `n` odd it is reduction
modulo `n`. -/
noncomputable def hurwitzOrderHom : hurwitzOrder →+* ℍ[R,-1,-1] where
  toFun x := ⟨⅟2 * (⌊2 * (x : ℍ[ℚ,-1,-1]).re⌋ : R), ⅟2 * (⌊2 * (x : ℍ[ℚ,-1,-1]).imI⌋ : R),
    ⅟2 * (⌊2 * (x : ℍ[ℚ,-1,-1]).imJ⌋ : R), ⅟2 * (⌊2 * (x : ℍ[ℚ,-1,-1]).imK⌋ : R)⟩
  map_one' := by
    ext <;> simp
  map_mul' x y := by
    obtain ⟨A, B, C, D, -, hx⟩ := mem_hurwitzOrder_iff_exists_div_two.1 x.property
    obtain ⟨A', B', C', D', -, hy⟩ := mem_hurwitzOrder_iff_exists_div_two.1 y.property
    obtain ⟨E, F, G, H, -, hxy⟩ := mem_hurwitzOrder_iff_exists_div_two.1 (x * y).property
    have h := hxy
    rw [Subalgebra.coe_mul, hx, hy] at h
    -- the doubled coordinates of `x * y` are integer polynomials in those of `x` and `y`
    have hE : 2 * E = A * A' - B * B' - C * C' - D * D' ∧
        2 * F = A * B' + B * A' + C * D' - D * C' ∧ 2 * G = A * C' - B * D' + C * A' + D * B' ∧
        2 * H = A * D' + B * C' - C * B' + D * A' := by
      have h₁ := congrArg QuaternionAlgebra.re h
      have h₂ := congrArg QuaternionAlgebra.imI h
      have h₃ := congrArg QuaternionAlgebra.imJ h
      have h₄ := congrArg QuaternionAlgebra.imK h
      simp only [QuaternionAlgebra.re_mul, QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul] at h₁ h₂ h₃ h₄
      refine ⟨?_, ?_, ?_, ?_⟩ <;> qify
      exacts [by linear_combination -4 * h₁, by linear_combination -4 * h₂,
        by linear_combination -4 * h₃, by linear_combination -4 * h₄]
    obtain ⟨hE, hF, hG, hH⟩ := hE
    apply_fun (Int.cast : ℤ → R) at hE hF hG hH
    push_cast at hE hF hG hH
    ext <;> simp [hx, hy, hxy, mul_div_cancel₀]
    · linear_combination (⅟2 * ⅟2 : R) * hE - (⅟2 * E : R) * invOf_mul_self (2 : R)
    · linear_combination (⅟2 * ⅟2 : R) * hF - (⅟2 * F : R) * invOf_mul_self (2 : R)
    · linear_combination (⅟2 * ⅟2 : R) * hG - (⅟2 * G : R) * invOf_mul_self (2 : R)
    · linear_combination (⅟2 * ⅟2 : R) * hH - (⅟2 * H : R) * invOf_mul_self (2 : R)
  map_zero' := by
    ext <;> simp
  map_add' x y := by
    obtain ⟨A, B, C, D, -, hx⟩ := mem_hurwitzOrder_iff_exists_div_two.1 x.property
    obtain ⟨A', B', C', D', -, hy⟩ := mem_hurwitzOrder_iff_exists_div_two.1 y.property
    have hxy : ((x + y : hurwitzOrder) : ℍ[ℚ,-1,-1]) =
        ⟨((A + A' : ℤ) : ℚ) / 2, ((B + B' : ℤ) : ℚ) / 2, ((C + C' : ℤ) : ℚ) / 2,
          ((D + D' : ℤ) : ℚ) / 2⟩ := by
      rw [Subalgebra.coe_add, hx, hy, mk_add_mk]
      ext <;> push_cast <;> ring
    ext <;> simp only [hx, hy, hxy, mul_div_cancel₀ _ (two_ne_zero (α := ℚ)), Int.floor_intCast] <;>
      simp <;> ring

/-- `hurwitzOrderHom` in doubled coordinates: it sends `⟨A/2, B/2, C/2, D/2⟩` to
`⟨⅟2 A, ⅟2 B, ⅟2 C, ⅟2 D⟩`. -/
theorem hurwitzOrderHom_apply {x : hurwitzOrder} {A B C D : ℤ}
    (hx : (x : ℍ[ℚ,-1,-1]) = ⟨A / 2, B / 2, C / 2, D / 2⟩) :
    hurwitzOrderHom R x = ⟨⅟2 * A, ⅟2 * B, ⅟2 * C, ⅟2 * D⟩ := by
  simp [hurwitzOrderHom, hx, mul_div_cancel₀]

/-- **`hurwitzOrderHom` carries the reduced norm to the norm form:** the norm form of the image of
`x ∈ O_H` in `ℍ[R,-1,-1]` is the image of the reduced norm `nrd x ∈ ℤ`. -/
@[simp]
theorem normForm_hurwitzOrderHom (x : hurwitzOrder) :
    normForm (-1 : R) 0 (-1) (hurwitzOrderHom R x) = isOrder_hurwitzOrder.reducedNorm x := by
  obtain ⟨A, B, C, D, -, hx⟩ := mem_hurwitzOrder_iff_exists_div_two.1 x.property
  have h := isOrder_hurwitzOrder.algebraMap_reducedNorm x
  rw [hx, ← Quaternion.normSq_eq_normForm, Quaternion.normSq_mk_div_two, eq_intCast] at h
  have hn : ((A ^ 2 + B ^ 2 + C ^ 2 + D ^ 2 : ℤ) : R) =
      ((4 * isOrder_hurwitzOrder.reducedNorm x : ℤ) : R) :=
    congrArg Int.cast (Int.cast_injective (α := ℚ) (by push_cast at h ⊢; linear_combination -4 * h))
  push_cast at hn
  rw [hurwitzOrderHom_apply R hx, normForm_apply_coordinates]
  linear_combination (⅟2 * ⅟2 : R) * hn +
    ((⅟2 * 2 + 1) * isOrder_hurwitzOrder.reducedNorm x : R) * invOf_mul_self (2 : R)


end TauCeti.QuaternionAlgebra
