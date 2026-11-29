/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import TauCeti.NumberTheory.MulChar.Basic

/-!
# Quadratic exponential sums and the quadratic character

For an additive character `ψ` of a finite ring `F` with values in `R`, the quadratic exponential
sum is `S(a) = ∑_x ψ(a x²)` (`TauCeti.quadraticExpSum`), and `S(0) = q` with `q = #F`.

Let `F` be a finite field of odd characteristic, `χ` its quadratic character, read in `R` through
`ℤ → R`, and `ψ` a nontrivial additive character of `F` with values in an integral domain `R`.
Grouping the terms of `S(c)` by `a = c x²`, which has `1 + χ(c a)` preimages `x`, turns the sum
into `∑_a χ(c a) ψ(a)`, since `ψ` sums to zero. For `c ≠ 0`, multiplicativity of `χ` then gives
`S(c) = χ(c) g(χ, ψ)` with the Gauss sum `g(χ, ψ)`. Thus `S(1) = g(χ, ψ)`, `S(c) = χ(c) S(1)`, and
`S(1)² = χ(-1) q`. The file also records `∑_a χ(a) ψ(a b) = χ(b) S(1)` for every `b`.

These identities, together with `∑_x χ(c - x²) = -χ(-1)` for `c ≠ 0`
(`TauCeti.sum_quadraticChar_sub_sq`), are the inputs of Ghosh and Sarnak's point counts on
Markoff surfaces over `𝔽_p`.

## Main results

* `TauCeti.quadraticExpSum`: `S(a) = ∑_x ψ(a x²)`, with `TauCeti.quadraticExpSum_zero`:
  `S(0) = q`.
* `TauCeti.quadraticExpSum_eq_quadraticChar_mul_gaussSum`: `S(c) = χ(c) g(χ, ψ)` for `c ≠ 0`.
* `TauCeti.quadraticExpSum_one_eq_gaussSum`: `S(1) = g(χ, ψ)`.
* `TauCeti.quadraticExpSum_eq_quadraticChar_mul`: `S(c) = χ(c) S(1)` for `c ≠ 0`, in every
  characteristic.
* `TauCeti.quadraticExpSum_one_sq`: `S(1)² = χ(-1) q`.
* `TauCeti.sum_quadraticChar_mul_addChar_mul`: `∑_a χ(a) ψ(a b) = χ(b) S(1)`.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 6.
* A. Ghosh and P. Sarnak, *Integral points on Markoff type cubic surfaces*, §6, proof of
  Lemma 6.4.
-/

public section

open Finset

namespace TauCeti

section Semiring

variable {F R : Type*} [Semiring F] [Fintype F] [Semiring R]

/-- The quadratic exponential sum `S(a) = ∑_x ψ(a x²)` of an additive character `ψ` of a finite
ring `F`. -/
def quadraticExpSum (ψ : AddChar F R) (a : F) : R :=
  ∑ x, ψ (a * x ^ 2)

/-- The defining formula of `TauCeti.quadraticExpSum`. -/
theorem quadraticExpSum_def (ψ : AddChar F R) (a : F) :
    quadraticExpSum ψ a = ∑ x, ψ (a * x ^ 2) :=
  (rfl)

/-- `S(1) = ∑_x ψ(x²)`. -/
theorem quadraticExpSum_one (ψ : AddChar F R) : quadraticExpSum ψ 1 = ∑ x, ψ (x ^ 2) := by
  simp only [quadraticExpSum_def, one_mul]

/-- `S(0) = q`, the number of elements of `F`. -/
@[simp]
theorem quadraticExpSum_zero (ψ : AddChar F R) : quadraticExpSum ψ 0 = Fintype.card F := by
  simp [quadraticExpSum_def]

end Semiring

variable {F R : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing R] [IsDomain R]

/-- **The quadratic exponential sum is a twisted Gauss sum**: for a nontrivial additive character
`ψ` of a finite field of odd characteristic with values in an integral domain `R` and `c ≠ 0`,
`S(c) = χ(c) g(χ, ψ)`, with the quadratic character `χ` read in `R`. -/
theorem quadraticExpSum_eq_quadraticChar_mul_gaussSum (hF : ringChar F ≠ 2) {ψ : AddChar F R}
    (hψ : ψ ≠ 1) {c : F} (hc : c ≠ 0) :
    quadraticExpSum ψ c =
      quadraticChar F c * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ := by
  -- Group `x` by `a = c x²`, which has `1 + χ(c a)` preimages, and use `∑_a ψ(a) = 0`.
  rw [quadraticExpSum_def, sum_comp_mul_sq hF hc fun a ↦ ψ a, gaussSum, mul_sum]
  simp only [zsmul_eq_mul, Int.cast_add, Int.cast_one, add_mul, one_mul, sum_add_distrib,
    AddChar.sum_eq_zero_of_ne_one hψ, zero_add, map_mul, Int.cast_mul, mul_assoc,
    MulChar.ringHomComp_apply, eq_intCast]

/-- **The quadratic exponential sum is a Gauss sum**: for a nontrivial additive character `ψ` of a
finite field of odd characteristic with values in an integral domain `R`, `S(1) = g(χ, ψ)`, with
the quadratic character `χ` read in `R`. -/
theorem quadraticExpSum_one_eq_gaussSum (hF : ringChar F ≠ 2) {ψ : AddChar F R} (hψ : ψ ≠ 1) :
    quadraticExpSum ψ 1 = gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ := by
  rw [quadraticExpSum_eq_quadraticChar_mul_gaussSum hF hψ one_ne_zero, map_one, Int.cast_one,
    one_mul]

/-- **Twisting a quadratic exponential sum by the quadratic character**: for a nontrivial
additive character `ψ` of a finite field with values in an integral domain and `c ≠ 0`,
`S(c) = χ(c) S(1)`. -/
theorem quadraticExpSum_eq_quadraticChar_mul {ψ : AddChar F R} (hψ : ψ ≠ 1) {c : F}
    (hc : c ≠ 0) : quadraticExpSum ψ c = quadraticChar F c * quadraticExpSum ψ 1 := by
  rcases eq_or_ne (ringChar F) 2 with hF | hF
  · -- In characteristic `2`, `x ↦ x²` is a bijection, so `S(a) = ∑_y ψ(a y) = 0` for `a ≠ 0`.
    have : CharP F 2 := ringChar.of_eq hF
    have h0 {a : F} (ha : a ≠ 0) : quadraticExpSum ψ a = 0 := by
      rw [quadraticExpSum_def, Fintype.sum_bijective (frobenius F 2)
        (Finite.injective_iff_bijective.mp (frobenius_inj F 2)) _ (fun y ↦ ψ (a * y))
        fun x ↦ by rw [frobenius_def]]
      simpa only [AddChar.mulShift_apply] using
        AddChar.sum_eq_zero_of_ne_one (AddChar.IsPrimitive.of_ne_one hψ ha)
    rw [h0 hc, h0 one_ne_zero, mul_zero]
  rw [quadraticExpSum_eq_quadraticChar_mul_gaussSum hF hψ hc,
    quadraticExpSum_one_eq_gaussSum hF hψ]

/-- **The square of the quadratic Gauss sum**: for a nontrivial additive character `ψ` of a
finite field of odd characteristic with `q` elements, with values in an integral domain `R`,
`S(1)² = χ(-1) q`, with `χ(-1)` and `q` read in `R`. -/
theorem quadraticExpSum_one_sq (hF : ringChar F ≠ 2) {ψ : AddChar F R} (hψ : ψ ≠ 1) :
    quadraticExpSum ψ 1 ^ 2 = quadraticChar F (-1) * Fintype.card F := by
  have hχ := (quadraticChar_isQuadratic F).comp (Int.castRingHom R)
  rw [quadraticExpSum_one_eq_gaussSum hF hψ]
  rcases eq_or_ne (ringChar R) 2 with hR | hR
  · -- In characteristic `2`, `χ` read in `R` is trivial and `q` is odd, so both sides are `1`.
    have : CharP R 2 := ringChar.of_eq hR
    have h1 := hχ.eq_one_of_two_eq_zero CharTwo.two_eq_zero
    have hn := congr($h1 (-1))
    rw [MulChar.ringHomComp_apply, eq_intCast, MulChar.one_apply isUnit_neg_one] at hn
    obtain ⟨k, hk⟩ := Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two hF)
    rw [h1, gaussSum_one_left hψ, hn, hk]
    simp [CharTwo.two_eq_zero]
  rw [gaussSum_sq (quadraticChar_ringHomComp_ne_one hF hR) hχ (AddChar.IsPrimitive.of_ne_one hψ),
    MulChar.ringHomComp_apply, eq_intCast]

/-- For a nontrivial additive character `ψ` of a finite field of odd characteristic with values in
an integral domain `R` and every `b`, `∑_a χ(a) ψ(a b) = χ(b) S(1)`, with the quadratic character
`χ` read in `R`. -/
theorem sum_quadraticChar_mul_addChar_mul (hF : ringChar F ≠ 2) {ψ : AddChar F R} (hψ : ψ ≠ 1)
    (b : F) :
    ∑ a, (quadraticChar F a : R) * ψ (a * b) = quadraticChar F b * quadraticExpSum ψ 1 := by
  rcases eq_or_ne b 0 with rfl | hb
  · -- Both sides vanish, since `∑_a χ(a) = 0` and `χ(0) = 0`.
    simp only [mul_zero, AddChar.map_zero_eq_one, mul_one, quadraticChar_zero, Int.cast_zero,
      zero_mul]
    rw [← Int.cast_sum, quadraticChar_sum_zero hF, Int.cast_zero]
  -- The left side is `g(χ, ψ_b) = χ⁻¹(b) g(χ, ψ)` for the shift `ψ_b(x) = ψ(b x)`, and `χ⁻¹ = χ`.
  have h := gaussSum_mulShift_eq ((quadraticChar F).ringHomComp (Int.castRingHom R)) ψ
    (Units.mk0 b hb)
  rw [((quadraticChar_isQuadratic F).comp _).inv, Units.val_mk0, MulChar.ringHomComp_apply,
    eq_intCast, gaussSum] at h
  simp only [AddChar.mulShift_apply, MulChar.ringHomComp_apply, eq_intCast] at h
  rw [quadraticExpSum_one_eq_gaussSum hF hψ, ← h]
  simp_rw [mul_comm b]

end TauCeti
