/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness

/-!
# The order of a finite field and the integers invertible in it

A finite field `K` has `q = p ^ k` elements, where `p` is its characteristic. An integer `n` is
nonzero in `K` exactly when `p ∤ n`, so `q` and `n` are then coprime. This is the form in which the
order `q` of a residue field enters arguments about torsion of order prime to the residue
characteristic: multiplication by `q` is injective on such torsion.

## Main results

* `TauCeti.FiniteField.natCard_coprime_of_natCast_ne_zero`: if `(n : K) ≠ 0`, then `Nat.card K`
  and `n` are coprime.
* `TauCeti.FiniteField.odd_card_of_not_isSquare`: a finite field with a nonsquare has odd order.
* `TauCeti.FiniteField.ringChar_ne_two_of_odd_card`: a finite field of odd order does not have
  characteristic two.
* `TauCeti.FiniteField.natCard_ne_two_of_sq_add_self_add_one_eq_zero`,
  `TauCeti.FiniteField.natCard_ne_three_of_sq_add_one_eq_zero`: a field with a root of
  `X² + X + 1` is not `𝔽₂`, and one with a root of `X² + 1` is not `𝔽₃`.
* `TauCeti.FiniteField.card_sub_one_ne_zero`, `TauCeti.FiniteField.card_pow_sub_one_ne_zero`: for a
  nontrivial finite type (such as a finite field) with `q` elements, `q - 1 ≠ 0`, and
  `q ^ d - 1 ≠ 0` for `d ≠ 0`.
* `TauCeti.FiniteField.map_pow_card_sub_one_eq_one`: the image of a unit of a finite field with `q`
  elements under a ring homomorphism is a `(q - 1)`-th root of unity.
* `TauCeti.FiniteField.card_sub_one_dvd_card_sub_one`: in a finite extension `F'/F` of finite
  fields, `#F - 1 ∣ #F' - 1`.
* `TauCeti.FiniteField.card_div_two_eq_mul_card_div_two`: in a finite extension `F'/F` of finite
  fields of odd order, `#F' / 2 = ((#F' - 1) / (#F - 1)) * (#F / 2)`.
-/

public section

namespace TauCeti.FiniteField

/-- **The order of a finite field is prime to every integer nonzero in it.** If `(n : K) ≠ 0` in a
finite field `K`, then `Nat.card K = p ^ k` and `n` are coprime, `p` being the characteristic. -/
theorem natCard_coprime_of_natCast_ne_zero {K : Type*} [Field K] [Finite K] {n : ℕ}
    (hn : (n : K) ≠ 0) : (Nat.card K).Coprime n := by
  let := Fintype.ofFinite K
  obtain ⟨k, hp, hcard⟩ := FiniteField.card K (ringChar K)
  rw [Nat.card_eq_fintype_card, hcard]
  exact Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 fun h ↦ hn ((ringChar.spec K n).2 h))

variable {F : Type*} [Field F] [Finite F]

/-- The cardinality of a finite field in which some element is not a square is odd, since in
characteristic two every element is a square. -/
theorem odd_card_of_not_isSquare {r : F} (hr : ¬IsSquare r) : Odd (Nat.card F) := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Nat.odd_iff]
  exact FiniteField.odd_card_of_char_ne_two fun h ↦ hr (FiniteField.isSquare_of_char_two h r)

/-- In a finite field of odd cardinality the characteristic is not `2`. -/
theorem ringChar_ne_two_of_odd_card (hodd : Odd (Nat.card F)) : ringChar F ≠ 2 := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Nat.odd_iff] at hodd
  intro h
  simp [FiniteField.even_card_of_char_two h] at hodd

omit [Finite F] in
/-- A field containing a root of `X² + X + 1` does not have two elements: in `𝔽₂` every element
satisfies `x² = x`, so `x² + x + 1 = 2x + 1 = 1`. -/
theorem natCard_ne_two_of_sq_add_self_add_one_eq_zero {ω : F} (hω : ω ^ 2 + ω + 1 = 0) :
    Nat.card F ≠ 2 := by
  rcases finite_or_infinite F with hF | hF
  swap
  · simp [Nat.card_eq_zero_of_infinite]
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  intro h
  have h2 : (2 : F) = 0 := by exact_mod_cast h ▸ FiniteField.cast_card_eq_zero F
  have hp : ω ^ 2 = ω := by simpa [h] using FiniteField.pow_card ω
  exact one_ne_zero (by linear_combination hω - hp - ω * h2 : (1 : F) = 0)

omit [Finite F] in
/-- A field containing a root of `X² + 1` does not have three elements: in `𝔽₃` every element
satisfies `x³ = x`, and `i³ = −i` would force `i = 0`. -/
theorem natCard_ne_three_of_sq_add_one_eq_zero {i : F} (hi : i ^ 2 + 1 = 0) :
    Nat.card F ≠ 3 := by
  rcases finite_or_infinite F with hF | hF
  swap
  · simp [Nat.card_eq_zero_of_infinite]
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  intro h
  have h3 : (3 : F) = 0 := by exact_mod_cast h ▸ FiniteField.cast_card_eq_zero F
  have hp : i ^ 3 = i := by simpa [h] using FiniteField.pow_card i
  exact one_ne_zero (by linear_combination hi - i ^ 2 * h3 + i ^ 2 * hi - i * hp : (1 : F) = 0)

/-! ### Units of a finite field are `(q - 1)`-th roots of unity -/

section Fintype

variable (L : Type*) [Fintype L]

/-- A nontrivial finite type `L` with `q` elements, such as a finite field, has `q - 1 ≠ 0`. -/
theorem card_sub_one_ne_zero [Nontrivial L] : Fintype.card L - 1 ≠ 0 :=
  Nat.sub_ne_zero_of_lt Fintype.one_lt_card

/-- A nontrivial finite type `L` with `q` elements, such as a finite field, has `q ^ d - 1 ≠ 0`
for `d ≠ 0`. -/
theorem card_pow_sub_one_ne_zero [Nontrivial L] {d : ℕ} (hd : d ≠ 0) :
    Fintype.card L ^ d - 1 ≠ 0 :=
  Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hd Fintype.one_lt_card)

variable {L} [Field L]

/-- The image under a ring homomorphism of a unit `a` of a finite field `L` with `q` elements is a
`(q - 1)`-th root of unity. -/
theorem map_pow_card_sub_one_eq_one {R : Type*} [Semiring R] (φ : L →+* R) (a : Lˣ) :
    φ a ^ (Fintype.card L - 1) = 1 := by
  rw [← map_pow, _root_.FiniteField.pow_card_sub_one_eq_one _ a.ne_zero, map_one]

end Fintype

/-! ### The order of a finite field extension -/

section Extension

variable {F F' : Type*} [Field F] [Field F'] [Finite F'] [Algebra F F']

variable (F F') in
/-- In a finite extension `F'/F` of finite fields, `#F - 1` divides `#F' - 1`, since
`#F' = #F ^ [F' : F]`. -/
theorem card_sub_one_dvd_card_sub_one : Nat.card F - 1 ∣ Nat.card F' - 1 := by
  have : Finite F := Finite.of_injective _ (algebraMap F F').injective
  have : Module.Finite F F' := .of_finite
  rw [Module.natCard_eq_pow_finrank (K := F) (V := F')]
  exact Nat.sub_one_dvd_pow_sub_one _ _

/-- In a finite extension `F'/F` of finite fields of odd order, the integer `#F' / 2` is
`((#F' - 1) / (#F - 1)) * (#F / 2)`: raising to the power `#F / 2` after the norm, which is the
power `(#F' - 1) / (#F - 1)`, is raising to the power `#F' / 2`. -/
theorem card_div_two_eq_mul_card_div_two (hF : Odd (Nat.card F)) :
    Nat.card F' / 2 = (Nat.card F' - 1) / (Nat.card F - 1) * (Nat.card F / 2) := by
  have : Finite F := Finite.of_injective _ (algebraMap F F').injective
  have : Module.Finite F F' := .of_finite
  have hF' : Odd (Nat.card F') := by
    rw [Module.natCard_eq_pow_finrank (K := F) (V := F')]
    exact hF.pow
  have hdiv2 {k : ℕ} (hk : Odd k) : k / 2 = (k - 1) / 2 := by obtain ⟨c, rfl⟩ := hk; omega
  rw [hdiv2 hF, hdiv2 hF', mul_comm, Nat.div_mul_right_comm (Nat.Odd.sub_odd hF odd_one).two_dvd,
    Nat.mul_div_cancel' (card_sub_one_dvd_card_sub_one F F')]

end Extension

end TauCeti.FiniteField
