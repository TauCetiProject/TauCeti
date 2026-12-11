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
* `TauCeti.FiniteField.natCard_eq_ringChar_pow_log`: the order of a finite field is the
  indicated power of its characteristic.
* `TauCeti.FiniteField.odd_card_of_not_isSquare`: a finite field with a nonsquare has odd order.
* `TauCeti.FiniteField.ringChar_ne_two_of_odd_card`: a finite field of odd order does not have
  characteristic two.
* `TauCeti.FiniteField.natCard_ne_two_of_sq_add_self_add_one_eq_zero`,
  `TauCeti.FiniteField.natCard_ne_three_of_sq_add_one_eq_zero`: a field with a root of
  `X² + X + 1` is not `𝔽₂`, and one with a root of `X² + 1` is not `𝔽₃`.
* `TauCeti.FiniteField.forall_pow_pow_eq_self_iff_dvd`: in a field with `p ^ n` elements, `1 < p`,
  every element is fixed by `x ↦ x ^ p ^ m` exactly when `n ∣ m`.
* `TauCeti.finite_of_forall_pow_eq_self`: a domain in which every element is fixed by
  `x ↦ x ^ n`, for some `1 < n`, is finite.
* `TauCeti.FiniteField.card_sub_one_dvd_card_sub_one`: in a finite extension `F'/F` of finite
  fields, `#F - 1 ∣ #F' - 1`.
* `TauCeti.FiniteField.card_div_two_eq_mul_card_div_two`: in a finite extension `F'/F` of finite
  fields of odd order, `#F' / 2 = ((#F' - 1) / (#F - 1)) * (#F / 2)`.
-/

public section

namespace TauCeti.FiniteField

/-- The order of a finite field `K` is the power of `ringChar K` with exponent given by
the integer logarithm of `Nat.card K`. -/
theorem natCard_eq_ringChar_pow_log (K : Type*) [Field K] [Finite K] :
    Nat.card K = ringChar K ^ Nat.log (ringChar K) (Nat.card K) := by
  let := Fintype.ofFinite K
  obtain ⟨a, hp, ha⟩ := FiniteField.card K (ringChar K)
  rw [Nat.card_eq_fintype_card, ha, Nat.log_pow hp.one_lt]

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

/-- In a finite field with `p ^ n` elements, where `1 < p`, every element is fixed by
`x ↦ x ^ p ^ m` exactly when `n ∣ m`. -/
theorem forall_pow_pow_eq_self_iff_dvd {p n m : ℕ} (hp : 1 < p) (hF : Nat.card F = p ^ n) :
    (∀ x : F, x ^ p ^ m = x) ↔ n ∣ m := by
  have := Fintype.ofFinite F
  rw [← Nat.pow_sub_one_dvd_pow_sub_one_iff hp, ← hF, Nat.card_eq_fintype_card,
    ← FiniteField.forall_pow_eq_one_iff]
  have hm : p ^ m = p ^ m - 1 + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by lia))).symm
  refine ⟨fun h u ↦ Units.ext ?_, fun h x ↦ ?_⟩
  · rw [Units.val_pow_eq_pow_val, Units.val_one]
    exact (mul_eq_right₀ u.ne_zero).mp (by rw [← pow_succ, ← hm, h])
  · rcases eq_or_ne x 0 with rfl | hx
    · exact zero_pow (by positivity)
    · rw [hm, pow_succ, ← Units.val_mk0 hx, ← Units.val_pow_eq_pow_val, h, Units.val_one,
        one_mul]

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

namespace TauCeti

/-- A domain in which every element is fixed by `x ↦ x ^ n`, for some `1 < n`, is finite. -/
theorem finite_of_forall_pow_eq_self {R : Type*} [CommRing R] [IsDomain R] {n : ℕ} (hn : 1 < n)
    (h : ∀ x : R, x ^ n = x) : Finite R :=
  Set.finite_univ_iff.mp <| (Polynomial.finite_setOfPred_isRoot
    (Polynomial.X_pow_sub_X_ne_zero hn)).subset fun x _ ↦ by simp [h]

end TauCeti
