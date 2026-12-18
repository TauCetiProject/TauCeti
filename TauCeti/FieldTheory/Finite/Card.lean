/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.RingTheory.IntegralDomain
import TauCeti.Algebra.Group.Pow
import TauCeti.Algebra.GroupWithZero.Basic
import TauCeti.SetTheory.Cardinal.Finite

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
* `TauCeti.FiniteField.forall_pow_add_one_eq_self_iff_dvd`: in a finite field `F`, every element
  satisfies `x ^ (i + 1) = x` exactly when `#F - 1 ∣ i`.
* `TauCeti.FiniteField.forall_pow_pow_eq_self_iff_dvd`: in a field with `p ^ n` elements, `1 < p`,
  every element is fixed by `x ↦ x ^ p ^ m` exactly when `n ∣ m`.
* `TauCeti.FiniteField.card_sub_one_dvd_card_sub_one`: in a finite extension `F'/F` of finite
  fields, `#F - 1 ∣ #F' - 1`.
* `TauCeti.FiniteField.dvd_natCard_units_of_natCard_modEq`: if a nontrivial monoid with zero with
  left cancellation (`IsLeftCancelMulZero`) has `Nat.card ≡ 1 (mod m)`, then `m` divides the order
  of its unit group.
* `TauCeti.FiniteField.card_div_two_eq_mul_card_div_two`: in a finite extension `F'/F` of finite
  fields of odd order, `#F' / 2 = ((#F' - 1) / (#F - 1)) * (#F / 2)`.
* `TauCeti.FiniteField.natCast_ne_zero_of_not_dvd_natCard`: a prime that does not divide
  `Nat.card R` of a nontrivial ring `R` is nonzero in it.
* `TauCeti.FiniteField.three_ne_zero_of_card_mod_three_eq_two`: a ring of order two modulo three
  does not have characteristic three.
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
  have h2 : (2 : F) = 0 := by exact_mod_cast h ▸ Nat.cast_card_eq_zero F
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
  have h3 : (3 : F) = 0 := by exact_mod_cast h ▸ Nat.cast_card_eq_zero F
  have hp : i ^ 3 = i := by simpa [h] using FiniteField.pow_card i
  exact one_ne_zero (by linear_combination hi - i ^ 2 * h3 + i ^ 2 * hi - i * hp : (1 : F) = 0)

/-- In a finite field `F`, every element satisfies `x ^ (i + 1) = x` exactly when `#F - 1 ∣ i`.
A nonzero element satisfies `x ^ (i + 1) = x` exactly when it satisfies `x ^ i = 1`, so this is
Mathlib's `FiniteField.forall_pow_eq_one_iff`, stated for the units of `F`, read on the elements
of `F`. -/
theorem forall_pow_add_one_eq_self_iff_dvd {i : ℕ} :
    (∀ x : F, x ^ (i + 1) = x) ↔ Nat.card F - 1 ∣ i := by
  have := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, ← FiniteField.forall_pow_eq_one_iff]
  refine ⟨fun h u ↦ Units.ext ?_, fun h x ↦ ?_⟩
  · simpa using pow_sub_one_eq_one_of_pow_eq_self u.ne_zero (h u)
  · rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact pow_eq_self_of_pow_sub_one_eq_one i.succ_ne_zero
        (by simpa using congrArg Units.val (h (Units.mk0 x hx)))

omit [Finite F] in
/-- In a field with `p ^ n` elements, where `1 < p`, every element is fixed by `x ↦ x ^ p ^ m`
exactly when `n ∣ m`. This is `TauCeti.FiniteField.forall_pow_add_one_eq_self_iff_dvd` at
`i = p ^ m - 1`, combined with Mathlib's `Nat.pow_sub_one_dvd_pow_sub_one_iff`, which turns
`p ^ n - 1 ∣ p ^ m - 1` into `n ∣ m`. -/
theorem forall_pow_pow_eq_self_iff_dvd {p n m : ℕ} (hp : 1 < p) (hF : Nat.card F = p ^ n) :
    (∀ x : F, x ^ p ^ m = x) ↔ n ∣ m := by
  have : Finite F := finite_of_natCard_eq_pow (by lia) hF
  rw [← Nat.pow_sub_one_dvd_pow_sub_one_iff hp, ← hF, ← forall_pow_add_one_eq_self_iff_dvd,
    Nat.sub_add_cancel (Nat.one_le_pow _ _ (by lia))]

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

section Units

/-- If a nontrivial monoid with zero with left cancellation (`IsLeftCancelMulZero`) has
`Nat.card ≡ 1 (mod m)`, then `m` divides the order of its unit group. `Nat.card` is `0` on an
infinite type, where `m = 1`. -/
theorem dvd_natCard_units_of_natCard_modEq {A : Type*} [MonoidWithZero A] [IsLeftCancelMulZero A]
    [Nontrivial A] {m : ℕ} (h : Nat.card A ≡ 1 [MOD m]) : m ∣ Nat.card Aˣ := by
  rcases Nat.eq_zero_or_pos (Nat.card A) with h0 | h0
  · -- An infinite type forces `m = 1`.
    rw [h0] at h
    rw [Nat.dvd_one.1 (Nat.modEq_zero_iff_dvd.1 h.symm)]
    exact one_dvd _
  · -- A finite one is a group with zero, with `card - 1` units.
    have : Finite A := Nat.finite_of_card_ne_zero h0.ne'
    have := Fintype.ofFinite A
    classical
    let _ : GroupWithZero A := Fintype.groupWithZeroOfCancel A
    rw [Nat.card_units]
    exact h.symm.dvd'

end Units

section NatCast

/-- **A prime that does not divide `Nat.card R` of a nontrivial ring `R` is nonzero in it.** The
hypothesis makes `R` finite, because `Nat.card R = 0` for an infinite `R`. If `(p : R) = 0`, then
the characteristic is a divisor of `p` other than one, so it is `p`. The characteristic also
divides `Nat.card R`. -/
theorem natCast_ne_zero_of_not_dvd_natCard {R : Type*} [NonAssocRing R] [Nontrivial R]
    {p : ℕ} (hp : p.Prime) (h : ¬p ∣ Nat.card R) : (p : R) ≠ 0 := by
  have : Finite R := Nat.finite_of_card_ne_zero fun h0 ↦ h (by rw [h0]; exact dvd_zero p)
  intro hp0
  have hchar : ringChar R = p :=
    ((Nat.dvd_prime hp).mp ((ringChar.spec R p).1 hp0)).resolve_left CharP.ringChar_ne_one
  let := Fintype.ofFinite R
  apply h
  rw [← hchar, Nat.card_eq_fintype_card]
  exact (ringChar.spec R _).1 (Nat.cast_card_eq_zero R)

/-- A ring whose order is two modulo three does not have characteristic three. -/
theorem three_ne_zero_of_card_mod_three_eq_two {R : Type*} [NonAssocRing R]
    (hq : Nat.card R % 3 = 2) : (3 : R) ≠ 0 := by
  have : Finite R := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial R := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  exact_mod_cast natCast_ne_zero_of_not_dvd_natCard Nat.prime_three (by omega)

end NatCast

end TauCeti.FiniteField
