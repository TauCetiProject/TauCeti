/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.CharAndCard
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
* `TauCeti.FiniteField.natCast_natCard_ne_zero`: the order of a finite field is nonzero in every
  nonzero ring whose characteristic is prime to that of the field.
* `TauCeti.FiniteField.natCast_natCard_eq_zero`: the order of a finite field `K` is zero in
  every `K`-algebra. More generally so is `Nat.card K` for every commutative ring `K`.
* `TauCeti.FiniteField.natCard_eq_ringChar_pow_log`: the order of a finite field is the
  indicated power of its characteristic.
* `TauCeti.FiniteField.exists_prime_charP_eq_pow`: if a domain has `q ^ k` elements, `q ≠ 0`,
  then `q` is a power of its prime characteristic.
* `TauCeti.FiniteField.exists_expChar_eq_pow`: if a ring contains a field with `q ^ k` elements,
  `q ≠ 0`, then `q` is a power of its exponential characteristic.
* `TauCeti.FiniteField.isUnit_natCast_natCard_iff`: the order of a finite field is invertible in a
  semiring exactly when its characteristic is.
* `TauCeti.FiniteField.charP_of_natCard_eq_prime_pow`: a domain with `p ^ f` elements, `p` prime,
  has characteristic `p`.
* `TauCeti.FiniteField.odd_card_of_not_isSquare`: a finite field with a nonsquare has odd order.
* `TauCeti.FiniteField.ringChar_ne_two_of_odd_card`: a finite field of odd order does not have
  characteristic two.
* `TauCeti.FiniteField.natCard_ne_two_of_sq_add_self_add_one_eq_zero`,
  `TauCeti.FiniteField.natCard_ne_three_of_sq_add_one_eq_zero`: a field with a root of
  `X² + X + 1` is not `𝔽₂`, and one with a root of `X² + 1` is not `𝔽₃`.
* `TauCeti.FiniteField.forall_pow_add_one_eq_self_iff_dvd`: in a finite field `F`, every element
  satisfies `x ^ (i + 1) = x` exactly when `#F - 1 ∣ i`.
* `FiniteField.pow_card_sub_one`: `x ^ (q - 1) = if x ≠ 0 then 1 else 0` in a finite field with
  `q` elements.
* `TauCeti.FiniteField.forall_pow_pow_eq_self_iff_dvd`: in a field with `p ^ n` elements, `1 < p`,
  every element is fixed by `x ↦ x ^ p ^ m` exactly when `n ∣ m`.
* `TauCeti.FiniteField.pow_natCard_module`: scalars of a finite vector space `V` satisfy
  `c ^ Nat.card V = c`.
* `TauCeti.FiniteField.card_sub_one_dvd_card_sub_one`: in a finite extension `F'/F` of finite
  fields, `#F - 1 ∣ #F' - 1`.
* `TauCeti.FiniteField.natCast_natCard_units_ne_zero`: the order of `Kˣ` is nonzero in `K` if `Kˣ`
  is finite and `K` is a nontrivial ring without zero divisors.
* `TauCeti.FiniteField.dvd_natCard_units_of_natCard_modEq`: if a nontrivial monoid with zero with
  left cancellation (`IsLeftCancelMulZero`) has `Nat.card ≡ 1 (mod m)`, then `m` divides the order
  of its unit group.
* `TauCeti.FiniteField.card_div_two_eq_mul_card_div_two`: in a finite extension `F'/F` of finite
  fields of odd order, `#F' / 2 = ((#F' - 1) / (#F - 1)) * (#F / 2)`.

## References

* `FiniteField.pow_card_sub_one` is adapted from B. Braams, `lean-POLY`, file
  `POLY/FiniteField/ChevalleyWarning.lean`, <https://github.com/bjbraams/lean-POLY>.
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

/-- If a domain `K` has `Nat.card K = q ^ k` with `q ≠ 0`, then `q` is a power `p ^ n` of the
characteristic `p` of `K`, which is prime: `K` is then a finite field, so `k ≠ 0` as `K` is
nontrivial, and `q` divides its order, a power of `p`. -/
theorem exists_prime_charP_eq_pow {K : Type*} [CommRing K] [IsDomain K] {q k : ℕ} (hq : q ≠ 0)
    (hK : Nat.card K = q ^ k) : ∃ p n : ℕ, p.Prime ∧ CharP K p ∧ q = p ^ n := by
  classical
  have := finite_of_natCard_eq_pow hq hK
  have hchar := ringChar.charP K
  let := Fintype.ofFinite K
  let := Fintype.fieldOfDomain K
  obtain ⟨m, hp, hm⟩ := FiniteField.card K (ringChar K)
  have hdvd : q ∣ ringChar K ^ (m : ℕ) := by
    rw [← hm, ← Nat.card_eq_fintype_card, hK]
    exact dvd_pow_self q (ne_zero_of_natCard_eq_pow hK)
  obtain ⟨n, -, rfl⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨ringChar K, n, hp, hchar, rfl⟩

/-- If a nontrivial ring `K` is an algebra over a field `k₀` with `Nat.card k₀ = q ^ k`, `q ≠ 0`,
then `q` is a power `p ^ n` of the exponential characteristic `p` of `K`: it is a power of
the prime characteristic of `k₀` (`TauCeti.FiniteField.exists_prime_charP_eq_pow`), which `K`
inherits along the injective map `k₀ → K`. -/
theorem exists_expChar_eq_pow {k₀ K : Type*} [Field k₀] [Semiring K] [Nontrivial K]
    [Algebra k₀ K] {q k : ℕ} (hq : q ≠ 0) (hk₀ : Nat.card k₀ = q ^ k) :
    ∃ p n : ℕ, ExpChar K p ∧ q = p ^ n := by
  obtain ⟨p, n, hp, _, rfl⟩ := exists_prime_charP_eq_pow hq hk₀
  have := ExpChar.prime (R := k₀) hp
  exact ⟨p, n, expChar_of_injective_algebraMap (algebraMap k₀ K).injective p, rfl⟩

/-- The order of a finite field is invertible in a semiring exactly when its characteristic is. -/
theorem isUnit_natCast_natCard_iff {K R : Type*} [Field K] [Finite K] [Semiring R] :
    IsUnit (Nat.card K : R) ↔ IsUnit (ringChar K : R) := by
  have h : Nat.log (ringChar K) (Nat.card K) ≠ 0 := fun h ↦ by
    simpa [h, Finite.one_lt_card.ne'] using natCard_eq_ringChar_pow_log K
  rw [natCard_eq_ringChar_pow_log, Nat.cast_pow, isUnit_pow_iff h]

/-- **The order of a finite field is prime to every integer nonzero in it.** If `(n : K) ≠ 0` in a
finite field `K`, then `Nat.card K = p ^ k` and `n` are coprime, `p` being the characteristic. -/
theorem natCard_coprime_of_natCast_ne_zero {K : Type*} [Field K] [Finite K] {n : ℕ}
    (hn : (n : K) ≠ 0) : (Nat.card K).Coprime n := by
  let := Fintype.ofFinite K
  obtain ⟨k, hp, hcard⟩ := FiniteField.card K (ringChar K)
  rw [Nat.card_eq_fintype_card, hcard]
  exact Nat.Coprime.pow_left _ (hp.coprime_iff_not_dvd.2 fun h ↦ hn ((ringChar.spec K n).2 h))

/-- The order of a finite field `K` is nonzero in every ring with `1 ≠ 0` whose characteristic is
prime to that of `K`. -/
theorem natCast_natCard_ne_zero {K : Type*} [Field K] [Finite K] {p : ℕ}
    (hp : p.Coprime (ringChar K)) (R : Type*) [AddMonoidWithOne R] [NeZero (1 : R)] [CharP R p] :
    (Nat.card K : R) ≠ 0 := by
  rw [Ne, CharP.cast_eq_zero_iff R p, natCard_eq_ringChar_pow_log K]
  intro h
  obtain rfl : p = 1 := (hp.pow_right _).eq_one_of_dvd h
  exact one_ne_zero (α := R) (Nat.cast_one.symm.trans (CharP.cast_eq_zero R 1))

/-- The order of a finite field `K` is zero in every `K`-algebra. This holds for every commutative
ring `K`, where `Nat.card K = 0` if `K` is infinite. -/
@[simp]
theorem natCast_natCard_eq_zero (K R : Type*) [CommRing K] [Semiring R] [Algebra K R] :
    (Nat.card K : R) = 0 := by
  rcases finite_or_infinite K with _ | _
  · have := Fintype.ofFinite K
    rw [← map_natCast (algebraMap K R), Nat.card_eq_fintype_card, Nat.cast_card_eq_zero, map_zero]
  · rw [Nat.card_eq_zero_of_infinite, Nat.cast_zero]

/-- A commutative domain with `p ^ f` elements, `p` prime, has characteristic `p`. This is the
`Nat.card` form of Mathlib's `charP_of_card_eq_prime_pow`; the cardinality equation already makes
the domain finite. -/
theorem charP_of_natCard_eq_prime_pow {R : Type*} [CommRing R] [IsDomain R] {p f : ℕ}
    [hp : Fact p.Prime] (hR : Nat.card R = p ^ f) : CharP R p := by
  have := finite_of_natCard_eq_pow hp.out.ne_zero hR
  let := Fintype.ofFinite R
  exact charP_of_card_eq_prime_pow (Fintype.card_eq_nat_card.trans hR)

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

/-- In a finite field with `q` elements, `x ^ (q - 1)` is `1` for `x ≠ 0` and `0` for `x = 0`;
this is the shape of Mathlib's `ZMod.pow_card_sub_one` for an arbitrary finite field. -/
theorem _root_.FiniteField.pow_card_sub_one {K : Type*} [GroupWithZero K] [Fintype K]
    [DecidableEq K] (x : K) :
    x ^ (Fintype.card K - 1) = if x ≠ 0 then 1 else 0 := by
  split_ifs with hx
  · exact FiniteField.pow_card_sub_one_eq_one x hx
  · have := Fintype.one_lt_card (α := K)
    rw [not_not.mp hx, zero_pow (by omega)]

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

/-- For a finite vector space `V` over a field `K`, every scalar is fixed by the power map of
exponent `Nat.card V`. If `V ≠ 0` then `K` is finite and `Nat.card V` is a power of its order. The
case `V = K` is `TauCeti.pow_natCard`. -/
theorem pow_natCard_module {K : Type*} [Field K] (V : Type*) [AddCommGroup V] [Module K V]
    [Finite V] (c : K) : c ^ Nat.card V = c := by
  rcases subsingleton_or_nontrivial V with _ | _
  · simp
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have : Finite K := .of_injective _ (smul_left_injective K hv)
  have := Fintype.ofFinite K
  rw [Module.natCard_eq_pow_finrank (K := K), Nat.card_eq_fintype_card, FiniteField.pow_card_pow]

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

/-- The order of the unit group `Kˣ` is nonzero in `K`, for a nontrivial ring `K` without zero
divisors whose unit group is finite. For a finite field with `q` elements it is `q - 1 = -1`. -/
theorem natCast_natCard_units_ne_zero (K : Type*) [Ring K] [NoZeroDivisors K] [Nontrivial K]
    [Finite Kˣ] : (Nat.card Kˣ : K) ≠ 0 := by
  classical
  have := Fintype.ofFinite Kˣ
  simpa [Nat.card_eq_fintype_card] using
    FiniteField.card_cast_subgroup_card_ne_zero (⊤ : Subgroup Kˣ)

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

end TauCeti.FiniteField
