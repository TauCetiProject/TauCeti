/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Sign.Basic
public import Mathlib.Data.Set.Card
import Mathlib.Algebra.Group.Int.Units

/-!
# Basic facts about the sign

In a linearly ordered division ring, the sign of `x` is `x / |x|`. This is the division form of
Mathlib's `sign_mul_abs`, and it holds at `0` too, since both sides vanish there. Inverses keep
the sign, so the sign of a quotient is the product of the signs, as for Mathlib's `sign_mul`.

The identity `sign x * x = |x|` only needs the order of the ring to be compatible with the addition.

In a linearly ordered ring, not necessarily strictly ordered, the sign of a nonzero `1 - x ^ k` is
read off from where `x` lies relative to `± 1`: it is negative for `x > 1`, negative for `x < -1`
and `k` even, and positive otherwise.

In a strictly ordered linear ring (`IsStrictOrderedRing`), prescribing the signs of finitely many
elements amounts to a single equation, the vanishing of a sum of squares, together with finitely
many strict inequalities.

In a strictly ordered linear ring, multiplying `lc ^ a` and `lc ^ b` by a common nonzero factor `u`
does not change the sign of the product, so when `a + b` is odd the two signs multiply to the sign
of `lc`.

The nonzero values `1` and `-1` of `SignType.cast` are units in any monoid with zero and a
distributive negation.

## Main results

* `TauCeti.sign_eq_div_abs`: `sign x = x / |x|`.
* `TauCeti.sign_mul_self`: `sign x * x = |x|`.
* `TauCeti.sign_inv`, `TauCeti.sign_div`: inverses keep the sign, and the sign of a quotient is
  the product of the signs.
* `TauCeti.sign_one_sub_pow`: the sign of a nonzero `1 - x ^ k`.
* `TauCeti.forall_sign_eq_iff_sum_sq_eq_zero_and_pos`: in a strictly ordered linear ring,
  prescribed signs of the entries of a finite family as one sum-of-squares equation and positivity
  conditions.
* `TauCeti.coe_sign_mul_coe_sign_of_ne_zero`: the sign of a nonzero element squares to `1`.
* `TauCeti.sign_eq_neg_one_or_eq_one`: the sign of a nonzero element is `-1` or `1`.
* `TauCeti.sign_eq_and_eq_of_sign_mul_eq`: `sign a * d = sign a' * d'` with `a` nonzero and
  `d, d'` negative forces `sign a = sign a'` and `d = d'`.
* `TauCeti.sign_mul_pow_mul_sign_mul_pow_of_ne_zero`: the product of the signs of `u * lc ^ a`
  and `u * lc ^ b` is the sign of `lc` when `u ≠ 0` and `a + b` is odd, in a strictly ordered
  linear ring.
* `TauCeti.coe_units_eq_sign_iff`: a unit of `ℤ` is the sign of a nonzero `x` exactly when it is
  `1` exactly when `x` is positive.
* `TauCeti.sum_sign_eq_ncard_pos_sub_ncard_neg`: for a finite family in a preorder, `∑ sign wᵢ`,
  cast into an additive commutative group with one, is the number of positive `wᵢ` minus the
  number of negative ones.
* `SignType.isUnit_of_mem_range_cast`: a nonzero element of the range of `SignType.cast`, that is
  `1` or `-1`, is a unit.
* `SignType.sign_eq_self`: a sign is its own sign.
* `SignType.coe_injective`, `SignType.coe_inj`: in characteristic zero the cast of signs is
  injective.
* `SignType.abs_coe_of_ne_zero`, `SignType.abs_coe_eq_one_iff`, `SignType.coe_mul_le_abs`: the
  image of a nonzero sign has absolute value `1`, in a nontrivial ring only the image of a nonzero
  sign does, and multiplying by the image of a sign does not exceed the absolute value.
* `SignType.coe_eq_neg_one_or_eq_zero_or_eq_one`: the image of a sign is `-1`, `0` or `1`.
* `SignType.coe_update_of_eq_zero`: updating a vanishing coordinate of a sign vector to `a` adds
  `a` at that coordinate to its image.
* `SignType.eq_and_eq_of_coe_add_mul_eq`: `a + m b = a' + m b'` in `ℤ` with `m ≥ 2` and nonzero
  signs `b`, `b'` forces `b = b'` and `a = a'`.
* `Int.mem_range_signType_cast_iff`: an integer is the image of a sign if and only if it lies
  between `-1` and `1`.
* `Int.coe_sign_of_bounds`: taking the sign preserves every integer in that range.
-/

public section

namespace TauCeti

/-- In a linearly ordered division ring, the sign of `x` is `x / |x|`. -/
theorem sign_eq_div_abs {α : Type*} [DivisionRing α] [LinearOrder α] [IsStrictOrderedRing α]
    (x : α) : (SignType.sign x : α) = x / |x| := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · rw [eq_div_iff (abs_ne_zero.2 hx), sign_mul_abs]

/-- The sign of `x` times `x` is `|x|`, when the order of the ring is only compatible with the
addition. Mathlib's `sign_mul_self` asks for a strictly ordered ring. -/
@[simp]
protected theorem sign_mul_self {α : Type*} [NonAssocRing α] [LinearOrder α] [IsOrderedAddMonoid α]
    (x : α) : (SignType.sign x : α) * x = |x| := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [sign_neg h, abs_of_neg h]
  · simp
  · simp [sign_pos h, abs_of_pos h]

/-- In a linearly ordered division ring, inverting does not change the sign. -/
@[simp]
theorem sign_inv {α : Type*} [DivisionRing α] [LinearOrder α] [IsStrictOrderedRing α] (x : α) :
    SignType.sign x⁻¹ = SignType.sign x :=
  map_inv₀ signHom x

/-- In a linearly ordered division ring, the sign of a quotient is the product of the signs. -/
@[simp]
theorem sign_div {α : Type*} [DivisionRing α] [LinearOrder α] [IsStrictOrderedRing α] (x y : α) :
    SignType.sign (x / y) = SignType.sign x * SignType.sign y :=
  map_div₀ signHom x y

/-- The sign of `1 - x ^ k` in a linearly ordered ring, not necessarily strictly ordered, when it
is nonzero: negative for `x > 1`, negative for `x < -1` and `k` even, and positive otherwise. -/
theorem sign_one_sub_pow {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] {x : R}
    {k : ℕ} (h : 1 - x ^ k ≠ 0) :
    SignType.sign (1 - x ^ k) =
      (if 1 < x then -1 else 1) * (if x < -1 then (-1) ^ (k + 1) else 1) := by
  have : Nontrivial R := ⟨⟨_, _, h⟩⟩
  have hneg_one : (-1 : R) < 1 := neg_one_lt_zero.trans zero_lt_one
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp at h
  rcases lt_or_ge 1 x with hx | hx
  · simp [hx, not_lt.2 (hneg_one.trans hx).le, sign_neg (sub_neg.2 (one_lt_pow₀ hx hk.ne'))]
  rcases lt_or_ge x (-1) with hx' | hx'
  · have hy : 1 < (-x) ^ k := one_lt_pow₀ (lt_neg_of_lt_neg hx') hk.ne'
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_pow] at hy
      simp [hx', not_lt.2 hx, sign_neg (sub_neg.2 hy), he.add_one.neg_one_pow]
    · rw [ho.neg_pow, lt_neg] at hy
      simp [hx', not_lt.2 hx, sign_pos (sub_pos.2 (hy.trans hneg_one)), ho.add_one.neg_one_pow]
  · have : x ^ k ≤ 1 := (le_abs_self _).trans <| by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg x) (abs_le.2 ⟨hx', hx⟩)
    simp [not_lt.2 hx, not_lt.2 hx', sign_pos (lt_of_le_of_ne (sub_nonneg.2 this) (Ne.symm h))]

/-- In a strictly ordered linear ring, prescribed signs `ε` of the entries of a finite family `a`
amount to a single equation, the vanishing of the sum of the squares of the `a i` with `ε i = 0`,
together with the positivity of `ε i * a i` for the other `i`. -/
theorem forall_sign_eq_iff_sum_sq_eq_zero_and_pos {ι R : Type*} [Fintype ι] [Ring R]
    [LinearOrder R] [IsStrictOrderedRing R] (a : ι → R) (ε : ι → SignType) :
    (∀ i, SignType.sign (a i) = ε i) ↔
      ∑ i with ε i = 0, a i ^ 2 = 0 ∧ ∀ i, 0 < if ε i = 0 then 1 else (ε i : R) * a i := by
  have (b : R) (δ : SignType) :
      SignType.sign b = δ ↔ (δ = 0 → b = 0) ∧ 0 < if δ = 0 then 1 else (δ : R) * b := by
    rcases δ with _ | _ | _ <;> simp [sign_eq_zero_iff, sign_eq_neg_one_iff, sign_eq_one_iff]
  simp only [Finset.sum_sq_eq_zero_iff, Finset.mem_filter, Finset.mem_univ, true_and, this,
    forall_and]

/-- In a linear order with zero, the sign of a nonzero element squares to `1`, cast into any
`MulOneClass` with a zero and distributive negation. -/
theorem coe_sign_mul_coe_sign_of_ne_zero {R α : Type*} [Zero R] [LinearOrder R]
    [Zero α] [MulOneClass α] [HasDistribNeg α] {r : R} (hr : r ≠ 0) :
    (SignType.sign r : α) * SignType.sign r = 1 := by
  rcases lt_or_gt_of_ne hr with hr | hr <;> simp [sign_neg, sign_pos, hr]

/-- In a linear order with zero, the sign of a nonzero element is `-1` or `1`. -/
theorem sign_eq_neg_one_or_eq_one {α : Type*} [Zero α] [LinearOrder α] {a : α} (ha : a ≠ 0) :
    SignType.sign a = -1 ∨ SignType.sign a = 1 :=
  ha.lt_or_gt.imp sign_eq_neg_one_iff.2 sign_eq_one_iff.2

/-- In a linearly ordered ring, a nonzero sign times a negative element determines both: if
`sign a * d = sign a' * d'` with `a ≠ 0` and `d, d' < 0`, then `sign a = sign a'` and `d = d'`.
Then `a' ≠ 0` too, since the left side does not vanish. -/
theorem sign_eq_and_eq_of_sign_mul_eq {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
    {a a' d d' : R} (ha : a ≠ 0) (hd : d < 0) (hd' : d' < 0)
    (h : (SignType.sign a : R) * d = SignType.sign a' * d') :
    SignType.sign a = SignType.sign a' ∧ d = d' := by
  have ha' : a' ≠ 0 := by
    rintro rfl
    rcases sign_eq_neg_one_or_eq_one ha with h₁ | h₁ <;> simp [h₁, hd.ne] at h
  rcases sign_eq_neg_one_or_eq_one ha with h₁ | h₁ <;>
    rcases sign_eq_neg_one_or_eq_one ha' with h₂ | h₂ <;>
    rw [h₁, h₂] at h ⊢ <;>
    simp only [SignType.coe_neg, SignType.coe_one, neg_mul, one_mul, neg_inj] at h
  · exact ⟨rfl, h⟩
  · exact (lt_asymm hd' (h ▸ neg_pos.2 hd)).elim
  · exact (lt_asymm hd (h ▸ neg_pos.2 hd')).elim
  · exact ⟨rfl, h⟩

/-- In a strictly ordered linear ring, if `u ≠ 0` and `a + b` is odd, the signs of `u * lc ^ a` and
`u * lc ^ b` multiply to the sign of `lc`, cast into any `MulZeroOneClass` with distributive
negation. -/
theorem sign_mul_pow_mul_sign_mul_pow_of_ne_zero {K α : Type*} [Ring K] [LinearOrder K]
    [IsStrictOrderedRing K] [MulZeroOneClass α] [HasDistribNeg α] {u : K} (hu : u ≠ 0) (lc : K)
    {a b : ℕ} (hab : Odd (a + b)) :
    (SignType.sign (u * lc ^ a) : α) * SignType.sign (u * lc ^ b) = SignType.sign lc := by
  rw [← SignType.coe_mul, sign_mul, sign_mul, sign_pow, sign_pow, mul_mul_mul_comm,
    SignType.mul_self_eq_one_iff.2 (sign_ne_zero.2 hu), one_mul, ← pow_add, SignType.pow_odd _ hab]

/-- In a linear order with zero, a unit `u` of `ℤ` is the sign of a nonzero `x` exactly when `u` is
`1` exactly when `x` is positive. -/
theorem coe_units_eq_sign_iff {R : Type*} [Zero R] [LinearOrder R] {u : ℤˣ} {x : R}
    (hx : x ≠ 0) : (u : ℤ) = SignType.sign x ↔ (u = 1 ↔ 0 < x) := by
  have : (-1 : ℤˣ) ≠ 1 := by decide
  rcases Int.units_eq_one_or u with rfl | rfl <;> rcases lt_or_gt_of_ne hx with hx | hx <;>
    simp [sign_neg, sign_pos, hx, lt_asymm hx, this]

/-- For a finite family `w` in a preorder with zero, `∑ sign wᵢ`, cast into an additive
commutative group with one, is the number of positive `wᵢ` minus the number of negative ones. -/
theorem sum_sign_eq_ncard_pos_sub_ncard_neg {ι α R : Type*} [Fintype ι] [Zero α] [Preorder α]
    [DecidableLT α] [AddCommGroupWithOne R] (w : ι → α) :
    ∑ i, (SignType.sign (w i) : R) = ({i | 0 < w i}.ncard : R) - {i | w i < 0}.ncard := by
  classical
  have h (i : ι) : (SignType.sign (w i) : R) =
      (if 0 < w i then 1 else 0) - (if w i < 0 then 1 else 0) := by
    by_cases hp : 0 < w i
    · simp [sign_pos hp, hp, hp.not_gt]
    · by_cases hn : w i < 0
      · simp [sign_neg hn, hp, hn]
      · simp [sign_apply, hp, hn]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_boole, Set.ncard_eq_toFinset_card',
    Set.toFinset_ofPred]

end TauCeti

namespace SignType

/-- A nonzero element of the range of `SignType.cast`, that is `1` or `-1`, is a unit. -/
theorem isUnit_of_mem_range_cast {R : Type*} [MonoidWithZero R] [HasDistribNeg R]
    {r : R} (h : r ∈ Set.range SignType.cast) (h0 : r ≠ 0) : IsUnit r := by
  obtain ⟨s, rfl⟩ := h
  rcases s with _ | _ | _
  · exact absurd rfl h0
  · simp
  · simp

/-- A sign, viewed in the linearly ordered type `SignType`, is its own sign. -/
@[simp]
theorem sign_eq_self (s : SignType) : sign s = s := by
  cases s <;> rfl

/-- The cast of signs into an additive group with one of characteristic zero is injective. -/
theorem coe_injective {R : Type*} [AddGroupWithOne R] [CharZero R] :
    Function.Injective ((↑) : SignType → R) := fun a b h ↦
  (by decide : Function.Injective ((↑) : SignType → ℤ))
    (Int.cast_injective (α := R) (by rw [intCast_cast, intCast_cast, h]))

/-- Two signs have the same image in an additive group with one of characteristic zero exactly when
they are equal. -/
@[simp, norm_cast]
theorem coe_inj {R : Type*} [AddGroupWithOne R] [CharZero R] {a b : SignType} :
    (a : R) = b ↔ a = b :=
  coe_injective.eq_iff

/-- The image of a nonzero sign in a linearly ordered ring has absolute value `1`. -/
@[simp]
theorem abs_coe_of_ne_zero {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] {s : SignType}
    (h : s ≠ 0) : |(s : R)| = 1 := by
  cases s <;> simp_all

/-- The image of a sign in a nontrivial linearly ordered ring has absolute value `1` exactly when
the sign is nonzero. -/
@[simp]
theorem abs_coe_eq_one_iff {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] [Nontrivial R]
    {s : SignType} : |(s : R)| = 1 ↔ s ≠ 0 := by
  cases s <;> simp

/-- Multiplying by the image of a sign does not exceed the absolute value. -/
theorem coe_mul_le_abs {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R] (s : SignType)
    (a : R) : (s : R) * a ≤ |a| := by
  cases s
  · simp
  · simpa using neg_le_abs a
  · simpa using le_abs_self a

/-- The image of a sign in a type with zero, one and negation is `-1`, `0` or `1`. -/
theorem coe_eq_neg_one_or_eq_zero_or_eq_one {R : Type*} [Zero R] [One R] [Neg R] (s : SignType) :
    (s : R) = -1 ∨ (s : R) = 0 ∨ (s : R) = 1 := by
  cases s <;> simp

/-- Signs can be read off a combination `a + m b` with `m ≥ 2` and `b ≠ 0`: if
`a + m b = a' + m b'` in `ℤ` for signs with `b, b' ≠ 0`, then `b = b'` and `a = a'`. The
hypotheses on `b` and `b'` cannot be dropped: `1 + 2 · 0 = -1 + 2 · 1`. -/
theorem eq_and_eq_of_coe_add_mul_eq {m : ℕ} (hm : 1 < m) {a a' b b' : SignType} (hb : b ≠ 0)
    (hb' : b' ≠ 0) (h : (a : ℤ) + m * b = a' + m * b') : b = b' ∧ a = a' := by
  cases a <;> cases a' <;> cases b <;> cases b' <;> simp at hb hb' h ⊢ <;> omega

/-- Updating a vanishing coordinate `i` of a sign vector to `a` adds `a` at `i` to its image:
`σ[i ↦ a] = σ + a eᵢ` when `σ i = 0`. -/
theorem coe_update_of_eq_zero {ι R : Type*} [DecidableEq ι] [AddGroupWithOne R]
    {σ : ι → SignType} {i : ι} (hσ : σ i = 0) (a : SignType) :
    (fun k ↦ (Function.update σ i a k : R)) = (fun k ↦ (σ k : R)) + Pi.single i (a : R) := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp [hσ]
  · simp [hk]

end SignType

namespace Int

/-- An integer is the image of a sign if and only if it lies between `-1` and `1`. -/
theorem mem_range_signType_cast_iff {x : ℤ} :
    x ∈ Set.range SignType.cast ↔ -1 ≤ x ∧ x ≤ 1 := by
  constructor
  · rintro ⟨s, rfl⟩
    cases s <;> simp
  · intro h
    obtain rfl | rfl | rfl : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    exacts [⟨-1, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩]

/-- An integer between `-1` and `1` is the integer value of its sign. -/
theorem coe_sign_of_bounds {z : ℤ} (hl : -1 ≤ z) (hu : z ≤ 1) :
    (SignType.sign z : ℤ) = z := by
  obtain ⟨s, rfl⟩ := mem_range_signType_cast_iff.mpr ⟨hl, hu⟩
  cases s <;> decide

end Int
