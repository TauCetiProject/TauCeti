/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.NumberTheory.KloostermanSum.StationaryPhase
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.ZMod.LocalRing

/-!
# Untwisted Kloosterman sums modulo a prime power

For a prime `p`, an exponent `k` and `m, n ∈ ZMod (p ^ k)`, the untwisted Kloosterman sum modulo
`p ^ k` is `S(m, n; p ^ k) = K(1, ψ; m, n) = ∑_{x ∈ (ZMod (p ^ k))ˣ} ψ(m x + n x⁻¹)` with
`ψ = ZMod.stdAddChar`, that is `ψ(x) = e(x / p ^ k)`. This file evaluates it in two cases.
Both proofs use the stationary phase of `TauCeti.NumberTheory.KloostermanSum.StationaryPhase`
with `t = p ^ (k - ⌊k / 2⌋)`, so that `t * t = 0`.

* **Non-square case.** For every `k ≥ 2` and every prime `p`: if `m n` is not a square modulo
  `p`, then `S(m, n; p ^ k) = 0`. A unit `x` that contributes satisfies
  `m x ≡ n x⁻¹ (mod p)`, and then `m n ≡ (m x)² (mod p)`.
* **Even exponent.** For an odd prime `p`, `k = 2 h` with `h ≥ 1`, `m n` a unit and
  `m n = ℓ²`: `S(m, n; p ^ (2 h)) = p ^ h (ψ(2 ℓ) + ψ(-2 ℓ)) = 2 p ^ h Re e(2 ℓ / p ^ (2 h))`.
  After the substitution `x ↦ ℓ m⁻¹ x` the sum is `S(ℓ, ℓ; p ^ (2 h))`. The units that contribute
  to it are the `x` with `x ≡ ±1 (mod p ^ h)`. For each of them `x + x⁻¹ = ±2`, and there are
  `p ^ h` of them in each of the two classes.

The odd-exponent evaluation, with the quadratic Gauss sum, is not in this file.

## Main results

* `TauCeti.kloostermanSum_zmod_primePow_eq_zero`: `S(m, n; p ^ k) = 0` for `k ≥ 2` when `m n` is
  not a square modulo `p`, for every primitive additive character of `ZMod (p ^ k)`.
* `TauCeti.kloostermanSum_zmod_primePow_even`: the even-exponent evaluation
  `K(1, ψ; m, n) = p ^ h (ψ(2 ℓ) + ψ(-2 ℓ))` modulo `p ^ (2 h)`, for every primitive `ψ`.
* `TauCeti.kloostermanSum_zmod_primePow_even_eq_re`: the same evaluation for
  `ψ = ZMod.stdAddChar`, in the form `2 p ^ h Re(ψ(2 ℓ))`.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium Publications 53, 2004,
  Chapter 12, §12.3.
-/

public section

open Finset

namespace TauCeti

variable {R' : Type*} [CommRing R']

/-- In `ZMod (r * r)`, `r w = 0` if and only if `w` reduces to zero modulo `r`. -/
private theorem natCast_mul_eq_zero_iff {r c : ℕ} (hr : r ≠ 0) (hc : c = r * r) (hrc : r ∣ c)
    (w : ZMod c) : (r : ZMod c) * w = 0 ↔ ZMod.castHom hrc (ZMod r) w = 0 := by
  subst hc
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective w
  have hcast : (r : ZMod (r * r)) * (j : ZMod (r * r)) = ((r * j : ℤ) : ZMod (r * r)) := by
    push_cast; ring
  rw [hcast, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd, ZMod.intCast_zmod_eq_zero_iff_dvd,
    Nat.cast_mul]
  exact mul_dvd_mul_iff_left (by exact_mod_cast hr)

/-- In `ZMod c` with `c ∣ r * r`, an element that reduces to zero modulo `r` has square zero. -/
private theorem mul_self_eq_zero_of_castHom_eq_zero {r c : ℕ} (hc : c ∣ r * r) (hrc : r ∣ c)
    {w : ZMod c} (hw : ZMod.castHom hrc (ZMod r) w = 0) : w * w = 0 := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective w
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hw
  obtain ⟨j, rfl⟩ := hw
  rw [← Int.cast_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact (Int.natCast_dvd_natCast.2 hc).trans ⟨j * j, by push_cast; ring⟩

/-- Each fibre of the reduction `(ZMod (r * r))ˣ → (ZMod r)ˣ` has `r` elements. -/
private theorem card_filter_unitsMap_eq {r c : ℕ} [NeZero r] [NeZero c] (hc : c = r * r)
    (hrc : r ∣ c) (y : (ZMod r)ˣ) : #{x : (ZMod c)ˣ | ZMod.unitsMap hrc x = y} = r := by
  have hfib (z : (ZMod r)ˣ) : #{x : (ZMod c)ˣ | ZMod.unitsMap hrc x = z} =
      #{x : (ZMod c)ˣ | ZMod.unitsMap hrc x = y} :=
    MonoidHom.card_fiber_eq_of_mem_range _ (ZMod.unitsMap_surjective hrc z)
      (ZMod.unitsMap_surjective hrc y)
  have hsum := card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod c)ˣ)) (t := univ)
    (f := ZMod.unitsMap hrc) fun _ _ ↦ mem_coe.2 (mem_univ _)
  simp only [hfib, sum_const, card_univ, smul_eq_mul, ZMod.card_units_eq_totient, hc] at hsum
  have htot := Nat.totient_gcd_mul_totient_mul r r
  rw [Nat.gcd_self, hsum] at htot
  have hpos : 0 < r.totient * r.totient := by
    have := Nat.totient_pos.2 (NeZero.pos r)
    positivity
  exact Nat.eq_of_mul_eq_mul_left hpos (by rw [← htot]; ring)

/-- For an odd prime `p` and `h ≠ 0`, the square roots of one in `ZMod (p ^ h)` are `1` and
`-1`. -/
private theorem eq_one_or_eq_neg_one_of_mul_self_eq_one {p h : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hh : h ≠ 0) {z : ZMod (p ^ h)} (hz : z * z = 1) : z = 1 ∨ z = -1 := by
  have : NeZero h := ⟨hh⟩
  have h2 : IsUnit ((z + 1) + -(z - 1)) := by
    rw [show (z + 1) + -(z - 1) = ((2 : ℕ) : ZMod (p ^ h)) by push_cast; ring,
      ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
  have hprod : (z + 1) * (z - 1) = 0 := by linear_combination hz
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add h2 with hu | hu
  · exact Or.inl (sub_eq_zero.1 (hu.mul_right_eq_zero.1 hprod))
  · have hu' : IsUnit (z - 1) := by simpa using hu.neg
    exact Or.inr (eq_neg_of_add_eq_zero_left (hu'.mul_left_eq_zero.1 hprod))

/-- For an odd prime `p`, `h ≠ 0` and a unit `ℓ`, a unit `x` of `ZMod (p ^ (2 h))` satisfies
`p ^ h (ℓ x - ℓ x⁻¹) = 0` if and only if `x ≡ ±1 (mod p ^ h)`. -/
private theorem natCast_mul_eq_zero_iff_unitsMap {p h : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hh : h ≠ 0) (hrc : p ^ h ∣ p ^ (2 * h)) {ℓ : ZMod (p ^ (2 * h))} (hℓ : IsUnit ℓ)
    (x : (ZMod (p ^ (2 * h)))ˣ) :
    ((p ^ h : ℕ) : ZMod (p ^ (2 * h))) * (ℓ * x - ℓ * ((x⁻¹ : (ZMod (p ^ (2 * h)))ˣ) : _)) = 0 ↔
      ZMod.unitsMap hrc x = 1 ∨ ZMod.unitsMap hrc x = -1 := by
  rw [natCast_mul_eq_zero_iff (pow_ne_zero h (Fact.out : p.Prime).ne_zero)
    (by rw [two_mul, pow_add]) hrc]
  have hval (y : (ZMod (p ^ (2 * h)))ˣ) :
      ZMod.castHom hrc (ZMod (p ^ h)) y = ZMod.unitsMap hrc y := by
    rw [ZMod.castHom_apply, ZMod.unitsMap_val]
  rw [map_sub, map_mul, map_mul, hval, hval, map_inv, ← mul_sub,
    (hℓ.map _).mul_right_eq_zero, sub_eq_zero, Units.val_inj, eq_inv_iff_mul_eq_one]
  constructor
  · intro hy
    rcases eq_one_or_eq_neg_one_of_mul_self_eq_one hp hh
      (z := (ZMod.unitsMap hrc x : ZMod (p ^ h))) (by rw [← Units.val_mul, hy, Units.val_one])
      with h1 | h1
    · exact Or.inl (Units.ext h1)
    · exact Or.inr (Units.ext (by rw [h1, Units.val_neg, Units.val_one]))
  · rintro (h1 | h1) <;> rw [h1] <;> simp

/-- For `E * E = 1` in `(ZMod (r * r))ˣ`, the sum of `ψ(ℓ x + ℓ x⁻¹)` over the units `x` with
`x ≡ E (mod r)` is `r ψ(2 E ℓ)`: each such `x` has `x + x⁻¹ = 2 E`. -/
private theorem sum_filter_unitsMap_eq {r c : ℕ} [NeZero r] [NeZero c] (hc : c = r * r)
    (hrc : r ∣ c) (ψ : AddChar (ZMod c) R') (ℓ : ZMod c) (E : (ZMod c)ˣ) (hE : E * E = 1) :
    ∑ x : (ZMod c)ˣ with ZMod.unitsMap hrc x = ZMod.unitsMap hrc E,
      ψ (ℓ * x + ℓ * ((x⁻¹ : (ZMod c)ˣ) : ZMod c)) = r * ψ (2 * E * ℓ) := by
  have hterm : ∀ x ∈ ({x : (ZMod c)ˣ | ZMod.unitsMap hrc x = ZMod.unitsMap hrc E} : Finset _),
      ψ (ℓ * x + ℓ * ((x⁻¹ : (ZMod c)ˣ) : ZMod c)) = ψ (2 * E * ℓ) := fun x hx ↦ by
    have hx' := (mem_filter.1 hx).2
    have hw : ZMod.castHom hrc (ZMod r) (E * x - 1) = 0 := by
      rw [map_sub, map_mul, map_one, ZMod.castHom_apply, ZMod.castHom_apply,
        ← ZMod.unitsMap_val hrc, ← ZMod.unitsMap_val hrc, hx', ← Units.val_mul, ← map_mul, hE,
        map_one, Units.val_one, sub_self]
    have hsq := mul_self_eq_zero_of_castHom_eq_zero (by rw [hc]) hrc hw
    have hxi : (x : ZMod c) * ((x⁻¹ : (ZMod c)ˣ) : ZMod c) = 1 := Units.mul_inv x
    have hE' : (E : ZMod c) * E = 1 := by rw [← Units.val_mul, hE, Units.val_one]
    -- From `(E x - 1)² = 0`, `E² = 1` and `x x⁻¹ = 1`: `x + x⁻¹ = 2 E`.
    congr 1
    linear_combination ℓ * (((x⁻¹ : (ZMod c)ˣ) : ZMod c) * hsq - (x : ZMod c) * hE' +
      (2 * E - x * E * E) * hxi)
  rw [sum_congr rfl hterm, sum_const, card_filter_unitsMap_eq hc hrc, nsmul_eq_mul]

/-- **Salié's evaluation for an even exponent.** For an odd prime `p`, `h ≥ 1`, a primitive
additive character `ψ` of `ZMod (p ^ (2 h))`, and `m, n, ℓ ∈ ZMod (p ^ (2 h))` with `m n` a unit
and `ℓ² = m n`: `K(1, ψ; m, n) = p ^ h (ψ(2 ℓ) + ψ(-2 ℓ))`. -/
theorem kloostermanSum_zmod_primePow_even [IsDomain R'] [CharZero R'] {p h : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hh : h ≠ 0) {ψ : AddChar (ZMod (p ^ (2 * h))) R'} (hψ : ψ.IsPrimitive)
    {m n ℓ : ZMod (p ^ (2 * h))}
    (hmn : IsUnit (m * n)) (hℓ : ℓ ^ 2 = m * n) :
    kloostermanSum 1 ψ m n = p ^ h * (ψ (2 * ℓ) + ψ (-(2 * ℓ))) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hrc : p ^ h ∣ p ^ (2 * h) := pow_dvd_pow p (by omega)
  have hc : p ^ (2 * h) = p ^ h * p ^ h := by rw [two_mul, pow_add]
  have hm : IsUnit m := isUnit_of_mul_isUnit_left hmn
  have hl : IsUnit ℓ := (isUnit_pow_iff two_ne_zero).1 (hℓ ▸ hmn)
  -- The substitution `x ↦ ℓ m⁻¹ x` turns `(m, n)` into `(ℓ, ℓ)`.
  have hred : kloostermanSum 1 ψ m n = kloostermanSum 1 ψ ℓ ℓ := by
    have := kloostermanSum_mul_mul_inv (1 : MulChar _ R') ψ (hl.unit * hm.unit⁻¹) m n
    rw [inv_one, MulChar.one_apply_coe, one_mul] at this
    rw [← this]
    have hmi : (↑hm.unit⁻¹ : ZMod (p ^ (2 * h))) * m = 1 := hm.val_inv_mul
    have hli : ℓ * (↑hl.unit⁻¹ : ZMod (p ^ (2 * h))) = 1 := hl.mul_val_inv
    congr 1
    · simp only [Units.val_mul, IsUnit.unit_spec]
      linear_combination ℓ * hmi
    · simp only [mul_inv_rev, inv_inv, Units.val_mul, IsUnit.unit_spec]
      linear_combination (-(↑hl.unit⁻¹ : ZMod (p ^ (2 * h)))) * hℓ + ℓ * hli
  have ht : ((p ^ h : ℕ) : ZMod (p ^ (2 * h))) * ((p ^ h : ℕ) : ZMod (p ^ (2 * h))) = 0 := by
    rw [← Nat.cast_mul, ← hc, ZMod.natCast_self]
  have h1 : ZMod.unitsMap hrc 1 = 1 := map_one _
  have hneg : ZMod.unitsMap hrc (-1) = -1 := Units.ext (by
    simp only [ZMod.unitsMap_val, Units.val_neg, Units.val_one, ZMod.cast_neg hrc,
      ZMod.cast_one hrc])
  have h2 : Fact (2 < p ^ h) := ⟨lt_of_lt_of_le (lt_of_le_of_ne (Fact.out : p.Prime).two_le
    (Ne.symm hp)) (Nat.le_self_pow hh p)⟩
  rw [hred, kloostermanSum_one_eq_sum_filter_of_mul_self_eq_zero ht hψ,
    filter_congr fun x _ ↦ natCast_mul_eq_zero_iff_unitsMap hp hh hrc hl x, filter_or,
    sum_union (disjoint_filter.2 fun x _ hx1 hx2 ↦ ZMod.neg_one_ne_one
      (by simpa using congrArg Units.val (hx2.symm.trans hx1))),
    ← hneg, ← h1, sum_filter_unitsMap_eq hc hrc ψ ℓ 1 (mul_one 1),
    sum_filter_unitsMap_eq hc hrc ψ ℓ (-1) (by simp)]
  simp only [Units.val_one, Units.val_neg, mul_one, mul_neg, neg_mul, Nat.cast_pow]
  ring

/-- **Salié's evaluation for an even exponent**, against `ZMod.stdAddChar`: for an odd prime
`p`, `h ≥ 1`, `m n` a unit and `ℓ² = m n` in `ZMod (p ^ (2 h))`,
`S(m, n; p ^ (2 h)) = 2 p ^ h Re e(2 ℓ / p ^ (2 h))`. -/
theorem kloostermanSum_zmod_primePow_even_eq_re {p h : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hh : h ≠ 0) {m n ℓ : ZMod (p ^ (2 * h))} (hmn : IsUnit (m * n)) (hℓ : ℓ ^ 2 = m * n) :
    kloostermanSum (1 : MulChar (ZMod (p ^ (2 * h))) ℂ) ZMod.stdAddChar m n =
      ((2 * p ^ h * (ZMod.stdAddChar (2 * ℓ)).re : ℝ) : ℂ) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [kloostermanSum_zmod_primePow_even hp hh (ZMod.isPrimitive_stdAddChar _) hmn hℓ,
    AddChar.map_neg_eq_conj, Complex.add_conj]
  push_cast
  ring

/-- If `p ^ a w = 0` in `ZMod (p ^ k)` with `a < k`, then `w` reduces to zero modulo `p`. -/
private theorem castHom_eq_zero_of_natCast_pow_mul_eq_zero {p k a : ℕ} (hp : p ≠ 0)
    (hak : a < k) (hpk : p ∣ p ^ k) {w : ZMod (p ^ k)}
    (hw : ((p ^ a : ℕ) : ZMod (p ^ k)) * w = 0) : ZMod.castHom hpk (ZMod p) w = 0 := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective w
  have hcast : ((p ^ a : ℕ) : ZMod (p ^ k)) * (j : ZMod (p ^ k)) =
      ((((p ^ a : ℕ) : ℤ) * j : ℤ) : ZMod (p ^ k)) := by
    push_cast; ring
  rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hw
  push_cast at hw
  rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h1 : (p : ℤ) ^ a * p ∣ (p : ℤ) ^ a * j := by
    rw [← pow_succ]
    exact (pow_dvd_pow _ (by omega)).trans hw
  exact (mul_dvd_mul_iff_left (pow_ne_zero a (by exact_mod_cast hp))).1 h1

/-- **The non-square case.** For a prime `p`, `k ≥ 2`, a primitive additive character `ψ` of
`ZMod (p ^ k)`, and `m, n ∈ ZMod (p ^ k)` with `m n` not a square modulo `p`:
`K(1, ψ; m, n) = 0`. -/
theorem kloostermanSum_zmod_primePow_eq_zero [IsDomain R'] [CharZero R'] {p k : ℕ}
    [Fact p.Prime] (hk : 2 ≤ k) {ψ : AddChar (ZMod (p ^ k)) R'} (hψ : ψ.IsPrimitive)
    {m n : ZMod (p ^ k)}
    (hmn : ¬ IsSquare ((m * n).cast : ZMod p)) :
    kloostermanSum 1 ψ m n = 0 := by
  have hp0 := (Fact.out : p.Prime).ne_zero
  have hpk : p ∣ p ^ k := dvd_pow_self p (by omega)
  have ht : ((p ^ (k - k / 2) : ℕ) : ZMod (p ^ k)) * ((p ^ (k - k / 2) : ℕ) : ZMod (p ^ k)) =
      0 := by
    rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p (by omega)
  rw [kloostermanSum_one_eq_sum_filter_of_mul_self_eq_zero ht hψ]
  refine sum_eq_zero fun x hx ↦ absurd ?_ hmn
  set φ := ZMod.castHom hpk (ZMod p)
  have hw := castHom_eq_zero_of_natCast_pow_mul_eq_zero hp0 (by omega : k - k / 2 < k) hpk
    (mem_filter.1 hx).2
  rw [map_sub, map_mul, map_mul, sub_eq_zero] at hw
  have hxi : φ x * φ ((x⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  refine ⟨φ m * φ x, ?_⟩
  rw [← ZMod.castHom_apply (h := hpk), map_mul]
  linear_combination (-(φ m * φ n)) * hxi - (φ m * φ x) * hw

end TauCeti
