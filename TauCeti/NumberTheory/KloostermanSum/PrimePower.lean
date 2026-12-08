/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.NumberTheory.KloostermanSum.StationaryPhase
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Data.ZMod.MulCastHom
import TauCeti.Data.ZMod.ReductionFiber
import TauCeti.RingTheory.LocalRing.Basic

/-!
# Untwisted Kloosterman sums modulo a prime power

For a prime `p`, an exponent `k` and `m, n ∈ ZMod (p ^ k)`, the untwisted Kloosterman sum modulo
`p ^ k` is `S(m, n; p ^ k) = K(1, ψ; m, n) = ∑_{x ∈ (ZMod (p ^ k))ˣ} ψ(m x + n x⁻¹)` with
`ψ = ZMod.stdAddChar`, that is `ψ(x) = e(x / p ^ k)`. This file evaluates it in two cases.
Both proofs use the stationary phase of `TauCeti.NumberTheory.KloostermanSum.StationaryPhase`
with `t = p ^ (k - ⌊k / 2⌋)`, so that `t * t = 0`.

* **Non-square case.** For every `k ≥ 2` and every prime `p` (more generally every `p ≠ 0`): if
  `m n` is not a square modulo `p`, then `S(m, n; p ^ k) = 0`. A unit `x` that contributes satisfies
  `m x ≡ n x⁻¹ (mod p)`, and then `m n ≡ (m x)² (mod p)`.
* **Even exponent.** For an odd prime `p`, `k = 2 h` with `h ≥ 1`, `m n` a unit and
  `m n = ℓ²`: `S(m, n; p ^ (2 h)) = p ^ h (ψ(2 ℓ) + ψ(-2 ℓ)) = 2 p ^ h Re e(2 ℓ / p ^ (2 h))`.
  After the substitution `x ↦ ℓ m⁻¹ x` the sum is `S(ℓ, ℓ; p ^ (2 h))`. The units that contribute
  to it are the `x` with `x ≡ ±1 (mod p ^ h)`. For each of them `x + x⁻¹ = ±2`, and there are
  `p ^ h` of them in each of the two classes.

## Main results

* `TauCeti.kloostermanSum_one_zmod_pow_eq_zero_of_not_isSquare`: `S(m, n; p ^ k) = 0` for
  `k ≥ 2` when `m n` is not a square modulo `p`, for every primitive additive character of
  `ZMod (p ^ k)`.
* `TauCeti.kloostermanSum_one_zmod_prime_pow_two_mul`: the even-exponent evaluation
  `K(1, ψ; m, n) = p ^ h (ψ(2 ℓ) + ψ(-2 ℓ))` modulo `p ^ (2 h)`, for every primitive `ψ`.
* `TauCeti.kloostermanSum_one_zmod_prime_pow_two_mul_eq_re`: the same evaluation for
  `ψ = ZMod.stdAddChar`, in the form `2 p ^ h Re(ψ(2 ℓ))`.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory*, AMS Colloquium 53, Ch. 12 §12.3,
  evaluation (12.39).
-/

public section

open Finset

namespace TauCeti

variable {R' : Type*} [CommRing R']

/-- For an odd prime `p` and a unit `ℓ`, a unit `x` of `ZMod (p ^ (2 h))` satisfies
`p ^ h (ℓ x - ℓ x⁻¹) = 0` if and only if `x ≡ ±1 (mod p ^ h)`. -/
private theorem natCast_mul_eq_zero_iff_unitsMap {p h : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hrc : p ^ h ∣ p ^ (2 * h)) {ℓ : ZMod (p ^ (2 * h))} (hℓ : IsUnit ℓ)
    (x : (ZMod (p ^ (2 * h)))ˣ) :
    ((p ^ h : ℕ) : ZMod (p ^ (2 * h))) * (ℓ * x - ℓ * ((x⁻¹ : (ZMod (p ^ (2 * h)))ˣ) : _)) = 0 ↔
      ZMod.unitsMap hrc x = 1 ∨ ZMod.unitsMap hrc x = -1 := by
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · -- For `h = 0` both rings are `ZMod 1`, and both sides hold.
    have h1 : Subsingleton (ZMod (p ^ (2 * 0))) := by
      rw [mul_zero, pow_zero]
      infer_instance
    have h2 : Subsingleton (ZMod (p ^ 0))ˣ := by
      rw [pow_zero]
      infer_instance
    exact iff_of_true (Subsingleton.elim _ _) (Or.inl (Subsingleton.elim _ _))
  have : NeZero h := ⟨hpos.ne'⟩
  rw [ZMod.natCast_mul_eq_zero_iff (p ^ h) (by rw [two_mul, pow_add])
    (pow_ne_zero h (Fact.out : p.Prime).ne_zero)]
  have hval (y : (ZMod (p ^ (2 * h)))ˣ) :
      ZMod.castHom hrc (ZMod (p ^ h)) y = ZMod.unitsMap hrc y := by
    rw [ZMod.castHom_apply, ZMod.unitsMap_val]
  -- `2` is a unit modulo `p ^ h` because `p` is odd.
  have h2 : IsUnit (2 : ZMod (p ^ h)) := by
    rw [← Nat.cast_two, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.pow_right _ ((Nat.coprime_primes Nat.prime_two Fact.out).2 (Ne.symm hp))
  rw [map_sub, map_mul, map_mul, hval, hval, map_inv, ← mul_sub,
    (hℓ.map _).mul_right_eq_zero, sub_eq_zero, Units.val_inj, eq_inv_iff_mul_eq_one]
  simpa only [Units.ext_iff, Units.val_mul, Units.val_one, Units.val_neg] using
    IsLocalRing.mul_self_eq_one_iff h2

/-- For `E * E = 1` in `(ZMod (r * r))ˣ`, the sum of `ψ(ℓ x + ℓ x⁻¹)` over the units `x` with
`x ≡ E (mod r)` is `r ψ(2 E ℓ)`: each such `x` has `x + x⁻¹ = 2 E`. -/
private theorem sum_filter_unitsMap_eq {r c : ℕ} [NeZero c] (hc : r * r = c)
    (hrc : r ∣ c) (ψ : AddChar (ZMod c) R') (ℓ : ZMod c) (E : (ZMod c)ˣ) (hE : E * E = 1) :
    ∑ x : (ZMod c)ˣ with ZMod.unitsMap hrc x = ZMod.unitsMap hrc E,
      ψ (ℓ * x + ℓ * ((x⁻¹ : (ZMod c)ˣ) : ZMod c)) = r * ψ (2 * E * ℓ) := by
  have : NeZero r := ⟨fun hr ↦ NeZero.ne c (by rw [← hc, hr, zero_mul])⟩
  have hterm : ∀ x ∈ ({x : (ZMod c)ˣ | ZMod.unitsMap hrc x = ZMod.unitsMap hrc E} : Finset _),
      ψ (ℓ * x + ℓ * ((x⁻¹ : (ZMod c)ˣ) : ZMod c)) = ψ (2 * E * ℓ) := fun x hx ↦ by
    have hx' := (mem_filter.1 hx).2
    have hw : (E : ZMod c) * x - 1 ∈ RingHom.ker (ZMod.castHom hrc (ZMod r)) := by
      rw [RingHom.mem_ker, map_sub, map_mul, map_one, ZMod.castHom_apply, ZMod.castHom_apply,
        ← ZMod.unitsMap_val hrc, ← ZMod.unitsMap_val hrc, hx', ← Units.val_mul, ← map_mul, hE,
        map_one, Units.val_one, sub_self]
    -- The kernel of the reduction modulo `r` squares to zero.
    have hsq : ((E : ZMod c) * x - 1) * ((E : ZMod c) * x - 1) = 0 := by
      have hmem := Ideal.mul_mem_mul hw hw
      rwa [← sq, ZMod.ker_castHom_sq_eq_bot r hc dvd_rfl, Ideal.mem_bot] at hmem
    have hxi : (x : ZMod c) * ((x⁻¹ : (ZMod c)ˣ) : ZMod c) = 1 := Units.mul_inv x
    have hE' : (E : ZMod c) * E = 1 := by rw [← Units.val_mul, hE, Units.val_one]
    -- From `(E x - 1)² = 0`, `E² = 1` and `x x⁻¹ = 1`: `x + x⁻¹ = 2 E`.
    congr 1
    linear_combination ℓ * (((x⁻¹ : (ZMod c)ˣ) : ZMod c) * hsq - (x : ZMod c) * hE' +
      (2 * E - x * E * E) * hxi)
  -- Each fibre of the reduction `(ZMod (r * r))ˣ → (ZMod r)ˣ` has `r` elements.
  have hcard : #{x : (ZMod c)ˣ | ZMod.unitsMap hrc x = ZMod.unitsMap hrc E} = r := by
    have hs : c.primeFactors ⊆ r.primeFactors := by
      rw [← hc, Nat.primeFactors_mul (NeZero.ne r) (NeZero.ne r), union_self]
    have := ZMod.card_unitsMap_fiber_of_primeFactors_subset hrc hs (ZMod.unitsMap hrc E)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    rw [this, ← hc, Nat.mul_div_cancel _ (NeZero.pos r)]
  rw [sum_congr rfl hterm, sum_const, hcard, nsmul_eq_mul]

/-- **Salié's evaluation for an even exponent.** For an odd prime `p`, `h ≥ 1`, a primitive
additive character `ψ` of `ZMod (p ^ (2 h))`, and `m, n, ℓ ∈ ZMod (p ^ (2 h))` with `m n` a unit
and `ℓ² = m n`: `K(1, ψ; m, n) = p ^ h (ψ(2 ℓ) + ψ(-2 ℓ))`. -/
theorem kloostermanSum_one_zmod_prime_pow_two_mul [IsDomain R'] {p h : ℕ} [Fact p.Prime]
    (hp : p ≠ 2) (hh : h ≠ 0) {ψ : AddChar (ZMod (p ^ (2 * h))) R'} (hψ : ψ.IsPrimitive)
    {m n ℓ : ZMod (p ^ (2 * h))}
    (hmn : IsUnit (m * n)) (hℓ : ℓ ^ 2 = m * n) :
    kloostermanSum 1 ψ m n = p ^ h * (ψ (2 * ℓ) + ψ (-(2 * ℓ))) := by
  have hrc : p ^ h ∣ p ^ (2 * h) := pow_dvd_pow p (by omega)
  have hc : p ^ h * p ^ h = p ^ (2 * h) := by rw [two_mul, pow_add]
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
    rw [← Nat.cast_mul, hc, ZMod.natCast_self]
  have h1 : ZMod.unitsMap hrc 1 = 1 := map_one _
  have hneg : ZMod.unitsMap hrc (-1) = -1 := Units.ext (by
    simp only [ZMod.unitsMap_val, Units.val_neg, Units.val_one, ZMod.cast_neg hrc,
      ZMod.cast_one hrc])
  have h2 : Fact (2 < p ^ h) := ⟨lt_of_lt_of_le (lt_of_le_of_ne (Fact.out : p.Prime).two_le
    (Ne.symm hp)) (Nat.le_self_pow hh p)⟩
  rw [hred, kloostermanSum_one_eq_sum_filter_of_mul_self_eq_zero ht hψ,
    filter_congr fun x _ ↦ natCast_mul_eq_zero_iff_unitsMap hp hrc hl x, filter_or,
    sum_union (disjoint_filter.2 fun x _ hx1 hx2 ↦ ZMod.neg_one_ne_one
      (by simpa using congrArg Units.val (hx2.symm.trans hx1))),
    ← hneg, ← h1, sum_filter_unitsMap_eq hc hrc ψ ℓ 1 (mul_one 1),
    sum_filter_unitsMap_eq hc hrc ψ ℓ (-1) (by simp)]
  simp only [Units.val_one, Units.val_neg, mul_one, mul_neg, neg_mul, Nat.cast_pow]
  ring

/-- **Salié's evaluation for an even exponent**, against `ZMod.stdAddChar`: for an odd prime
`p`, `h ≥ 1`, `m n` a unit and `ℓ² = m n` in `ZMod (p ^ (2 h))`,
`S(m, n; p ^ (2 h)) = 2 p ^ h Re e(2 ℓ / p ^ (2 h))`. -/
theorem kloostermanSum_one_zmod_prime_pow_two_mul_eq_re {p h : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hh : h ≠ 0) {m n ℓ : ZMod (p ^ (2 * h))} (hmn : IsUnit (m * n)) (hℓ : ℓ ^ 2 = m * n) :
    kloostermanSum (1 : MulChar (ZMod (p ^ (2 * h))) ℂ) ZMod.stdAddChar m n =
      2 * (p : ℂ) ^ h * ((ZMod.stdAddChar (2 * ℓ)).re : ℂ) := by
  rw [kloostermanSum_one_zmod_prime_pow_two_mul hp hh (ZMod.isPrimitive_stdAddChar _) hmn hℓ,
    AddChar.map_neg_eq_conj, Complex.add_conj]
  push_cast
  ring

/-- **The non-square case.** For `p ≠ 0` (in particular a prime), `k ≥ 2`, a primitive additive
character `ψ` of `ZMod (p ^ k)`, and `m, n ∈ ZMod (p ^ k)` with `m n` not a square modulo `p`:
`K(1, ψ; m, n) = 0`. -/
theorem kloostermanSum_one_zmod_pow_eq_zero_of_not_isSquare [IsDomain R'] {p k : ℕ} [NeZero p]
    (hk : 2 ≤ k) {ψ : AddChar (ZMod (p ^ k)) R'} (hψ : ψ.IsPrimitive) {m n : ZMod (p ^ k)}
    (hmn : ¬ IsSquare ((m * n).cast : ZMod p)) :
    kloostermanSum 1 ψ m n = 0 := by
  have hpk : p ∣ p ^ k := dvd_pow_self p (by omega)
  have hsplit : p ^ (k - k / 2) * p ^ (k / 2) = p ^ k := by rw [← pow_add]; congr 1; omega
  have ht : ((p ^ (k - k / 2) : ℕ) : ZMod (p ^ k)) * ((p ^ (k - k / 2) : ℕ) : ZMod (p ^ k)) =
      0 := by
    rw [← Nat.cast_mul, ← pow_add, ZMod.natCast_eq_zero_iff]
    exact pow_dvd_pow p (by omega)
  rw [kloostermanSum_one_eq_sum_filter_of_mul_self_eq_zero ht hψ]
  refine sum_eq_zero fun x hx ↦ absurd ?_ hmn
  set φ := ZMod.castHom hpk (ZMod p)
  -- `p ^ (k - k / 2) w = 0` means that `w` vanishes modulo `p ^ (k / 2)`, so modulo `p`.
  have hw0 := (ZMod.natCast_mul_eq_zero_iff (p ^ (k / 2)) hsplit
    (pow_ne_zero _ (NeZero.ne p)) _).1 (mem_filter.1 hx).2
  have hw := congrArg (ZMod.castHom (dvd_pow_self p (by omega : k / 2 ≠ 0)) (ZMod p)) hw0
  rw [← RingHom.comp_apply, ZMod.castHom_comp, map_zero, map_sub, map_mul, map_mul,
    sub_eq_zero] at hw
  have hxi : φ x * φ ((x⁻¹ : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  refine ⟨φ m * φ x, ?_⟩
  rw [← ZMod.castHom_apply (h := hpk), map_mul]
  linear_combination (-(φ m * φ n)) * hxi - (φ m * φ x) * hw

end TauCeti
