/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Algebra.Ring.Divisibility.Basic
public import Mathlib.Data.Nat.Prime.Basic
-- Proof-only: Bernoulli's inequality, the `p`-adic factorisation of a natural number.
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic
import TauCeti.Algebra.Group.Submonoid.Sequence

/-!
# Divisibility in commutative rings

## Divisibility up to a unit and a multiple of the divisor

In a commutative ring, whether `a` divides an element does not change when a multiple of `a` is
added to it and the result is multiplied by a unit. This combines `IsUnit.dvd_mul_left` with
`dvd_add_left`, in the shape produced by transformation formulas such as those of a change of
variables of a Weierstrass equation, where the new coefficient is a unit times the old one plus a
correction term.

## Divisibility by natural numbers under additive maps

Divisibility by a natural number `M` is a statement about the additive group: `M ∣ a` says that
`a = M • c` for some `c`. Hence every additive homomorphism preserves it, whereas `map_dvd` needs a
multiplicative map.

## Divisibility along a recurrence twisted by a ring endomorphism

A ring endomorphism `σ` fixes the natural numbers, so it carries multiples of `p : ℕ` to multiples
of `p`. Hence if `p ∣ w 0` and `p ∣ w (k + 1) - σ (w k)` for every `k`, then `p` divides every
`w k`. For a Frobenius lift `σ` and the ghost components `w k` of a Witt vector, this is the first
step in reading divisibility by `p` off the ghost components.

## Divisibility of powers by successive integers

If `p ∣ s ^ (p - 1)` for a prime `p` and every natural number prime to `p` is a unit, then
`n + 1 ∣ sⁿ` for every `n`. This is the condition under which the denominators `n + 1` of a
logarithm `∑ aₙ Tⁿ⁺¹ / (n + 1)` are cancelled after rescaling `T` by `s`. For the ring of integers
of a finite extension of `ℚ_p` with normalised valuation `v`, it asks `v(s) ≥ v(p) / (p - 1)`.

## Main results

* `IsUnit.dvd_iff_of_eq_mul_add`: if `y = v * (x + a * z)` with `v` a unit, then `a ∣ y ↔ a ∣ x`.
* `TauCeti.dvd_mul_add_of_dvd_mul`: if `a ∣ e * b`, then `a ∣ e * (a + b)`.
* `AddMonoidHom.natCast_dvd_map`: an additive homomorphism carries `M ∣ a` to `M ∣ f a` for
  `M : ℕ`.
* `RingHom.natCast_dvd_of_dvd_sub_map`: if `p ∣ w 0` and `p ∣ w (k + 1) - σ (w k)` for `k < n`,
  then `p ∣ w k` for `k ≤ n`.
* `TauCeti.natCast_add_one_dvd_pow`: a sufficient condition for `n + 1 ∣ sⁿ` for every `n`.
* `TauCeti.exists_dvd_prod_Ico_pow_sub_one`: every product of positive-order factors `q ^ m - 1`
  divides a finite product of consecutive factors starting at any index.
-/

public section

variable {R : Type*} [CommRing R]

/-- Divisibility by `a` is unchanged by adding a multiple of `a` and multiplying by a unit: if
`y = v * (x + a * z)` with `v` a unit, then `a ∣ y ↔ a ∣ x`. -/
theorem IsUnit.dvd_iff_of_eq_mul_add {a x y v : R} (hv : IsUnit v) (z : R)
    (h : y = v * (x + a * z)) : a ∣ y ↔ a ∣ x := by
  rw [h, hv.dvd_mul_left, dvd_add_left (_root_.dvd_mul_right a z)]

/-- An additive homomorphism carries divisibility by a natural number to divisibility by the same
natural number. -/
theorem AddMonoidHom.natCast_dvd_map {T U : Type*} [Semiring T] [Semiring U] (f : T →+ U)
    {M : ℕ} {a : T} (h : (M : T) ∣ a) : (M : U) ∣ f a := by
  obtain ⟨c, rfl⟩ := h
  exact ⟨f c, by rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]⟩

/-- **Divisibility along a recurrence twisted by a ring endomorphism.** If `p ∣ w 0` and
`p ∣ w (k + 1) - σ (w k)` for every `k < n`, then `p ∣ w k` for every `k ≤ n`, since the ring
endomorphism `σ` carries multiples of the natural number `p` to multiples of `p`. -/
theorem RingHom.natCast_dvd_of_dvd_sub_map {S : Type*} [Ring S] (σ : S →+* S) {p : ℕ}
    {w : ℕ → S} {n : ℕ} (h₀ : (p : S) ∣ w 0) (h : ∀ k < n, (p : S) ∣ w (k + 1) - σ (w k)) :
    ∀ k ≤ n, (p : S) ∣ w k := by
  intro k hk
  induction k with
  | zero => exact h₀
  | succ k ih =>
    have hσ : (p : S) ∣ σ (w k) := by simpa using map_dvd σ (ih (by omega))
    simpa using dvd_add (h k hk) hσ

namespace TauCeti

/-- If `a ∣ e * b` in a commutative semiring, then `a ∣ e * (a + b)`. -/
theorem dvd_mul_add_of_dvd_mul {R : Type*} [CommSemiring R] {a b e : R} (h : a ∣ e * b) :
    a ∣ e * (a + b) :=
  mul_add e a b ▸ dvd_add (dvd_mul_left a e) h

/-- **`n + 1` divides `sⁿ` for every `n`**, if `p ∣ s ^ (p - 1)` for a prime `p` and every natural
number prime to `p` is a unit. -/
theorem natCast_add_one_dvd_pow {R : Type*} [CommSemiring R] {p : ℕ} (hp : p.Prime) {s : R}
    (hs : (p : R) ∣ s ^ (p - 1)) (hR : ∀ m : ℕ, p.Coprime m → IsUnit (m : R)) (n : ℕ) :
    (n + 1 : R) ∣ s ^ n := by
  -- Write `n + 1 = pᵏ m` with `m` prime to `p`: then `pᵏ` divides `s ^ (k (p - 1))`, and
  -- `k (p - 1) ≤ pᵏ - 1 ≤ n` by Bernoulli's inequality.
  obtain ⟨k, m, hm, hn⟩ := Nat.exists_eq_pow_mul_and_not_dvd n.add_one_ne_zero p hp.one_lt.ne'
  have hk : k * (p - 1) ≤ n := by
    have h := one_add_le_pow_of_two_add_nonneg (Nat.zero_le (2 + (p - 1))) k
    rw [Nat.cast_id, Nat.add_sub_cancel' hp.one_le] at h
    have := Nat.le_of_dvd n.succ_pos ⟨m, hn⟩
    omega
  rw [← Nat.cast_add_one, hn, Nat.cast_mul, Nat.cast_pow,
    (hR m (hp.coprime_iff_not_dvd.2 hm)).mul_right_dvd]
  exact (pow_mul' s _ _ ▸ pow_dvd_pow_of_dvd hs k).trans (pow_dvd_pow s hk)

/-- Every element of the submonoid generated by the positive-order factors `q ^ m - 1`
divides a finite product of consecutive factors starting at any index. -/
theorem exists_dvd_prod_Ico_pow_sub_one (q : R) {s : R}
    (hs : s ∈ Submonoid.closure (Set.range fun n : ℕ ↦ q ^ (n + 1) - 1)) (i : ℕ) :
    ∃ j ≥ i, s ∣ ∏ k ∈ Finset.Ico i j, (q ^ (k + 1) - 1) := by
  refine exists_dvd_prod_Ico_of_mem_closure_range ?_ hs i
  intro i j
  let m := (j + 1) * (i + 1)
  have hm : i + 1 ≤ m := Nat.le_mul_of_pos_left _ j.succ_pos
  have hsucc : m - 1 + 1 = m := by omega
  refine ⟨m - 1, by omega, ?_⟩
  rw [hsucc]
  exact pow_one_sub_dvd_pow_mul_sub_one q (j + 1) (i + 1)

end TauCeti
