/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.Ring
import TauCeti.Data.ZMod.Two

/-!
# Quadratic exponential sums

For an additive character `ψ` of a finite semiring `F` with values in a semiring `R`, the quadratic
exponential sum is `S(a) = ∑_x ψ(a x²)` (`TauCeti.quadraticExpSum`).

For a primitive character `ψ` of a finite commutative ring `F` with `q` elements and with values in
a domain, the product `S(1) S(-1)` is `q ∑_{2c = 0} ψ(c²)`: in `∑_{k, l} ψ(k² - l²)` substitute
`k = l + c`. The sum over `l` of `ψ(c² + 2cl)` vanishes unless `2c = 0`. For `F = ZMod m` the
product is `m` for odd `m`, `0` for `m ≡ 2 (mod 4)`, and `2m` for `4 ∣ m`.

## Main results

* `TauCeti.quadraticExpSum`: the sum `S(a) = ∑_x ψ(a x²)`, with the defining formula
  `TauCeti.quadraticExpSum_def`.
* `TauCeti.quadraticExpSum_one`: `S(1) = ∑_x ψ(x²)`.
* `TauCeti.quadraticExpSum_neg_one`: `S(-1) = ∑_x ψ(-x²)`.
* `TauCeti.quadraticExpSum_zero`: `S(0) = q`, with `q` the number of elements of `F`.
* `AddChar.IsPrimitive.quadraticExpSum_one_mul_neg_one`: for a primitive character of a
  finite commutative ring `F`, `S(1) S(-1)` is `q` times the sum of `ψ(c²)` over the elements `c`
  with `2c = 0`.
* `AddChar.IsPrimitive.quadraticExpSum_one_mul_neg_one_of_isUnit_two`: if `2` is a unit of `F`,
  then `S(1) S(-1) = q`.
* `AddChar.IsPrimitive.quadraticExpSum_one_mul_neg_one_of_odd`,
  `AddChar.IsPrimitive.quadraticExpSum_one_mul_neg_one_of_eq_two_mul`,
  `AddChar.IsPrimitive.quadraticExpSum_one_mul_neg_one_of_eq_two_mul_odd`,
  `AddChar.IsPrimitive.quadraticExpSum_one_mul_neg_one_of_four_dvd`: the values of this product for
  `F = ZMod m`.

For a finite field of odd characteristic, the module
`TauCeti.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum` compares `S(a)` with the Gauss sum
of the quadratic character.
-/

public section

open Finset

namespace TauCeti

variable {F R : Type*} [Semiring F] [Fintype F] [Semiring R]

/-- The quadratic exponential sum `S(a) = ∑_x ψ(a x²)` of an additive character `ψ` of a finite
semiring `F`. -/
def quadraticExpSum (ψ : AddChar F R) (a : F) : R :=
  ∑ x, ψ (a * x ^ 2)

/-- The defining formula of `TauCeti.quadraticExpSum`. -/
theorem quadraticExpSum_def (ψ : AddChar F R) (a : F) :
    quadraticExpSum ψ a = ∑ x, ψ (a * x ^ 2) :=
  (rfl)

/-- `S(1) = ∑_x ψ(x²)`. -/
theorem quadraticExpSum_one (ψ : AddChar F R) : quadraticExpSum ψ 1 = ∑ x, ψ (x ^ 2) := by
  simp only [quadraticExpSum_def, one_mul]

/-- `S(-1) = ∑_x ψ(-x²)`. -/
theorem quadraticExpSum_neg_one {F : Type*} [Ring F] [Fintype F] (ψ : AddChar F R) :
    quadraticExpSum ψ (-1) = ∑ x, ψ (-x ^ 2) := by
  simp only [quadraticExpSum_def, neg_one_mul]

/-- `S(0) = q`, the number of elements of `F`. -/
@[simp]
theorem quadraticExpSum_zero (ψ : AddChar F R) : quadraticExpSum ψ 0 = Fintype.card F := by
  simp [quadraticExpSum_def]

end TauCeti

namespace AddChar

open TauCeti

variable {S : Type*} [CommRing S] [IsDomain S]

section CommRing

variable {F : Type*} [CommRing F] [Fintype F] {ψ : AddChar F S}

/-- For a primitive character `ψ` of a finite commutative ring `F`, the product `S(1) S(-1)` of
quadratic exponential sums is the number of elements of `F` times the sum of `ψ(c²)` over the
elements `c` with `2c = 0`. -/
theorem IsPrimitive.quadraticExpSum_one_mul_neg_one [DecidableEq F] (hψ : ψ.IsPrimitive) :
    quadraticExpSum ψ 1 * quadraticExpSum ψ (-1) =
      Fintype.card F * ∑ c : F, if 2 * c = 0 then ψ (c ^ 2) else 0 := by
  rw [quadraticExpSum_one, quadraticExpSum_neg_one]
  calc (∑ k, ψ (k ^ 2)) * ∑ l, ψ (-l ^ 2)
      = ∑ l, ∑ k, ψ (k ^ 2 + -l ^ 2) := by
        rw [sum_mul_sum, sum_comm]
        simp only [AddChar.map_add_eq_mul]
    _ = ∑ l, ∑ c, ψ (c ^ 2) * ψ (l * (2 * c)) := by
        refine sum_congr rfl fun l _ ↦ ?_
        rw [← Equiv.sum_comp (Equiv.addRight l)]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [← AddChar.map_add_eq_mul, Equiv.coe_addRight]
        congr 1
        ring
    _ = ∑ c, ψ (c ^ 2) * ∑ l, ψ (l * (2 * c)) := by
        rw [sum_comm]
        simp only [mul_sum]
    _ = Fintype.card F * ∑ c : F, if 2 * c = 0 then ψ (c ^ 2) else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [AddChar.sum_mulShift (2 * c) hψ]
        split_ifs <;> simp [mul_comm]

/-- For a primitive character `ψ` of a finite commutative ring `F` in which `2` is a unit, the
product `S(1) S(-1)` is the number of elements of `F`. -/
theorem IsPrimitive.quadraticExpSum_one_mul_neg_one_of_isUnit_two (hψ : ψ.IsPrimitive)
    (h2 : IsUnit (2 : F)) :
    quadraticExpSum ψ 1 * quadraticExpSum ψ (-1) = Fintype.card F := by
  classical
  -- Only the element `c = 0` is left in the sum.
  rw [hψ.quadraticExpSum_one_mul_neg_one]
  simp [h2.mul_right_eq_zero]

end CommRing

variable {m : ℕ} [NeZero m] {ψ : AddChar (ZMod m) S}

/-- For odd `m`, the product `S(1) S(-1)` is `m`. -/
theorem IsPrimitive.quadraticExpSum_one_mul_neg_one_of_odd (hψ : ψ.IsPrimitive) (hm : Odd m) :
    quadraticExpSum ψ 1 * quadraticExpSum ψ (-1) = m := by
  have hunit : IsUnit (2 : ZMod m) := by
    simpa using (ZMod.isUnit_iff_coprime 2 m).2 (Nat.coprime_two_left.2 hm)
  rw [hψ.quadraticExpSum_one_mul_neg_one_of_isUnit_two hunit, ZMod.card]

/-- For `m = 2n`, the product `S(1) S(-1)` is `m (1 + ψ(n²))`. -/
theorem IsPrimitive.quadraticExpSum_one_mul_neg_one_of_eq_two_mul (hψ : ψ.IsPrimitive) {n : ℕ}
    (hn : m = 2 * n) :
    quadraticExpSum ψ 1 * quadraticExpSum ψ (-1) = m * (1 + ψ ((n : ZMod m) ^ 2)) := by
  have hne : (0 : ZMod m) ≠ n := by
    rw [ne_comm, Ne, ZMod.natCast_eq_zero_iff]
    have := NeZero.pos m
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hfilter : univ.filter (fun c : ZMod m ↦ 2 * c = 0) = {0, (n : ZMod m)} := by
    ext c
    simp [ZMod.two_mul_eq_zero_iff hn]
  rw [hψ.quadraticExpSum_one_mul_neg_one, ZMod.card, ← sum_filter, hfilter, sum_pair hne]
  simp

/-- For `m = 2n` with `n` odd, the product `S(1) S(-1)` is zero. -/
theorem IsPrimitive.quadraticExpSum_one_mul_neg_one_of_eq_two_mul_odd (hψ : ψ.IsPrimitive) {n : ℕ}
    (hn : m = 2 * n) (hodd : Odd n) :
    quadraticExpSum ψ 1 * quadraticExpSum ψ (-1) = 0 := by
  obtain ⟨r, hr⟩ := hodd
  have hsq : (n : ZMod m) ^ 2 = n := by
    have h : n ^ 2 = n + m * r := by rw [hn, hr]; ring
    rw [← Nat.cast_pow, h]
    simp
  -- The value `ψ(n)` is a square root of `1` and is not `1`.
  have hψ1 : ψ (n : ZMod m) ≠ 1 := fun h ↦ by
    have hdvd := (ZMod.natCast_eq_zero_iff n m).1 ((hψ.zmod_char_eq_one_iff m n).1 h)
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hmul : ψ (n : ZMod m) * ψ (n : ZMod m) = 1 := by
    rw [← map_add_eq_mul, ← two_mul, (ZMod.two_mul_eq_zero_iff hn).2 (.inr rfl), map_zero_eq_one]
  rw [hψ.quadraticExpSum_one_mul_neg_one_of_eq_two_mul hn, hsq,
    (mul_self_eq_one_iff.1 hmul).resolve_left hψ1, add_neg_cancel, mul_zero]

/-- If `4` divides `m`, the product `S(1) S(-1)` is `2m`. -/
theorem IsPrimitive.quadraticExpSum_one_mul_neg_one_of_four_dvd (hψ : ψ.IsPrimitive) (hm : 4 ∣ m) :
    quadraticExpSum ψ 1 * quadraticExpSum ψ (-1) = m * 2 := by
  obtain ⟨r, hr⟩ := hm
  have hsq : ((2 * r : ℕ) : ZMod m) ^ 2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact ⟨r, by rw [hr]; ring⟩
  rw [hψ.quadraticExpSum_one_mul_neg_one_of_eq_two_mul (n := 2 * r) (by omega), hsq,
    map_zero_eq_one, one_add_one_eq_two]

end AddChar
