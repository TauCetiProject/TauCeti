/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The rational Gauss family

For a primitive `m`-th root of unity `ζ`, the product of the quadratic Gauss sum
`∑_{k mod m} ζ^(k²)` and its conjugate `∑_{k mod m} ζ^(-k²)` is `m` times the integer

`a_m = 1` for `m` odd, `a_m = 0` for `m ≡ 2 (mod 4)`, `a_m = 2` for `4 ∣ m`.

The numbers `a_m` do not depend on `ζ`, and `a_(pm) = a_m` for every odd `p`. So the constant power
series `a_m` at the roots of unity satisfy the gluing equations of the Habiro ring at every odd
prime; they fail at `p = 2`, where `a_1 = 1` and `a_2 = 0`.

The product is computed for a primitive additive character `ψ` of `ZMod m` with values in any
domain. In `∑_{k, l} ψ(k² - l²)` substitute `k = l + c`. The sum over `l` of `ψ(c² + 2cl)` vanishes
unless `2c = 0`, so the product is `m ∑_{2c = 0} ψ(c²)`. For odd `m` only `c = 0` is left. For
`m = 2n` also `c = n` is left, and `n² = 0` in `ZMod m` if `n` is even, while `n² = n` and
`ψ(n) = -1` if `n` is odd.

## Main definitions

* `TauCeti.rationalGaussTaylor m`: the number `a_m`, which is the constant Taylor series of the
  family at the `m`-th roots of unity.

## Main results

* `AddChar.IsPrimitive.sum_sq_mul_sum_neg_sq`: the product of the two Gauss sums, for a primitive
  additive character of `ZMod m` with values in a domain.
* `TauCeti.sum_sq_mul_sum_neg_sq_eq_mul_rationalGaussTaylor`: the same product in terms of `a_m`.
* `TauCeti.rationalGaussTaylor_eq_gaussSum`: the complex form, with `ζ = exp (2πi/m)`.
* `TauCeti.rationalGaussTaylor_def`, `TauCeti.rationalGaussTaylor_of_odd`,
  `TauCeti.rationalGaussTaylor_two_mul_of_odd`, `TauCeti.rationalGaussTaylor_of_four_dvd`: the
  values of `a_m`.
* `TauCeti.rationalGaussTaylor_odd_mul`: `a_(pm) = a_m` for odd `p`.

## References

* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, Example 4.4, equation (289).
-/

public section

open Finset

namespace TauCeti

/-- The *rational Gauss family*: `a_m = 2` if `4 ∣ m`, `a_m = 0` if `m ≡ 2 (mod 4)`, and `a_m = 1`
if `m` is odd. For `m > 0` it is the product of the quadratic Gauss sum `∑_{k mod m} ζ^(k²)` and its
conjugate, divided by `m` (`TauCeti.rationalGaussTaylor_eq_gaussSum`). -/
def rationalGaussTaylor (m : ℕ) : ℚ :=
  if 4 ∣ m then 2 else if 2 ∣ m then 0 else 1

/-- The defining formula of `a_m`. -/
theorem rationalGaussTaylor_def (m : ℕ) :
    rationalGaussTaylor m = if 4 ∣ m then 2 else if 2 ∣ m then 0 else 1 :=
  (rfl)

/-- The value is `a_m = 2` if `4 ∣ m`. -/
theorem rationalGaussTaylor_of_four_dvd {m : ℕ} (h : 4 ∣ m) : rationalGaussTaylor m = 2 := by
  simp [rationalGaussTaylor_def, h]

/-- The value is `a_(2n) = 0` for odd `n`. -/
theorem rationalGaussTaylor_two_mul_of_odd {n : ℕ} (h : Odd n) :
    rationalGaussTaylor (2 * n) = 0 := by
  have h4 : ¬4 ∣ 2 * n := by
    obtain ⟨r, rfl⟩ := h
    omega
  simp [rationalGaussTaylor_def, h4]

/-- The value is `a_m = 1` for odd `m`. -/
theorem rationalGaussTaylor_of_odd {m : ℕ} (h : Odd m) : rationalGaussTaylor m = 1 := by
  have h2 : ¬2 ∣ m := h.not_two_dvd_nat
  have h4 : ¬4 ∣ m := fun h' ↦ h2 (dvd_trans (by decide) h')
  simp [rationalGaussTaylor_def, h2, h4]

/-- **Odd multiples of the order.** `a_(pm) = a_m` for every odd `p`; this includes `m = 0`. -/
theorem rationalGaussTaylor_odd_mul {p : ℕ} (hp : Odd p) (m : ℕ) :
    rationalGaussTaylor (p * m) = rationalGaussTaylor m := by
  have h2 : Nat.Coprime 2 p := Nat.coprime_two_left.2 hp
  have h4 : Nat.Coprime 4 p := by simpa using h2.pow_left 2
  simp only [rationalGaussTaylor_def, h2.dvd_mul_left, h4.dvd_mul_left]

end TauCeti

namespace AddChar.IsPrimitive

variable {m : ℕ} [NeZero m] {R : Type*} [CommRing R] [IsDomain R] {ψ : AddChar (ZMod m) R}

/-- The product of the Gauss sum `∑_k ψ(k²)` and its conjugate is `m` times the sum of `ψ(c²)` over
the classes `c` with `2c = 0`. -/
private theorem sum_sq_mul_sum_neg_sq_eq_mul_sum (hψ : ψ.IsPrimitive) :
    (∑ k, ψ (k ^ 2)) * ∑ k, ψ (-k ^ 2) = m * ∑ c : ZMod m, if 2 * c = 0 then ψ (c ^ 2) else 0 := by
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
    _ = m * ∑ c : ZMod m, if 2 * c = 0 then ψ (c ^ 2) else 0 := by
        rw [mul_sum]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [AddChar.sum_mulShift (2 * c) hψ, ZMod.card]
        split_ifs <;> simp [mul_comm]

/-- For `m = 2n` the classes `c` modulo `m` with `2c = 0` are `0` and `n`. -/
private theorem two_mul_eq_zero_iff {n : ℕ} (hn : m = 2 * n) {c : ZMod m} :
    2 * c = 0 ↔ c = 0 ∨ c = n := by
  rw [two_mul, ← neg_eq_iff_add_eq_zero, ZMod.neg_eq_self_iff]
  refine or_congr_right ⟨fun h ↦ ?_, ?_⟩
  · rw [← ZMod.natCast_zmod_val c, show c.val = n by omega]
  · rintro rfl
    rw [ZMod.val_natCast_of_lt (by have := NeZero.pos m; omega)]
    exact hn.symm

/-- **The squared modulus of the quadratic Gauss sum.** For a primitive additive character `ψ` of
`ZMod m` with values in a domain, `(∑_k ψ(k²)) (∑_k ψ(-k²))` is `2m` if `4 ∣ m`, it is `0` if
`m ≡ 2 (mod 4)`, and it is `m` if `m` is odd. -/
theorem sum_sq_mul_sum_neg_sq (hψ : ψ.IsPrimitive) :
    (∑ k, ψ (k ^ 2)) * ∑ k, ψ (-k ^ 2) = m * if 4 ∣ m then 2 else if 2 ∣ m then 0 else 1 := by
  rw [hψ.sum_sq_mul_sum_neg_sq_eq_mul_sum]
  congr 1
  rcases Nat.even_or_odd' m with ⟨n, hn | hn⟩
  · -- The classes `c` with `2c = 0` are `0` and `n`.
    have hn0 : 0 < n := by have := NeZero.pos m; omega
    have hne : (n : ZMod m) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact fun h ↦ by have := Nat.le_of_dvd hn0 h; omega
    have hsum : ∑ c : ZMod m, (if 2 * c = 0 then ψ (c ^ 2) else 0) = 1 + ψ ((n : ZMod m) ^ 2) := by
      rw [← sum_filter, show univ.filter (fun c : ZMod m ↦ 2 * c = 0) = {0, (n : ZMod m)} by
        ext c; simp [two_mul_eq_zero_iff hn], sum_pair hne.symm]
      simp
    have h2 : 2 ∣ m := ⟨n, hn⟩
    have h2n : (2 * n : ZMod m) = 0 :=
      (two_mul_eq_zero_iff hn).2 (.inr rfl)
    rw [hsum]
    rcases Nat.even_or_odd' n with ⟨r, hr | hr⟩
    · have h4 : 4 ∣ m := ⟨r, by omega⟩
      have hsq : (n : ZMod m) ^ 2 = 0 := by
        have : (n : ZMod m) ^ 2 = r * (2 * n) := by
          rw [sq]
          nth_rewrite 1 [hr]
          push_cast
          ring
        rw [this, h2n, mul_zero]
      rw [hsq, AddChar.map_zero_eq_one, ite_eq_left h4, one_add_one_eq_two]
    · have h4 : ¬4 ∣ m := by omega
      have hsq : (n : ZMod m) ^ 2 = n := by
        have : (n : ZMod m) ^ 2 = r * (2 * n) + n := by
          rw [sq]
          nth_rewrite 1 [hr]
          push_cast
          ring
        rw [this, h2n, mul_zero, zero_add]
      have hψn : ψ (n : ZMod m) = -1 := by
        have h1 : ψ (n : ZMod m) ≠ 1 := fun h ↦ hne ((hψ.zmod_char_eq_one_iff m n).1 h)
        have hmul : ψ (n : ZMod m) * ψ (n : ZMod m) = 1 := by
          rw [← AddChar.map_add_eq_mul, ← two_mul, h2n, AddChar.map_zero_eq_one]
        exact (mul_self_eq_one_iff.1 hmul).resolve_left h1
      rw [hsq, hψn, ite_eq_right h4, ite_eq_left h2, add_neg_cancel]
  · -- `2` is a unit modulo `m`, so only `c = 0` is left.
    have hodd : Odd m := ⟨n, hn⟩
    have hunit : IsUnit (2 : ZMod m) := by
      simpa using (ZMod.isUnit_iff_coprime 2 m).2 (Nat.coprime_two_left.2 hodd)
    have h2 : ¬2 ∣ m := hodd.not_two_dvd_nat
    have h4 : ¬4 ∣ m := fun h ↦ h2 (dvd_trans (by decide) h)
    simp [hunit.mul_right_eq_zero, h2, h4]

end AddChar.IsPrimitive

namespace TauCeti

/-- The product of the Gauss sums `∑_k ψ(k²)` and `∑_k ψ(-k²)` is `m a_m`, for every primitive
additive character `ψ` of `ZMod m` with values in a field. -/
theorem sum_sq_mul_sum_neg_sq_eq_mul_rationalGaussTaylor {m : ℕ} [NeZero m] {K : Type*} [Field K]
    {ψ : AddChar (ZMod m) K} (hψ : ψ.IsPrimitive) :
    (∑ k, ψ (k ^ 2)) * ∑ k, ψ (-k ^ 2) = m * (rationalGaussTaylor m : K) := by
  rw [hψ.sum_sq_mul_sum_neg_sq, rationalGaussTaylor_def]
  split_ifs <;> simp

/-- **Gauss's evaluation of the squared modulus.** For `m > 0`, the number `a_m` is the product of
the Gauss sum `∑_{k < m} exp (2πi k²/m)` and its conjugate, divided by `m`. -/
theorem rationalGaussTaylor_eq_gaussSum {m : ℕ} (hm : 0 < m) :
    (rationalGaussTaylor m : ℂ) =
      (∑ k ∈ range m, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) ^ 2 / m)) *
        (∑ k ∈ range m, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) ^ 2 / m))) / m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hrange (f : ZMod m → ℂ) : ∑ k ∈ range m, f (k : ZMod m) = ∑ k, f k :=
    sum_nbij' (fun k ↦ (k : ZMod m)) ZMod.val (fun _ _ ↦ mem_univ _)
      (fun k _ ↦ mem_range.2 (ZMod.val_lt k))
      (fun k hk ↦ ZMod.val_natCast_of_lt (mem_range.1 hk))
      (fun k _ ↦ ZMod.natCast_zmod_val k) fun _ _ ↦ rfl
  have hpos (k : ℕ) : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) ^ 2 / m) =
      ZMod.stdAddChar ((k : ZMod m) ^ 2) := by
    have h := ZMod.stdAddChar_coe (N := m) ((k : ℤ) ^ 2)
    push_cast at h
    exact h.symm
  have hneg (k : ℕ) : Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) ^ 2 / m)) =
      ZMod.stdAddChar (-(k : ZMod m) ^ 2) := by
    have h := ZMod.stdAddChar_coe (N := m) (-(k : ℤ) ^ 2)
    push_cast at h
    rw [h]
    congr 1
    ring
  simp only [hpos, hneg]
  rw [hrange fun k ↦ ZMod.stdAddChar (k ^ 2), hrange fun k ↦ ZMod.stdAddChar (-k ^ 2),
    sum_sq_mul_sum_neg_sq_eq_mul_rationalGaussTaylor (ZMod.isPrimitive_stdAddChar m),
    mul_div_cancel_left₀ _ hm0]

end TauCeti
