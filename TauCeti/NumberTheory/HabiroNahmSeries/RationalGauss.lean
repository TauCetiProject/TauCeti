/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.Data.ZMod.FinEquiv

/-!
# The rational Gauss family

For a primitive `m`-th root of unity `ζ`, the product of the quadratic Gauss sum
`∑_{k mod m} ζ^(k²)` and its conjugate `∑_{k mod m} ζ^(-k²)` is `m` times the integer

`a_m = 1` for `m` odd, `a_m = 0` for `m ≡ 2 (mod 4)`, `a_m = 2` for `4 ∣ m`.

The numbers `a_m` do not depend on `ζ`, and `a_(pm) = a_m` for every odd `p`. So the constant power
series `a_m` at the roots of unity satisfy the gluing equations of the Habiro ring at every odd
prime; they fail at `p = 2`, where `a_1 = 1` and `a_2 = 0`.

The three values of the product are computed in
`TauCeti/NumberTheory/LegendreSymbol/AddCharacter.lean`, for a primitive additive character of
`ZMod m` with values in any domain.

## Main definitions

* `TauCeti.rationalGaussTaylor m`: the number `a_m`, which is the constant Taylor series of the
  family at the `m`-th roots of unity.

## Main results

* `AddChar.IsPrimitive.sum_sq_mul_sum_neg_sq_eq_mul_rationalGaussTaylor`: the product of the two
  Gauss sums is `m a_m`, for a primitive additive character of `ZMod m` with values in a field.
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

/-- The product of the Gauss sums `∑_k ψ(k²)` and `∑_k ψ(-k²)` is `m a_m`, for every primitive
additive character `ψ` of `ZMod m` with values in a field. -/
theorem AddChar.IsPrimitive.sum_sq_mul_sum_neg_sq_eq_mul_rationalGaussTaylor {m : ℕ} [NeZero m]
    {K : Type*} [Field K] {ψ : AddChar (ZMod m) K} (hψ : ψ.IsPrimitive) :
    (∑ k, ψ (k ^ 2)) * ∑ k, ψ (-k ^ 2) = m * (TauCeti.rationalGaussTaylor m : K) := by
  rcases Nat.even_or_odd' m with ⟨n, hn | hn⟩
  · rcases Nat.even_or_odd n with ⟨r, hr⟩ | hodd
    · have h4 : 4 ∣ m := ⟨r, by omega⟩
      rw [hψ.sum_sq_mul_sum_neg_sq_of_four_dvd h4, TauCeti.rationalGaussTaylor_of_four_dvd h4,
        Rat.cast_ofNat]
    · have h0 := TauCeti.rationalGaussTaylor_two_mul_of_odd hodd
      rw [← hn] at h0
      rw [hψ.sum_sq_mul_sum_neg_sq_of_eq_two_mul_odd hn hodd, h0, Rat.cast_zero, mul_zero]
  · have hodd : Odd m := ⟨n, hn⟩
    rw [hψ.sum_sq_mul_sum_neg_sq_of_odd hodd, TauCeti.rationalGaussTaylor_of_odd hodd,
      Rat.cast_one, mul_one]

namespace TauCeti

/-- **Gauss's evaluation of the squared modulus.** For `m > 0`, the number `a_m` is the product of
the Gauss sum `∑_{k < m} exp (2πi k²/m)` and its conjugate, divided by `m`. -/
theorem rationalGaussTaylor_eq_gaussSum {m : ℕ} (hm : 0 < m) :
    (rationalGaussTaylor m : ℂ) =
      (∑ k ∈ range m, Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) ^ 2 / m)) *
        (∑ k ∈ range m, Complex.exp (-(2 * Real.pi * Complex.I * (k : ℂ) ^ 2 / m))) / m := by
  have : NeZero m := ⟨hm.ne'⟩
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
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
  rw [← ZMod.sum_val_eq_sum_range (fun k : ℕ ↦ ZMod.stdAddChar ((k : ZMod m) ^ 2)),
    ← ZMod.sum_val_eq_sum_range (fun k : ℕ ↦ ZMod.stdAddChar (-(k : ZMod m) ^ 2))]
  simp only [ZMod.natCast_zmod_val]
  rw [(ZMod.isPrimitive_stdAddChar m).sum_sq_mul_sum_neg_sq_eq_mul_rationalGaussTaylor,
    mul_div_cancel_left₀ _ hm0]

end TauCeti
