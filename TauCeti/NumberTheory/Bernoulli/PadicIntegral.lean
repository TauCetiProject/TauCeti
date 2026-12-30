/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.NumberTheory.Primorial
import TauCeti.NumberTheory.Bernoulli.Basic

/-!
# `p`-integrality of `B_k / k`

Let `p` be a prime and `0 < k ≤ p - 2`. By the theorem of von Staudt and Clausen, the product
`P_{k+1} B_k` of the primorial `P_{k+1} = primorial (k + 1)` and the Bernoulli number `B_k` is an
integer (`TauCeti.exists_intCast_eq_primorial_mul_bernoulli`). The factor `P_{k+1} k` is prime to
`p`, since its prime factors are at most `k + 1 < p`. So the quotient
`B_k / k = P_{k+1} B_k / (P_{k+1} k)` is a `p`-adic integer. This is the integrality of the right
side of the Teichmüller–Bernoulli congruence `B_{1, ω^(k-1)} ≡ B_k / k` modulo `p`.

## Main results

* `TauCeti.not_dvd_primorial_add_one_mul`: for `0 < k` and `k + 2 ≤ p`, the prime `p` does not
  divide `P_{k+1} k`.
* `TauCeti.norm_bernoulli_div_le_one`: for `k + 2 ≤ p`, `‖B_k / k‖ ≤ 1` in `ℚ_p`.

## References

* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., Corollary 5.15.
-/

public section

namespace TauCeti

/-- For `0 < k` and `k + 2 ≤ p`, the prime `p` does not divide `P_{k+1} k`, where
`P_{k+1} = primorial (k + 1)`: every prime factor of `P_{k+1} k` is at most `k + 1 < p`. This is
the factor clearing the denominator of `B_k / k` (`TauCeti.norm_bernoulli_div_le_one`). -/
theorem not_dvd_primorial_add_one_mul {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hkp : k + 2 ≤ p) :
    ¬p ∣ primorial (k + 1) * k := by
  rw [hp.dvd_mul, hp.dvd_primorial_iff, not_or]
  exact ⟨by omega, fun h ↦ by have := Nat.le_of_dvd hk h; omega⟩

/-- **`p`-integrality of `B_k / k`.** For a prime `p` and `k + 2 ≤ p`, the quotient `B_k / k` of
the Bernoulli number `B_k` by `k` is a `p`-adic integer: for `0 < k` it is the integer
`P_{k+1} B_k` divided by `P_{k+1} k`, which is prime to `p`, and for `k = 0` it is `B_0 / 0 = 0`. -/
theorem norm_bernoulli_div_le_one {p : ℕ} [Fact p.Prime] {k : ℕ} (hkp : k + 2 ≤ p) :
    ‖((bernoulli k / k : ℚ) : ℚ_[p])‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  obtain ⟨z, hz⟩ := exists_intCast_eq_primorial_mul_bernoulli (k := k) le_rfl
  have hD : ‖((primorial (k + 1) * k : ℕ) : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.2 ((Nat.Prime.coprime_iff_not_dvd Fact.out).2
      (not_dvd_primorial_add_one_mul Fact.out hk hkp))
  have hP : (primorial (k + 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (primorial_pos _).ne'
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have hq : (bernoulli k / k : ℚ) = z / (primorial (k + 1) * k : ℕ) := by
    rw [hz]
    push_cast
    field_simp
  rw [hq, Rat.cast_div, norm_div, Rat.cast_natCast, hD, div_one, Rat.cast_intCast]
  exact Padic.norm_int_le_one z

end TauCeti
