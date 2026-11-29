/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.ZMod.OrderOf
import TauCeti.NumberTheory.Multiplicity

/-!
# Multiplicative order modulo powers of two

For `q ≡ 3 mod 4`, the multiplicative order of `q` modulo `2^m`, `m ≥ 2`, is
`2 ^ max 1 (m - v₂(q + 1))`. This computes the residue degrees of such primes in
finite dyadic cyclotomic fields. The calculation uses the dyadic lifting-the-exponent
identity `Nat.multiplicity_pow_two_sub_pow_of_even`.
-/

public section

namespace ZMod

/-- For `q ≡ 3 mod 4` and `m ≥ 2`, the order of `q` modulo `2^m` is two until `m` reaches
`v₂(q+1)+1`, and then doubles at each step. -/
theorem orderOf_natCast_two_pow_of_mod_four_eq_three {q m : ℕ} (hq : q % 4 = 3) (hm : 2 ≤ m) :
    orderOf (q : ZMod (2 ^ m)) = 2 ^ max 1 (m - multiplicity 2 (q + 1)) := by
  let v := multiplicity 2 (q + 1)
  have hq₁ : 1 < q := by omega
  have hodd : Odd q := Nat.odd_iff.mpr (by omega)
  have h₄ : ¬ 4 ∣ q - 1 := by omega
  have hval₁ : multiplicity 2 (q - 1) = 1 := by
    have h (k : ℕ) := Nat.pow_dvd_iff_le_multiplicity (p := 2) (k := k)
      (by decide) (Nat.sub_ne_zero_of_lt hq₁)
    have h₁ : 1 ≤ multiplicity 2 (q - 1) := (h 1).mp (by norm_num; omega)
    have h₂ : ¬ 2 ≤ multiplicity 2 (q - 1) := fun h₂ ↦ h₄ ((h 2).mpr h₂)
    omega
  -- Squares are controlled by the valuation of `q+1`; the order is never odd at these levels.
  have hcriterion (k : ℕ) :
      orderOf (q : ZMod (2 ^ m)) ∣ 2 ^ (k + 1) ↔ m ≤ v + (k + 1) := by
    have he : Even (2 ^ (k + 1) : ℕ) := even_iff_two_dvd.mpr (dvd_pow_self _ (by omega))
    have hn : (2 ^ (k + 1) : ℕ) ≠ 0 := by positivity
    have hval := Nat.multiplicity_pow_two_sub_pow_of_even hq₁ hodd odd_one he hn
    have hsq : q ^ 2 - 1 = (q + 1) * (q - 1) := by
      simpa only [one_pow] using Nat.sq_sub_sq q 1
    rw [one_pow, one_pow, hsq, Nat.multiplicity_mul (by omega) (by omega), hval₁,
      multiplicity_pow_self (by decide : (2 : ℕ) ≠ 0) (by simp)] at hval
    rw [← dvd_pow_sub_one_iff_orderOf_natCast_dvd (by omega : 0 < q),
      Nat.pow_dvd_iff_le_multiplicity (by decide : (2 : ℕ) ≠ 1)
        (Nat.sub_ne_zero_of_lt (Nat.one_lt_pow hn hq₁))]
    dsimp [v]
    omega
  have hne : orderOf (q : ZMod (2 ^ m)) ≠ 1 := by
    intro h
    have h4 : 4 ∣ (2 : ℕ) ^ m := Nat.pow_dvd_pow 2 hm
    have hdiv : 2 ^ m ∣ q - 1 := by
      simpa only [pow_one] using
        (dvd_pow_sub_one_iff_orderOf_natCast_dvd (by omega : 0 < q) 1).2 (by simp [h])
    exact h₄ (h4.trans hdiv)
  let k := m - (v + 1)
  have hdiv := (hcriterion k).mpr (by dsimp [k]; omega)
  obtain ⟨j, hj, hord⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hdiv
  have hj₀ : j ≠ 0 := fun hj₀ ↦ hne (by simp [hord, hj₀])
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj₀
  have hi := (hcriterion i).mp (by rw [hord, Nat.succ_eq_add_one])
  have heq : i + 1 = max 1 (m - v) := by dsimp [k] at hj; omega
  rw [hord, Nat.succ_eq_add_one, heq]

end ZMod
