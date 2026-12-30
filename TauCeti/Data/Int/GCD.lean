/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.GCD
public import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Integer congruences and greatest common divisors

For integer pairs `(c, d)` and `(c', d')`, the divisibility `n ∣ c d' - c' d + j c c'` for some
integer `j` is the condition for two cusps of `Γ₀(n)` to be equivalent. This file records how it
interacts with `gcd(c, n)`.

It also solves the congruence `i c ≡ n ^ i` modulo a power of `n`, which provides the coefficients
of a logarithm of `1 + n a` when `n` is nilpotent (`Derivation.exists_apply_eq_logDeriv`).

## Main results

* `Int.exists_mul_eq_pow_add_pow_mul`: for `i ≠ 0`, the congruence `i c ≡ n ^ i` modulo `n ^ N` has
  a solution `c`.
* `TauCeti.Int.isCoprime_div_gcd_div_gcd`: dividing `c` and `n` by `gcd(c, n)` leaves coprime
  quotients.
* `TauCeti.Int.gcd_dvd_of_dvd_mul_sub_mul_add_mul`: if `c` is prime to `d`, the congruence
  forces `gcd(c, n) ∣ c'`.
* `TauCeti.Int.gcd_eq_gcd_of_dvd_mul_sub_mul_add_mul`: if both pairs are coprime, the congruence
  forces `gcd(c, n) = gcd(c', n)`.
* `TauCeti.Int.gcd_dvd_mul_sub_mul_of_dvd_mul_sub_mul_add_mul` and
  `TauCeti.Int.exists_dvd_mul_sub_mul_add_mul_of_gcd_dvd`: writing `n = g m`, `c = g c₁` and
  `c' = g c₁'`, the congruence holds for some `j` exactly when `gcd(g, m) ∣ c₁ d' - c₁' d`
  (the converse needing `c₁` and `c₁'` prime to `m`).

Their consumers are the cusp counts of `Γ₀(N)` and `Γ₁(N)` in
`TauCeti/NumberTheory/ModularForms/CongruenceSubgroups/Cusp/`.
-/

public section

/-- For `i ≠ 0`, the congruence `i c ≡ n ^ i` modulo `n ^ N` has a solution `c`: the gcd of `i` and
`n ^ N` divides `n ^ i`. -/
theorem Int.exists_mul_eq_pow_add_pow_mul (n N : ℕ) {i : ℕ} (hi : i ≠ 0) :
    ∃ c b : ℤ, (i : ℤ) * c = (n : ℤ) ^ i + (n : ℤ) ^ N * b := by
  have hdvd : i.gcd (n ^ N) ∣ n ^ i := by
    refine (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun q k hq hk ↦ ?_
    rcases k.eq_zero_or_pos with rfl | hk0
    · simp
    have hqn : q ∣ n := hq.dvd_of_dvd_pow
      ((dvd_pow_self q hk0.ne').trans (hk.trans (Nat.gcd_dvd_right _ _)))
    have hki : k ≤ i := (Nat.lt_pow_self hq.one_lt).le.trans
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) (hk.trans (Nat.gcd_dvd_left _ _)))
    exact (pow_dvd_pow q hki).trans (pow_dvd_pow_of_dvd hqn _)
  obtain ⟨x, y, h⟩ := Int.gcd_dvd_iff.mp (by rwa [Int.gcd_natCast_natCast] :
    Int.gcd (i : ℤ) ((n ^ N : ℕ) : ℤ) ∣ n ^ i)
  push_cast at h
  exact ⟨x, -y, by linear_combination -h⟩

namespace TauCeti.Int

/-- Dividing an integer `c` and a nonzero natural number `n` by `gcd(c, n)` leaves coprime
quotients. This is `isCoprime_div_gcd_div_gcd` with the gcd taken in `ℕ`, the form in which it
describes `c / gcd(c, n)` as a residue modulo `n / gcd(c, n)`. -/
theorem isCoprime_div_gcd_div_gcd {n : ℕ} (hn : n ≠ 0) (c : ℤ) :
    IsCoprime (c / Int.gcd c n) ((n / Int.gcd c n : ℕ) : ℤ) := by
  rw [Int.natCast_div, Int.isCoprime_iff_gcd_eq_one]
  exact Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_right (by exact_mod_cast hn)

/-- If `n ∣ c d' - c' d + j c c'` and `c` is prime to `d`, then `gcd(c, n)` divides `c'`. -/
theorem gcd_dvd_of_dvd_mul_sub_mul_add_mul {n c d c' d' j : ℤ} (hcd : IsCoprime c d)
    (h : n ∣ c * d' - c' * d + j * c * c') : (Int.gcd c n : ℤ) ∣ c' := by
  have hc : (Int.gcd c n : ℤ) ∣ c := Int.gcd_dvd_left ..
  have h' : (Int.gcd c n : ℤ) ∣ c' * d := by
    have := dvd_sub (dvd_add (hc.mul_right d') ((hc.mul_left j).mul_right c'))
      ((Int.gcd_dvd_right ..).trans h)
    convert this using 1
    ring
  exact (hcd.of_isCoprime_of_dvd_left hc).dvd_of_dvd_mul_right h'

/-- The congruence `n ∣ c d' - c' d + j c c'` between coprime pairs forces
`gcd(c, n) = gcd(c', n)`. -/
theorem gcd_eq_gcd_of_dvd_mul_sub_mul_add_mul {n c d c' d' j : ℤ} (hcd : IsCoprime c d)
    (hcd' : IsCoprime c' d') (h : n ∣ c * d' - c' * d + j * c * c') :
    Int.gcd c n = Int.gcd c' n := by
  have h' : n ∣ c' * d - c * d' + -j * c' * c := by
    convert dvd_neg.mpr h using 1
    ring
  exact Nat.dvd_antisymm
    (Int.dvd_gcd (gcd_dvd_of_dvd_mul_sub_mul_add_mul hcd h) (Int.gcd_dvd_right ..))
    (Int.dvd_gcd (gcd_dvd_of_dvd_mul_sub_mul_add_mul hcd' h') (Int.gcd_dvd_right ..))

/-- Write `n = g m`, `c = g c₁` and `c' = g c₁'`. Then `n ∣ c d' - c' d + j c c'` implies
`gcd(g, m) ∣ c₁ d' - c₁' d`. -/
theorem gcd_dvd_mul_sub_mul_of_dvd_mul_sub_mul_add_mul {n : ℤ} {g m : ℕ}
    {c c₁ d c' c₁' d' j : ℤ} (hg : g ≠ 0) (hn : n = g * m) (hc : c = g * c₁)
    (hc' : c' = g * c₁') (h : n ∣ c * d' - c' * d + j * c * c') :
    (Nat.gcd g m : ℤ) ∣ c₁ * d' - c₁' * d := by
  subst hc hc'
  have he : (g : ℤ) * c₁ * d' - g * c₁' * d + j * (g * c₁) * (g * c₁') =
      g * (c₁ * d' - c₁' * d + j * g * c₁ * c₁') := by ring
  rw [hn, he] at h
  have hm := (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right g m)).trans
    (Int.dvd_of_mul_dvd_mul_left (by exact_mod_cast hg) h)
  have hg' : (Nat.gcd g m : ℤ) ∣ j * g * c₁ * c₁' :=
    ((Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left g m)).mul_left j).mul_right _ |>.mul_right _
  simpa using dvd_sub hm hg'

/-- Conversely, write `n = g m`, `c = g c₁` and `c' = g c₁'`. If `c₁` and `c₁'` are prime to `m`
and `gcd(g, m) ∣ c₁ d' - c₁' d`, then some `j` satisfies `n ∣ c d' - c' d + j c c'`. -/
theorem exists_dvd_mul_sub_mul_add_mul_of_gcd_dvd {n : ℤ} {g m : ℕ} {c c₁ d c' c₁' d' : ℤ}
    (hn : n = g * m) (hc : c = g * c₁) (hc' : c' = g * c₁')
    (hc₁ : IsCoprime c₁ m) (hc₁' : IsCoprime c₁' m)
    (h : (Nat.gcd g m : ℤ) ∣ c₁ * d' - c₁' * d) :
    ∃ j : ℤ, n ∣ c * d' - c' * d + j * c * c' := by
  subst hc hc'
  obtain ⟨w, hw⟩ := h
  obtain ⟨u, v, huv⟩ := hc₁.mul_left hc₁'
  have he := Nat.gcd_eq_gcd_ab g m
  refine ⟨-(Nat.gcdA g m * u * w),
    Nat.gcdB g m * w + g * Nat.gcdA g m * v * w, ?_⟩
  rw [hn]
  linear_combination (g : ℤ) * hw + g * w * he - g ^ 2 * Nat.gcdA g m * w * huv

/-- Proportional coprime integer pairs agree up to simultaneous negation. -/
theorem eq_or_eq_neg_of_isCoprime_mul_eq {c₁ d₁ c₂ d₂ : ℤ}
    (h1 : IsCoprime c₁ d₁) (h2 : IsCoprime c₂ d₂) (heq : c₁ * d₂ = d₁ * c₂) :
    (c₂ = c₁ ∧ d₂ = d₁) ∨ (c₂ = -c₁ ∧ d₂ = -d₁) := by
  obtain ⟨a₁, b₁, hab1⟩ := h1
  obtain ⟨a₂, b₂, hab2⟩ := h2
  set u := a₁ * c₂ + b₁ * d₂
  have hc : u * c₁ = c₂ := by linear_combination c₂ * hab1 + b₁ * heq
  have hd : u * d₁ = d₂ := by linear_combination d₂ * hab1 - a₁ * heq
  have hvu : (a₂ * c₁ + b₂ * d₁) * u = 1 := by linear_combination hab2 + a₂ * hc + b₂ * hd
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp hvu with ⟨_, hu⟩ | ⟨_, hu⟩
  · exact Or.inl ⟨by linear_combination -hc + c₁ * hu, by linear_combination -hd + d₁ * hu⟩
  · exact Or.inr ⟨by linear_combination -hc + c₁ * hu, by linear_combination -hd + d₁ * hu⟩

end TauCeti.Int
