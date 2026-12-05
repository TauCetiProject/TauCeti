/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.NumberTheory.LSeries.PrimesInAP
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Primes of even multiplicative order

Two choices of a pair of primes `(p, ℓ)` for which `ℓ` has even multiplicative order modulo `p`,
one prime fixed and the other taken as large as we like.

* For a fixed modulus `q > 2`, Dirichlet's theorem on primes in arithmetic progressions puts
  arbitrarily large primes `ℓ` in the class of `-1`, whose order modulo `q` is exactly two.
* For a fixed prime `ℓ`, there are arbitrarily large primes `p` modulo which `ℓ` is not a square,
  and a non-square has even order (`TauCeti.even_orderOf_of_not_isSquare`). For odd `ℓ`, take
  `p ≡ 1 (mod 4)` in the class of a quadratic nonresidue modulo `ℓ`; quadratic reciprocity then
  makes `ℓ` a nonresidue modulo `p`. For `ℓ = 2`, take `p ≡ 5 (mod 8)` and use the second
  supplementary law.

Such pairs are the admissible coefficient and residue characteristics in the geometric circle
method of Browning and Sawin. For an odd prime `p ≠ ℓ`, the inversion `ζ ↦ ζ⁻¹` of the `p`-th
roots of unity extends to an automorphism of `ℚ_ℓ(μ_p)` over `ℚ_ℓ` exactly when `ℓ` has even order
modulo `p`; this is what conjugates an additive character of `𝔽_p` with values in `ℚ_ℓ(μ_p)`.
Since every bound is arbitrary, the primes can be chosen above any finitely many given numbers,
and in particular outside any finite set of bad primes.

## Main results

* `Nat.forall_exists_prime_gt_and_eq_neg_one_and_orderOf_eq_two`: for `2 < q`, arbitrarily large
  primes `ℓ ≡ -1 (mod q)`, whose residue modulo `q` has order two.
* `Nat.forall_exists_prime_gt_and_not_isSquare_and_even_orderOf`: for a prime `ℓ`, arbitrarily
  large primes `p` modulo which `ℓ` is a non-square, hence of even order.

## References

* T. D. Browning and W. Sawin, *A geometric version of the circle method*, Ann. of Math. (2) 191
  (2020), 893–948, proof of Corollary 2.9.
-/

public section

namespace Nat

variable {q ℓ : ℕ}

/-- **Primes of order two modulo `q`.** For `2 < q` and every bound `n` there is a prime `ℓ > n`
with `ℓ ≡ -1 (mod q)`, so that the residue of `ℓ` modulo `q` has multiplicative order exactly two.
Taking `n ≥ q` makes `ℓ` different from `q`. -/
theorem forall_exists_prime_gt_and_eq_neg_one_and_orderOf_eq_two (hq : 2 < q) (n : ℕ) :
    ∃ ℓ > n, ℓ.Prime ∧ (ℓ : ZMod q) = -1 ∧ orderOf (ℓ : ZMod q) = 2 := by
  have : NeZero q := ⟨by omega⟩
  have : Fact (1 < q) := ⟨by omega⟩
  obtain ⟨ℓ, hℓn, hℓ, hℓq⟩ := forall_exists_prime_gt_and_eq_mod (q := q) isUnit_one.neg n
  refine ⟨ℓ, hℓn, hℓ, hℓq, ?_⟩
  simp [hℓq, ZMod.ringChar_zmod_n, show q ≠ 2 by omega]

/-- **Primes modulo which a given prime has even order.** For a prime `ℓ` and every bound `n` there
is a prime `p > n` modulo which `ℓ` is not a square; the residue of `ℓ` modulo `p` therefore has
even multiplicative order. As `0` is a square, the residue is nonzero, so `p ≠ ℓ` and the order is
positive. -/
theorem forall_exists_prime_gt_and_not_isSquare_and_even_orderOf (hℓ : ℓ.Prime) (n : ℕ) :
    ∃ p > n, p.Prime ∧ ¬IsSquare (ℓ : ZMod p) ∧ Even (orderOf (ℓ : ZMod p)) := by
  suffices ∃ p > n, p.Prime ∧ ¬IsSquare (ℓ : ZMod p) by
    obtain ⟨p, hpn, hp, hsq⟩ := this
    exact ⟨p, hpn, hp, hsq, TauCeti.even_orderOf_of_not_isSquare hsq⟩
  rcases eq_or_ne ℓ 2 with rfl | hℓ2
  · -- For `ℓ = 2`, a prime `p ≡ 5 (mod 8)` has `2` as a nonresidue.
    obtain ⟨p, hpn, hp, hp8⟩ := forall_exists_prime_gt_and_modEq n (q := 8) (a := 5)
      (by norm_num) (by norm_num)
    have : Fact p.Prime := ⟨hp⟩
    have hp8 : p % 8 = 5 := by simpa [Nat.ModEq] using hp8
    refine ⟨p, hpn, hp, ?_⟩
    rw [Nat.cast_ofNat, ZMod.exists_sq_eq_two_iff (by omega)]
    omega
  · -- For odd `ℓ`, a prime `p ≡ 1 (mod 4)` in the class of a nonresidue `a` modulo `ℓ` has `ℓ` as
    -- a nonresidue, by quadratic reciprocity.
    have : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare (F := ZMod ℓ) (by rwa [ZMod.ringChar_zmod_n])
    have h4ℓ : Coprime 4 ℓ := Coprime.pow_left 2 ((coprime_primes prime_two hℓ).2 hℓ2.symm)
    obtain ⟨c, hc4, hcℓ⟩ := chineseRemainder h4ℓ 1 a.val
    have hcop : c.Coprime (4 * ℓ) := by
      refine Coprime.mul_right ?_ ?_
      · rw [coprime_iff_gcd_eq_one, hc4.gcd_eq, gcd_one_left]
      · rw [coprime_iff_gcd_eq_one, hcℓ.gcd_eq, ← coprime_iff_gcd_eq_one]
        refine (hℓ.coprime_iff_not_dvd.2 fun h ↦ ha ?_).symm
        rw [← ZMod.natCast_zmod_val a, (ZMod.natCast_eq_zero_iff _ _).2 h]
        exact IsSquare.zero
    obtain ⟨p, hpn, hp, hpc⟩ :=
      forall_exists_prime_gt_and_modEq n (mul_ne_zero four_ne_zero hℓ.ne_zero) hcop
    have : Fact p.Prime := ⟨hp⟩
    have hp4 : p % 4 = 1 := by simpa [Nat.ModEq] using (hpc.of_mul_right ℓ).trans hc4
    have hpa : (p : ZMod ℓ) = a := by
      rw [← ZMod.natCast_zmod_val a, ZMod.natCast_eq_natCast_iff]
      exact (hpc.of_mul_left 4).trans hcℓ
    exact ⟨p, hpn, hp, by rwa [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp4 hℓ2, hpa]⟩

end Nat
