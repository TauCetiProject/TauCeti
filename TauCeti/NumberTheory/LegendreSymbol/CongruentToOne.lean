/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Squares modulo a prime congruent to one modulo the prime factors

Let `q` be a prime with `q ≡ 1 (mod 8)`. Then `-1` and `2` are squares modulo `q`, and for an
odd prime `s` quadratic reciprocity gives `(s / q) = (q / s)`, since `q ≡ 1 (mod 4)`; so `s` is a
square modulo `q` as soon as `q ≡ 1 (mod s)`. By multiplicativity, an integer `d` is a square
modulo `q` whenever `q ≡ 1` modulo every prime factor of `d` other than `q` itself.

In the language of quadratic fields: such a prime `q` splits completely in every quadratic field
`ℚ(√d)` ramified only at primes `s` with `q ≡ 1 (mod s)`. Khare and Wintenberger impose exactly
these congruences on a good-dihedral prime `q`, so that `q` splits in every quadratic field cut out
by a residual representation in which it does not ramify.

## Main results

* `TauCeti.isSquare_intCast_zmod_of_forall_mod_eq_one`: for a prime `q ≡ 1 (mod 8)`, an integer
  `d` is a square modulo `q` if `q ≡ 1 (mod s)` for every prime `s ≠ q` dividing `d`.

## References

* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. 178
  (2009), proof of Lemma 6.3(i).
-/

public section

namespace TauCeti

/-- **Squares modulo a prime congruent to one modulo the prime factors.** Let `q` be a prime with
`q ≡ 1 (mod 8)`, and `d` an integer such that `q ≡ 1 (mod s)` for every prime `s ≠ q` dividing
`d`. Then `d` is a square modulo `q`. -/
theorem isSquare_intCast_zmod_of_forall_mod_eq_one {q : ℕ} [Fact q.Prime] (hq : q % 8 = 1)
    {d : ℤ} (hd : ∀ s : ℕ, s.Prime → (s : ℤ) ∣ d → s ≠ q → q % s = 1) :
    IsSquare (d : ZMod q) := by
  have hq2 : q ≠ 2 := by omega
  -- First the natural numbers, by induction on the prime factorization.
  have hnat (n : ℕ) (hn : ∀ s : ℕ, s.Prime → s ∣ n → s ≠ q → q % s = 1) :
      IsSquare (n : ZMod q) := by
    induction n using induction_on_primes with
    | zero => exact ⟨0, by simp⟩
    | one => exact ⟨1, by simp⟩
    | prime_mul s n hs ih =>
      rw [Nat.cast_mul]
      refine IsSquare.mul ?_ (ih fun t ht htn htq ↦ hn t ht (dvd_mul_of_dvd_right htn s) htq)
      rcases eq_or_ne s q with rfl | hsq
      · exact ⟨0, by simp⟩
      rcases eq_or_ne s 2 with rfl | hs2
      · exact_mod_cast (ZMod.exists_sq_eq_two_iff hq2).2 (Or.inl hq)
      -- Quadratic reciprocity, as `q ≡ 1 (mod 4)`: `s` is a square modulo `q` iff `q` is one
      -- modulo `s`, and `q ≡ 1 (mod s)`.
      have : Fact s.Prime := ⟨hs⟩
      refine (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p := q) (q := s) (by omega)
        hs2).2 ⟨1, ?_⟩
      rw [mul_one, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff', Nat.one_mod_eq_one.2 hs.ne_one,
        hn s hs (dvd_mul_right s n) hsq]
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · exact_mod_cast hnat n fun s hs hsn hsq ↦ hd s hs (Int.natCast_dvd_natCast.2 hsn) hsq
  · have hn := hnat n fun s hs hsn hsq ↦
      hd s hs (Int.dvd_neg.2 (Int.natCast_dvd_natCast.2 hsn)) hsq
    rw [Int.cast_neg, Int.cast_natCast, neg_eq_neg_one_mul]
    exact ((ZMod.exists_sq_eq_neg_one_iff (p := q)).2 (by omega)).mul hn

end TauCeti
