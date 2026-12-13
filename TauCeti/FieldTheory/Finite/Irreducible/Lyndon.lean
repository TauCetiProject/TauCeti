/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Lyndon.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
public import Mathlib.SetTheory.Cardinal.Finite
import TauCeti.Combinatorics.Words.Lyndon.Count
import TauCeti.FieldTheory.Finite.Irreducible.Count

/-!
# Monic irreducible polynomials and Lyndon words

Let `F` be a finite field with `q` elements. For every `d`, the number of monic irreducible
polynomials of degree `d` over `F` is the number of Lyndon words of length `d` on `q` letters.

For `n ≥ 1` both numbers `N(n)` satisfy `n N(n) = ∑_{d ∣ n} μ(n / d) q ^ d`
(`Polynomial.natCast_mul_ncard_monicIrreduciblesOfDegree` and `List.natCast_mul_card_isLyndon`).
For `d = 0` both numbers are `0`.

## Main statements

* `Polynomial.ncard_monicIrreduciblesOfDegree_eq_card_isLyndon`: over a finite field `F`, the
  number of monic irreducible polynomials of degree `d` is the number of Lyndon words of length
  `d` on `Fin (Nat.card F)`.

## References

* S. K. Chebolu and J. Mináč, *Counting irreducible polynomials over finite fields using the
  inclusion-exclusion principle*, arXiv:1001.0409v6; Mathematics Magazine 84 (2011), 369-371.
  Cited for the formula `n N(n) = ∑_{d ∣ n} μ(n / d) q ^ d`.
-/

public section

namespace Polynomial

/-- Over a finite field `F` with `q` elements, the number of monic irreducible polynomials of
degree `d` equals the number of Lyndon words of length `d` on the alphabet `Fin q`. For `d = 0`
both numbers are `0`. -/
theorem ncard_monicIrreduciblesOfDegree_eq_card_isLyndon (F : Type*) [Field F] [Finite F]
    (d : ℕ) :
    (monicIrreduciblesOfDegree F d).ncard =
      Nat.card {w : Fin d → Fin (Nat.card F) // (List.ofFn w).IsLyndon} := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  -- Both `d * N(d)` are the same Möbius sum.
  have hL := List.natCast_mul_card_isLyndon (α := Fin (Nat.card F)) d
  rw [Nat.card_fin] at hL
  exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd)
    ((natCast_mul_ncard_monicIrreduciblesOfDegree d).trans hL.symm)

end Polynomial
