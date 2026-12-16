/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Words.Lyndon.Basic
public import TauCeti.RingTheory.Polynomial.Monic.Irreducible
import Mathlib.RingTheory.IntegralDomain
import TauCeti.Combinatorics.Words.Lyndon.Count
import TauCeti.FieldTheory.Finite.Irreducible.Count

/-!
# Monic irreducible polynomials and Lyndon words

Let `F` be a finite field with `q` elements. For every `d`, the number of monic irreducible
polynomials of degree `d` over `F` is the number of Lyndon words of length `d` on `q` letters.

For `n ≥ 1` both numbers `N(n)` satisfy `∑_{d ∣ n} d N(d) = q ^ n`
(`Polynomial.sum_divisors_mul_ncard_monicIrreduciblesOfDegree` and
`List.sum_divisors_mul_card_isLyndon`), so Möbius inversion makes them equal.
For `d = 0` both numbers are `0`. The statement is for a domain `F`: a finite domain is a field.
Over an infinite domain the statement is only an equality of `Set.ncard` and `Nat.card`, which
are `0` on an infinite set by convention: both values are `0`
(`Polynomial.ncard_monicIrreduciblesOfDegree_eq_zero_of_infinite`), as `Nat.card F = 0`.

## Main statements

* `Polynomial.ncard_monicIrreduciblesOfDegree_eq_card_isLyndon`: over a finite domain `F`, the
  number of monic irreducible polynomials of degree `d` is the number of Lyndon words of length
  `d` on `Fin (Nat.card F)`. Over an infinite domain, the `Set.ncard` and `Nat.card` values agree.

## References

* S. K. Chebolu and J. Mináč, *Counting irreducible polynomials over finite fields using the
  inclusion-exclusion principle*, arXiv:1001.0409v6; Mathematics Magazine 84 (2011), 369-371.
  Cited for Gauss's formula for the number of monic irreducible polynomials.
-/

public section

namespace Polynomial

/-- Over a finite domain `F` with `q = Nat.card F`, the number of monic irreducible polynomials
of degree `d` equals the number of Lyndon words of length `d` on the alphabet `Fin q`. For `d = 0`
both numbers are `0`. For an infinite `F`, the `Set.ncard` and `Nat.card` values are both `0`:
`Set.ncard` is `0` on an infinite set by convention, and `Nat.card F = 0`. -/
theorem ncard_monicIrreduciblesOfDegree_eq_card_isLyndon (F : Type*) [CommRing F] [IsDomain F]
    (d : ℕ) :
    (monicIrreduciblesOfDegree F d).ncard =
      Nat.card {w : Fin d → Fin (Nat.card F) // (List.ofFn w).IsLyndon} := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  rcases finite_or_infinite F with hF | hF
  swap
  · -- Both sides are `0`: there are no words of length `d ≠ 0` on the empty alphabet `Fin 0`.
    rw [ncard_monicIrreduciblesOfDegree_eq_zero_of_infinite,
      Nat.card_eq_zero_of_infinite (α := F)]
    have : IsEmpty (Fin d → Fin 0) :=
      isEmpty_fun.mpr ⟨⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩, inferInstance⟩
    exact Nat.card_of_isEmpty.symm
  -- A finite domain is a field.
  classical
  let := Fintype.ofFinite F
  let := Fintype.fieldOfDomain F
  -- For each count `N` with divisor sums `q ^ n`, Möbius inversion gives the same `d N(d)`.
  have inv (N : ℕ → ℕ) (hN : ∀ n > 0, ∑ i ∈ n.divisors, i * N i = Nat.card F ^ n) :=
    ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℤ) (f := fun n ↦ (n : ℤ) * N n)
      (g := fun n ↦ (Nat.card F : ℤ) ^ n) |>.mp (fun n hn ↦ by exact_mod_cast hN n hn) d
      (Nat.pos_of_ne_zero hd)
  have hP := inv _ fun n hn ↦ sum_divisors_mul_ncard_monicIrreduciblesOfDegree (K := F) hn.ne'
  have hL := inv _ fun n hn ↦ by
    simpa only [Nat.card_fin] using List.sum_divisors_mul_card_isLyndon (α := Fin (Nat.card F)) hn
  exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr hd) (hP.symm.trans hL)

end Polynomial
