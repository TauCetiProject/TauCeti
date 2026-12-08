/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers
import TauCeti.NumberTheory.Multiquadratic.Quadratic.GenusDivisibility
import TauCeti.NumberTheory.Multiquadratic.Quadratic.SplitPrimeBound

/-!
# Imaginary quadratic fields of odd class number

Let `K` be an imaginary quadratic field, given as a number field of degree two over `ℚ` with
`NumberField.discr K < 0`. Genus theory leaves an imaginary quadratic field of odd class number
only one ramified prime, so its discriminant is `-4`, `-8` or `-p` for a prime `p ≡ 3 (mod 4)`
(`TauCeti.Multiquadratic.discr_eq_neg_four_or_eq_neg_eight_or_exists_prime_of_odd_classNumber`).
The fields of discriminant `-4` and `-8` have class number one, because the principal form is the
only reduced form of these discriminants
(`TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants`). Hence an odd class number
other than one forces a prime discriminant:

`h` odd, `h ≠ 1` ⟹ `disc K = -p` with `p` prime, `p ≡ 3 (mod 4)`.

For class number three one can say more. When `p ≡ 7 (mod 8)` the discriminant is `1` modulo `8`,
so `2` splits in `K`, and the split-prime bound
`natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one` gives
`p ≤ 4 · 2³ = 32`. The primes `p ≡ 7 (mod 8)` up to `32` are `7`, `23` and `31`, and `ℚ(√-7)`
has class number one. So a field of class number three has discriminant `-p` with
`p ≡ 3 (mod 8)`, or discriminant `-23` or `-31`. Both exceptions occur: the reduced forms of
discriminant `-23` are `(1, 1, 6)`, `(2, ±1, 3)`, and those of discriminant `-31` are
`(1, 1, 8)`, `(2, ±1, 4)`.

This is the first step in the determination of the imaginary quadratic fields of class number
three: once the discriminant is a prime `-p`, the class number is odd, the ramified-prime weight
`θ(p)` is one, and for `p > 32` the prime `2` is inert in `K`.

## Main results

All in the namespace `TauCeti.Multiquadratic`:

* `exists_prime_discr_eq_neg_of_odd_classNumber_of_ne_one`: an imaginary quadratic field of odd
  class number other than one has discriminant `-p` for a prime `p ≡ 3 (mod 4)`.
* `exists_prime_discr_eq_neg_of_classNumber_eq_three`: an imaginary quadratic field of class
  number three has discriminant `-p` for a prime `p` with `p ≡ 3 (mod 8)`, `p = 23` or `p = 31`.

## References

* B. H. Gross and D. B. Zagier, *Heegner points and derivatives of L-series*, Invent. Math. 84
  (1986), Chapter I, §8, p. 232.
* D. H. Lehmer, E. Lehmer and D. Shanks, *Integer sequences having prescribed quadratic
  character*, Math. Comp. 24 (1970), pp. 445–446.
* J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki,
  exposé 631 (1983–84), Astérisque 121–122 (1985), §1.4, p. 312.
-/

public section

open NumberField

namespace TauCeti.Multiquadratic

variable {K : Type*} [Field K] [NumberField K]

/-- **Odd class number other than one forces a prime discriminant.** If `K` has degree two over
`ℚ`, negative discriminant, and odd class number `h ≠ 1`, then `disc K = -p` for a prime
`p ≡ 3 (mod 4)`.

The hypothesis `h ≠ 1` is needed: `ℚ(i)` has class number one and discriminant `-4`. -/
theorem exists_prime_discr_eq_neg_of_odd_classNumber_of_ne_one (hK : Module.finrank ℚ K = 2)
    (hD : discr K < 0) (hh : Odd (classNumber K)) (h1 : classNumber K ≠ 1) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ discr K = -p := by
  rcases discr_eq_neg_four_or_eq_neg_eight_or_exists_prime_of_odd_classNumber hK hD hh with
    h | h | h
  · exact absurd (NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants hK (n := 4)
      (by simpa using h) (by simp)) h1
  · exact absurd (NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants hK (n := 8)
      (by simpa using h) (by simp)) h1
  · exact h

/-- **Class number three forces a prime discriminant.** If `K` has degree two over `ℚ`, negative
discriminant and class number three, then `disc K = -p` for a prime `p` with `p ≡ 3 (mod 8)`,
`p = 23` or `p = 31`. In particular `p ≡ 3 (mod 4)`, and `p ≡ 3 (mod 8)` as soon as `p > 32`:
when `p ≡ 7 (mod 8)` the prime `2` splits in `K`, so `p ≤ 4 · 2³` by the split-prime bound. -/
theorem exists_prime_discr_eq_neg_of_classNumber_eq_three (hK : Module.finrank ℚ K = 2)
    (hD : discr K < 0) (h3 : classNumber K = 3) :
    ∃ p : ℕ, p.Prime ∧ discr K = -p ∧ (p % 8 = 3 ∨ p = 23 ∨ p = 31) := by
  obtain ⟨p, hp, hp4, hDp⟩ := exists_prime_discr_eq_neg_of_odd_classNumber_of_ne_one hK hD
    (by rw [h3]; decide) (by omega)
  refine ⟨p, hp, hDp, ?_⟩
  by_cases hp8 : p % 8 = 3
  · exact Or.inl hp8
  right
  -- Now `p ≡ 7 (mod 8)`, so `disc K ≡ 1 (mod 8)` and `2` splits in `K`.
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsplit :=
    natAbs_discr_le_four_mul_pow_classNumber_of_fundamentalDiscriminantChar_discr_eq_one hK hD 2
      (by
        rw [Nat.cast_ofNat, fundamentalDiscriminantChar_two_eq_one_iff, hDp]
        omega)
  rw [h3, hDp, Int.natAbs_neg, Int.natAbs_natCast] at hsplit
  -- The field `ℚ(√-7)` has class number one.
  have h7 : p ≠ 7 := by
    rintro rfl
    have := NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants hK hDp (by simp)
    omega
  interval_cases p <;> first | omega | exact absurd hp (by decide)

end TauCeti.Multiquadratic

/-! ### Both exceptional discriminants occur

The discriminants `-23` and `-31` each have exactly three primitive reduced forms, so the fields
`ℚ(√-23)` and `ℚ(√-31)` have class number three
(`TauCeti.BinaryQuadraticForm.classNumber_eq_card_primitiveReducedForms`), and neither alternative
`p = 23`, `p = 31` can be dropped from `exists_prime_discr_eq_neg_of_classNumber_eq_three`.
-/

open Finset in
example : #(TauCeti.primitiveReducedForms 23) = 3 := by decide +kernel

open Finset in
example : #(TauCeti.primitiveReducedForms 31) = 3 := by decide +kernel
