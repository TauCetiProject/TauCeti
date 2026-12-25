/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.OddPrime
public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Relative.Degree
public import TauCeti.RingTheory.Cyclotomic.ComplexField
import TauCeti.NumberTheory.Multiquadratic.Cyclotomic.FundamentalDiscriminant

/-!
# The prime-discriminant compositum of `ℚ(√3)`

The factorization `12 = (-4) · (-3)` identifies the candidate narrow genus field with
`ℚ(i, √3)`. This concrete presentation is used to identify the narrow Hilbert class field;
unlike the ordinary genus field, it allows ramification at the real places.

Both calculations specialize the odd-prime results
`genusPrimeDiscriminants_eq_of_eq_neg_oddPrimeDiscriminant` and
`candidateGenusField_eq_of_eq_neg_oddPrimeDiscriminant` at `p = 3`, as the corresponding
`ℚ(√-5)` results `genusPrimeDiscriminants_neg_five` and `candidateGenusField_neg_five_eq` in
`TauCeti.NumberTheory.Multiquadratic.MinusFive.GenusField` do at `p = 5`.

The discriminant `12` places the compositum inside the twelfth cyclotomic field. Both
have degree four over `ℚ`, so they coincide inside `ℂ`. This gives a totally complex
quadratic extension of the embedded real base `ℚ(√3)`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §6.A.
* F. Lemmermeyer, *Reciprocity Laws: From Euler to Eisenstein*, §2.2.
-/

public noncomputable section

open IntermediateField

namespace TauCeti.Multiquadratic

/-- The prime-discriminant factorization of the discriminant of `ℚ(√3)` is `12 = (-4)·(-3)`. -/
@[simp] theorem genusPrimeDiscriminants_three (hd : Squarefree (3 : ℤ)) :
    genusPrimeDiscriminants hd = {-4, -3} := by
  rw [genusPrimeDiscriminants_eq_of_eq_neg_oddPrimeDiscriminant Nat.prime_three (by decide) hd
    (by norm_num), oddPrimeDiscriminant_of_mod_four_eq_three (by norm_num)]
  norm_num

/-- The prime-discriminant compositum of `ℚ(√3)` is `ℚ(i, √3)`. -/
@[simp] theorem candidateGenusField_three_eq (hd : Squarefree (3 : ℤ)) :
    candidateGenusField hd = adjoin ℚ ({Complex.I, (Real.sqrt 3 : ℂ)} : Set ℂ) := by
  simpa using candidateGenusField_eq_of_eq_neg_oddPrimeDiscriminant Nat.prime_three (by decide) hd
    (by norm_num)

open TauCeti.Cyclotomic
open _root_.Int (prime_three)

/-- The compositum `ℚ(i, √3)` is the twelfth cyclotomic field inside `ℂ`.
The simp normal form remains the radical presentation in `candidateGenusField_three_eq`. -/
theorem candidateGenusField_three_eq_complexField :
    candidateGenusField prime_three.squarefree = complexField 12 := by
  apply IntermediateField.eq_of_le_of_finrank_eq
  · simpa [complexField_def, complexRoot_def] using
      candidateGenusField_le_adjoin_exp prime_three.squarefree
  rw [finrank_candidateGenusField, genusPrimeDiscriminants_three,
    IsCyclotomicExtension.Rat.finrank 12 (complexField 12)]
  decide

/-- The prime-discriminant compositum of `ℚ(√3)` is totally complex. -/
instance isTotallyComplex_candidateGenusField_three :
    NumberField.IsTotallyComplex (candidateGenusField prime_three.squarefree) := by
  rw [candidateGenusField_three_eq_complexField]
  exact IsCyclotomicExtension.Rat.isTotallyComplex (n := 12) _ (by decide)

/-- The extension `ℚ(i, √3)/ℚ(√3)` is quadratic. -/
instance isQuadraticExtension_candidateGenusField_three :
    Algebra.IsQuadraticExtension (candidateGenusFieldBase prime_three.squarefree)
      (candidateGenusField prime_three.squarefree) where
  finrank_eq_two' := by
    rw [finrank_candidateGenusField_over_candidateGenusFieldBase, genusPrimeDiscriminants_three]
    decide

end TauCeti.Multiquadratic
