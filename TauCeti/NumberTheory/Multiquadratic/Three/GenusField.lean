/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Multiquadratic.CandidateGenusField.Degree
import TauCeti.NumberTheory.Multiquadratic.CMField.Basic
import TauCeti.FieldTheory.IntermediateField.Adjoin.Square

/-!
# The prime-discriminant compositum of `ℚ(√3)`

The factorization `12 = (-4) · (-3)` identifies the candidate narrow genus field with
`ℚ(i, √3)`. This concrete presentation is used to identify the narrow Hilbert class field;
unlike the ordinary genus field, it allows ramification at the real places.

Both calculations adapt the corresponding ones for `ℚ(√-5)`, `genusPrimeDiscriminants_neg_five`
and `candidateGenusField_neg_five_eq` in `TauCeti.NumberTheory.Multiquadratic.MinusFive.GenusField`.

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
  apply genusPrimeDiscriminants_eq hd
  · intro P hP
    fin_cases hP
    · exact isPrimeDiscriminant_neg_four
    · simpa [oddPrimeDiscriminant_of_mod_four_eq_three (by norm_num : 3 % 4 = 3)]
        using isPrimeDiscriminant_oddPrimeDiscriminant (p := 3) (by decide) (by decide)
  · norm_num [fundamentalDiscriminant_of_mod_four_ne_one (by decide : (3 : ℤ) % 4 ≠ 1)]

/-- The prime-discriminant compositum of `ℚ(√3)` is `ℚ(i, √3)`. -/
theorem candidateGenusField_three_eq (hd : Squarefree (3 : ℤ)) :
    candidateGenusField hd = adjoin ℚ ({Complex.I, (Real.sqrt 3 : ℂ)} : Set ℂ) := by
  have hdeg : Module.finrank ℚ
      (adjoin ℚ ({Complex.I, (Real.sqrt 3 : ℂ)} : Set ℂ)) = 4 := by
    simpa using finrank_adjoin_I_sqrt_prime 3 Nat.prime_three
  have := Module.finite_of_finrank_pos (hdeg ▸ (by norm_num : 0 < 4))
  apply IntermediateField.eq_of_le_of_finrank_eq
  · rw [candidateGenusField_def]
    refine TauCeti.IntermediateField.adjoin_le_of_forall_sq_eq ?_
    rintro _ ⟨P, rfl⟩
    have hP : P.val ∈ ({-4, -3} : Finset ℤ) := by
      simpa only [genusPrimeDiscriminants_three hd] using P.property
    have hI : Complex.I ∈ adjoin ℚ ({Complex.I, (Real.sqrt 3 : ℂ)} : Set ℂ) :=
      subset_adjoin ℚ _ (by simp)
    have hsqrt : (Real.sqrt 3 : ℂ) ∈
        adjoin ℚ ({Complex.I, (Real.sqrt 3 : ℂ)} : Set ℂ) :=
      subset_adjoin ℚ _ (by simp)
    rcases (Finset.mem_insert.trans (or_congr_right Finset.mem_singleton)).mp hP with hP | hP
    · exact ⟨Complex.I, hI, by simp [hP]⟩
    · refine ⟨Complex.I * (Real.sqrt 3 : ℂ), mul_mem hI hsqrt, ?_⟩
      simp [hP, primeDiscriminantRadicand, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt]
  · rw [finrank_candidateGenusField, genusPrimeDiscriminants_three,
      hdeg]
    norm_num

end TauCeti.Multiquadratic
