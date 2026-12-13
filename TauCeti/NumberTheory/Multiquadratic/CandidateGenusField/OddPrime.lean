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
# The prime-discriminant compositum of `ℚ(√-p*)`

Let `p` be an odd prime with odd prime discriminant `p* = ±p`, so that `p* ≡ 1 (mod 4)`. The
squarefree integer `d = -p*` is then `≡ 3 (mod 4)`, and the fundamental discriminant `4d` of
`ℚ(√d)` factors as `(-4) · p*`. The prime-discriminant compositum is `ℚ(i, √p)`: the radicand of
`-4` is `-1`, with square root `i`, and the radicand `p*` has square root `√p` or `i√p`.

This covers both signatures: `p = 3` gives the real field `ℚ(√3)` and `p = 5` the imaginary
field `ℚ(√-5)`. The proofs generalize the calculation for `ℚ(√-5)` that was first formalized in
`TauCeti.NumberTheory.Multiquadratic.MinusFive.GenusField`.

## Main results

* `TauCeti.Multiquadratic.genusPrimeDiscriminants_eq_of_eq_neg_oddPrimeDiscriminant`: the
  prime discriminants of `ℚ(√-p*)` are `-4` and `p*`.
* `TauCeti.Multiquadratic.candidateGenusField_eq_of_eq_neg_oddPrimeDiscriminant`: the
  prime-discriminant compositum of `ℚ(√-p*)` is `ℚ(i, √p)`.

## References

* D. A. Cox, *Primes of the Form x² + ny²*, §6.A.
* F. Lemmermeyer, *Reciprocity Laws: From Euler to Eisenstein*, §2.2.
-/

public section

open IntermediateField

namespace TauCeti.Multiquadratic

/-- For an odd prime `p`, the prime-discriminant factorization of the discriminant of `ℚ(√-p*)`
is `-4p* = (-4) · p*`. -/
theorem genusPrimeDiscriminants_eq_of_eq_neg_oddPrimeDiscriminant {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) {d : ℤ} (hd : Squarefree d) (hdp : d = -oddPrimeDiscriminant p) :
    genusPrimeDiscriminants hd = {-4, oddPrimeDiscriminant p} := by
  subst hdp
  exact genusPrimeDiscriminants_eq hd (by simp [isPrimeDiscriminant_oddPrimeDiscriminant hp hodd])
    (prod_neg_four_oddPrimeDiscriminant hodd)

/-- For an odd prime `p`, the prime-discriminant compositum of `ℚ(√-p*)` is `ℚ(i, √p)`. -/
theorem candidateGenusField_eq_of_eq_neg_oddPrimeDiscriminant {p : ℕ} (hp : p.Prime)
    (hodd : Odd p) {d : ℤ} (hd : Squarefree d) (hdp : d = -oddPrimeDiscriminant p) :
    candidateGenusField hd = adjoin ℚ ({Complex.I, (Real.sqrt p : ℂ)} : Set ℂ) := by
  have hdeg := finrank_adjoin_I_sqrt_prime p hp
  have := Module.finite_of_finrank_pos (hdeg ▸ (by norm_num : 0 < 4))
  have hgenus := genusPrimeDiscriminants_eq_of_eq_neg_oddPrimeDiscriminant hp hodd hd hdp
  apply IntermediateField.eq_of_le_of_finrank_eq
  · rw [candidateGenusField_def]
    refine TauCeti.IntermediateField.adjoin_le_of_forall_sq_eq ?_
    rintro _ ⟨P, rfl⟩
    have hI : Complex.I ∈ adjoin ℚ ({Complex.I, (Real.sqrt p : ℂ)} : Set ℂ) :=
      subset_adjoin ℚ _ (by simp)
    have hsqrt : (Real.sqrt p : ℂ) ∈ adjoin ℚ ({Complex.I, (Real.sqrt p : ℂ)} : Set ℂ) :=
      subset_adjoin ℚ _ (by simp)
    have hsq : (Real.sqrt p : ℂ) ^ 2 = p := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg p), Complex.ofReal_natCast]
    have hP : P.val ∈ ({-4, oddPrimeDiscriminant p} : Finset ℤ) := by
      simpa only [hgenus] using P.property
    rw [genusFieldRoot_sq]
    rcases Finset.mem_insert.1 hP with hP | hP
    · exact ⟨Complex.I, hI, by simp [hP]⟩
    · rw [Finset.mem_singleton.1 hP, primeDiscriminantRadicand_oddPrimeDiscriminant hodd]
      rcases oddPrimeDiscriminant_eq_or_eq_neg (p := p) with h | h
      · exact ⟨_, hsqrt, by rw [hsq, h]; push_cast; ring⟩
      · exact ⟨_, mul_mem hI hsqrt, by rw [mul_pow, hsq, h]; push_cast; simp⟩
  · have hne : (-4 : ℤ) ≠ oddPrimeDiscriminant p := by
      have := oddPrimeDiscriminant_mod_four_eq_one_iff.2 hodd
      omega
    rw [finrank_candidateGenusField, hgenus, hdeg, Finset.card_pair hne]
    norm_num

end TauCeti.Multiquadratic
