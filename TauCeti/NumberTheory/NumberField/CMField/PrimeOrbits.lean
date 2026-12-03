/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
import Mathlib.NumberTheory.RamificationInertia.Galois

/-!
# Prime orbits over CM subfields

In a CM number field `E` Galois over a CM subfield `K`, the relative prime orbits are the
fibers of contraction to the base, and conjugation exchanges the fibers over conjugate primes.
If `K` is imaginary quadratic, the primes above a rational prime can all be reached using
relative automorphisms and complex conjugation. This requires neither absolute normality nor
unramifiedness.

The prime-orbit description is `New.Parameters.exists_smul_eq_or_star` in
`grh/src/New/Derivatives/Field/PrimeDecomposition.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open NumberField NumberField.IsCMField
open scoped Pointwise

namespace Ideal

/-- In a CM number field Galois over a CM subfield, two primes differ by a relative automorphism
possibly followed by complex conjugation precisely when their contractions coincide up to
complex conjugation. -/
theorem exists_smul_eq_or_complexConj_smul_eq_iff
    {K E : Type*} [Field K] [CharZero K] [Algebra.IsIntegral ℚ K] [IsCMField K]
    [Field E] [NumberField E] [IsCMField E] [Algebra K E] [IsGalois K E]
    (P Q : Ideal (𝓞 E)) [P.IsPrime] [Q.IsPrime] :
    (∃ τ : E ≃ₐ[K] E, τ • P = Q ∨ complexConj E • (τ • P) = Q) ↔
      P.under (𝓞 K) = Q.under (𝓞 K) ∨ complexConj K • P.under (𝓞 K) = Q.under (𝓞 K) := by
  have : NumberField K := NumberField.of_tower ℚ E K
  constructor
  · rintro ⟨τ, rfl | rfl⟩
    · exact Or.inl (P.under_smul (𝓞 K) τ).symm
    · exact Or.inr (by rw [under_complexConj_smul, under_smul])
  · rintro (h | h)
    · obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 E) (E ≃ₐ[K] E) P Q h
      exact ⟨τ, Or.inl hτ.symm⟩
    · have hconj : complexConj E * complexConj E = 1 :=
        Algebra.IsQuadraticExtension.algEquiv_mul_self (maximalRealSubfield E) E (complexConj E)
      have hcK : complexConj K * complexConj K = 1 :=
        Algebra.IsQuadraticExtension.algEquiv_mul_self (maximalRealSubfield K) K (complexConj K)
      have h' : P.under (𝓞 K) = (complexConj E • Q).under (𝓞 K) := by
        rw [under_complexConj_smul, ← h, ← mul_smul, hcK, one_smul]
      obtain ⟨τ, hτ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 K) (𝓞 E) (E ≃ₐ[K] E) P
        (complexConj E • Q) h'
      exact ⟨τ, Or.inr (by rw [← hτ, ← mul_smul, hconj, one_smul])⟩

/-- Primes of a CM number field Galois over an imaginary quadratic subfield, lying over the same
rational prime, differ by a relative automorphism possibly followed by complex conjugation. -/
theorem exists_smul_eq_or_complexConj_smul_eq
    {K E : Type*} [Field K] [CharZero K] [IsTotallyComplex K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [Algebra K E] [IsGalois K E]
    (P Q : Ideal (𝓞 E)) [P.IsPrime] [Q.IsPrime] (h : P.under ℤ = Q.under ℤ) :
    ∃ τ : E ≃ₐ[K] E, τ • P = Q ∨ complexConj E • (τ • P) = Q := by
  let : IsCMField K := ofCMExtension ℚ K
  have : NumberField K := ⟨⟩
  obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq ℤ (𝓞 K) (K ≃ₐ[ℚ] K)
    (P.under (𝓞 K)) (Q.under (𝓞 K)) (by simpa only [under_under] using h)
  apply (exists_smul_eq_or_complexConj_smul_eq_iff (K := K) P Q).2
  rcases σ.eq_one_or_eq_restrictScalars_complexConj with rfl | rfl
  · exact Or.inl (by simpa only [one_smul] using hσ.symm)
  · exact Or.inr (by simpa only [AlgEquiv.restrictScalars_smul_ideal] using hσ.symm)

end Ideal
