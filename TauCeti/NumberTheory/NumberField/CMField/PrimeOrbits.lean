/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.Basic
public import TauCeti.NumberTheory.NumberField.AutomorphismAction
import Mathlib.NumberTheory.RamificationInertia.Galois
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.RingTheory.Ideal.Pointwise

/-!
# Prime orbits over an imaginary quadratic field

In a CM field `E` containing an imaginary quadratic field `K`, an automorphism over `ℚ`
is either over `K` or is an automorphism over `K` followed by complex conjugation.
If `E/K` is Galois, the primes above a rational prime can all be reached using relative
automorphisms and complex conjugation. The relative orbits are the fibers of contraction
to the base, and conjugation exchanges the fibers over conjugate primes. This requires
neither absolute normality nor unramifiedness.

The prime-orbit description is `New.Parameters.exists_smul_eq_or_star` in
`grh/src/New/Derivatives/Field/PrimeDecomposition.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean) at `72fead1`.
-/

public section

open NumberField NumberField.IsCMField
open scoped Pointwise

/-- In a CM field containing an imaginary quadratic field `K`, every rational automorphism is
an automorphism over `K`, possibly followed by complex conjugation. -/
theorem AlgEquiv.exists_restrictScalars_eq_or_complexConj_mul_eq
    {K E : Type*} [Field K] [CharZero K] [IsCMField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
    [Algebra K E] (σ : E ≃ₐ[ℚ] E) :
    ∃ τ : E ≃ₐ[K] E, τ.restrictScalars ℚ = σ ∨
      (complexConj E).restrictScalars ℚ * τ.restrictScalars ℚ = σ := by
  let c : E ≃ₐ[ℚ] E := (complexConj E).restrictScalars ℚ
  let cK : K ≃ₐ[ℚ] K := (complexConj K).restrictScalars ℚ
  have hcK : cK ≠ 1 := fun h ↦ complexConj_ne_one K (AlgEquiv.restrictScalars_injective ℚ h)
  have hres : c.restrictNormal K = cK := by
    ext x
    apply (algebraMap K E).injective
    rw [AlgEquiv.restrictNormal_commutes]
    exact complexConj_algebraMap K E x
  have hc : c * c = 1 := AlgEquiv.ext (complexConj_apply_apply E)
  rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq ℚ K hcK (σ.restrictNormal K) with h | h
  · obtain ⟨τ, hτ⟩ := (AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one ℚ K E σ).2 h
    exact ⟨τ, Or.inl hτ⟩
  · let res : (E ≃ₐ[ℚ] E) →* (K ≃ₐ[ℚ] K) := AlgEquiv.restrictNormalHom K
    have heq : res σ = res c := h.trans hres.symm
    have hfix : (c * σ).restrictNormal K = 1 := calc
      _ = res c * res σ := map_mul res c σ
      _ = res (c * c) := by rw [heq, map_mul]
      _ = 1 := by simp [hc]
    obtain ⟨τ, hτ⟩ :=
      (AlgEquiv.mem_range_restrictScalarsHom_iff_restrictNormal_eq_one ℚ K E (c * σ)).2 hfix
    rw [AlgEquiv.restrictScalarsHom_apply] at hτ
    exact ⟨τ, Or.inr (by rw [hτ, ← mul_assoc, hc, one_mul])⟩

namespace Ideal

/-- Contracting the conjugate of an ideal to a CM subfield gives the conjugate contraction. -/
@[simp] theorem under_complexConj_smul
    {K E : Type*} [Field K] [CharZero K] [Algebra.IsIntegral ℚ K] [IsCMField K]
    [Field E] [CharZero E] [Algebra.IsIntegral ℚ E] [IsCMField E]
    [Algebra K E] (P : Ideal (𝓞 E)) :
    (complexConj E • P).under (𝓞 K) = complexConj K • P.under (𝓞 K) := by
  refine under_smul_eq_smul_under (fun x ↦ ?_) P
  apply FaithfulSMul.algebraMap_injective (𝓞 E) E
  simp only [algebraMap_smul_eq_apply, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 E) E,
    IsScalarTower.algebraMap_apply (𝓞 K) K E, complexConj_algebraMap]

/-- Primes of a CM field Galois over an imaginary quadratic subfield, lying over the same
rational prime, differ by a relative automorphism possibly followed by complex conjugation. -/
theorem exists_smul_eq_or_complexConj_smul_eq
    {K E : Type*} [Field K] [CharZero K] [IsCMField K] [Algebra.IsQuadraticExtension ℚ K]
    [Field E] [NumberField E] [IsCMField E] [Algebra K E] [IsGalois K E]
    (P Q : Ideal (𝓞 E)) [P.IsPrime] [Q.IsPrime] (h : P.under ℤ = Q.under ℤ) :
    ∃ τ : E ≃ₐ[K] E, τ • P = Q ∨ complexConj E • (τ • P) = Q := by
  have : NumberField K := ⟨⟩
  have : (Q.under (𝓞 K)).LiesOver (P.under ℤ) := ⟨by rwa [under_under]⟩
  obtain ⟨σ, hσ⟩ := exists_smul_eq_of_isGaloisGroup (P.under ℤ)
    (P.under (𝓞 K)) (Q.under (𝓞 K)) (K ≃ₐ[ℚ] K)
  let c : K ≃ₐ[ℚ] K := (complexConj K).restrictScalars ℚ
  have hc : c ≠ 1 := fun he ↦ complexConj_ne_one K (AlgEquiv.restrictScalars_injective ℚ he)
  rcases Algebra.IsQuadraticExtension.algEquiv_eq_one_or_eq ℚ K hc σ with rfl | rfl
  · have : Q.LiesOver (P.under (𝓞 K)) := ⟨by simpa using hσ⟩
    obtain ⟨τ, hτ⟩ := exists_smul_eq_of_isGaloisGroup (P.under (𝓞 K)) P Q (E ≃ₐ[K] E)
    exact ⟨τ, Or.inl hτ⟩
  · rw [AlgEquiv.restrictScalars_smul_ideal] at hσ
    have hconj : complexConj E * complexConj E = 1 := AlgEquiv.ext (complexConj_apply_apply E)
    have hcK : complexConj K * complexConj K = 1 := AlgEquiv.ext (complexConj_apply_apply K)
    have : (complexConj E • Q).LiesOver (P.under (𝓞 K)) := ⟨by
      rw [under_complexConj_smul, ← hσ, ← mul_smul, hcK, one_smul]⟩
    obtain ⟨τ, hτ⟩ := exists_smul_eq_of_isGaloisGroup (P.under (𝓞 K)) P
      (complexConj E • Q) (E ≃ₐ[K] E)
    exact ⟨τ, Or.inr (by rw [hτ, ← mul_smul, hconj, one_smul])⟩

end Ideal
