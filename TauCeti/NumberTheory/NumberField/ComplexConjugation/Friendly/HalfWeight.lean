/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.ComplexConjugation.ConjugatePlace
public import TauCeti.NumberTheory.NumberField.ComplexConjugation.HalfWeight
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
import TauCeti.NumberTheory.NumberField.ComplexConjugation.Friendly.Decomposition
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Galois

/-!
# Half the weight at a self-conjugate finite place

Fix a normal extension `Ω/ℚ` and an embedding `ιp` into a normed division algebra over `ℚ_[p]`.
Write `v(τ)` for the prime induced by `ιp ∘ τ` on a number field `K`. Suppose the weights satisfy
`m(c ∘ τ) + m(τ) = w` for all embeddings `τ` and complex conjugations `c`. Fix a self-conjugate
prime. If `m` is constant on the embeddings inducing this prime, their common value doubles to `w`.
Friendly places are self-conjugate by
`IsDedekindDomain.HeightOneSpectrum.IsFriendly.isSelfConjugate`.

When the largest totally real or CM subfield of `K` is CM, we work in the finite normal
closure of `τ(K)`. There a decomposition group supplies an automorphism acting on this
subfield by complex conjugation. Its lift to `Ω` preserves the prime on `K`, which suffices
for the abstract half-weight criterion. The argument does not require the prime to be unramified.

## Main results

* `TauCeti.NumberField.exists_padicPrime_comp_eq_and_comp_eq_complexConj` constructs the lift.
* `TauCeti.NumberField.two_nsmul_eq_of_isSelfConjugate` gives the weight formula.

## References

* B. Lawrence and A. Venkatesh, *Diophantine problems and p-adic period mappings*, §2.4,
  proof of Lemma 2.8.
-/

public section

open NumberField IsDedekindDomain HeightOneSpectrum
open scoped Pointwise

namespace TauCeti.NumberField

variable {K : Type*} [Field K] [NumberField K]
  {Ω : Type*} [Field Ω] [CharZero Ω] [Normal ℚ Ω]
  {F : Type*} [NormedDivisionRing F] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
  (ιp : Ω →+* F)

/-- If the prime induced by `ιp ∘ τ` is self-conjugate and the largest totally real or CM
subfield of `K` is CM, some automorphism of `Ω/ℚ` preserves that prime on `K` and acts by
complex conjugation on the image of the subfield. -/
theorem exists_padicPrime_comp_eq_and_comp_eq_complexConj
    [IsCMField (maximalRealOrCMSubfield K)] (τ : K →+* Ω)
    (hv : ((ιp.comp τ).padicPrime p).IsSelfConjugate) :
    ∃ δ : Gal(Ω/ℚ),
      (ιp.comp ((δ : Ω →+* Ω).comp τ)).padicPrime p = (ιp.comp τ).padicPrime p ∧
      ∀ x : maximalRealOrCMSubfield K,
        δ (τ x) = τ (IsCMField.complexConj (maximalRealOrCMSubfield K) x : K) := by
  let : Algebra K Ω := τ.toAlgebra
  have : IsScalarTower ℚ K Ω := .of_algebraMap_eq fun x ↦ by simp
  -- The action on primes is needed only in a finite Galois extension.
  let N := IntermediateField.normalClosure ℚ K Ω
  have : NumberField N := NumberField.of_module_finite ℚ N
  have : IsGalois ℚ N := ⟨⟩
  let σ : N →+* F := ιp.comp (algebraMap N Ω)
  let Q := (σ.padicPrime p).asIdeal
  let v := (ιp.comp τ).padicPrime p
  have he : σ.comp (algebraMap K N) = ιp.comp τ := by
    ext x
    simp only [σ, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply K N Ω,
      τ.algebraMap_toAlgebra]
  have hQ : Q.under (𝓞 K) = v.asIdeal :=
    (σ.asIdeal_padicPrime_comp p (algebraMap K N)).symm.trans (by rw [he])
  have : Q.LiesOver v.asIdeal := ⟨hQ.symm⟩
  have : Q.IsPrime := (σ.padicPrime p).isPrime
  obtain ⟨g, hg, hg'⟩ :=
    exists_smul_eq_of_complexConj_smul_under_eq v Q
      (isSelfConjugate_iff_complexConj_smul_eq.mp hv)
  let δ := g.liftNormal Ω
  have hd (x : K) : δ (τ x) = algebraMap N Ω (g (algebraMap K N x)) := by
    rw [← AlgEquiv.liftNormal_commutes g Ω (algebraMap K N x),
      ← IsScalarTower.algebraMap_apply K N Ω,
      τ.algebraMap_toAlgebra]
  refine ⟨δ, ?_, ?_⟩
  · have hδ : ιp.comp ((δ : Ω →+* Ω).comp τ) =
        (σ.comp (g : N →+* N)).comp (algebraMap K N) := by
      ext x
      exact congrArg ιp (hd x)
    apply HeightOneSpectrum.ext
    rw [hδ, RingHom.asIdeal_padicPrime_comp, RingHom.asIdeal_padicPrime_comp_algEquiv,
      inv_smul_eq_iff.mpr hg.symm]
    exact hQ
  · intro x
    rw [hd, hg', ← IsScalarTower.algebraMap_apply K N Ω, τ.algebraMap_toAlgebra]

/-- **Half the weight at a self-conjugate place.** If the weights on embeddings sum to `w`
on every complex-conjugate pair and are constant on the embeddings inducing the same prime
as `τ`, then `2 • m τ = w` whenever this prime is self-conjugate. -/
theorem two_nsmul_eq_of_isSelfConjugate {A : Type*} [AddRightCancelMonoid A]
    {m : (K →+* Ω) → A} {w : A}
    (hm : ∀ c ∈ complexConjugations Ω, ∀ τ, m ((c : Ω →+* Ω).comp τ) + m τ = w)
    {τ : K →+* Ω}
    (hplace : ∀ τ', (ιp.comp τ').padicPrime p = (ιp.comp τ).padicPrime p → m τ' = m τ)
    (hv : ((ιp.comp τ).padicPrime p).IsSelfConjugate) :
    2 • m τ = w :=
  two_nsmul_eq_of_isCMField_imp_exists_comp_eq_complexConj
    (v := fun σ ↦ (ιp.comp σ).padicPrime p) hm (τ₀ := τ) hplace
    (fun _ ↦ exists_padicPrime_comp_eq_and_comp_eq_complexConj p ιp τ hv) rfl

end TauCeti.NumberField
