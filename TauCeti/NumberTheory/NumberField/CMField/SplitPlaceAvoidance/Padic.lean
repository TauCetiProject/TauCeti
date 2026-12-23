/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.SplitPlaceAvoidance
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.AlgClEmbedding

/-!
# Places above `ℓ` apart from a finite set, induced by complex embeddings

Let `K ⊆ E` be CM fields with `[K : ℚ] = 2`, `ℓ` a prime, `ι : ℂ ≃ PadicAlgCl ℓ` a field
isomorphism and `u₀` a finite place of `K` above `ℓ`. Let `T` be a finite set of finite places of
`E` with `2 · |T| < |primesOver ℓ (𝓞 E)|`. Then some finite place `x` of `E` over `u₀` has
`x ∉ T` and `conj x ∉ T`
(`IsDedekindDomain.HeightOneSpectrum.exists_liesOver_notMem_and_conjPlace_notMem`), and `x` is the
prime `RingHom.padicPrime` of `ι ∘ τ` for a complex embedding `τ` of `E`
(`TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq`). Both together are
`IsDedekindDomain.HeightOneSpectrum.exists_liesOver_padicPrime_comp_eq_and_notMem`.

## Provenance

Adapted and generalized from `New.GaloisRep.exists_place_apart` and `New.GaloisRep.IsPlaceApart`
in `src/Lib/GaloisRep/Main/SplitCase.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC, descended from https://github.com/lsernau/grh-lean), where `T`
consists of two places, `E` contains a primitive `5040`-th root of unity in place of the counting
hypothesis, and the embedding is one of an algebraic closure of `ℚ` into `PadicAlgCl ℓ`.
-/

public section

open NumberField NumberField.IsCMField Ideal

namespace IsDedekindDomain.HeightOneSpectrum

variable {K E : Type*} [Field K] [NumberField K] [IsCMField K]
  [Field E] [NumberField E] [IsCMField E] [Algebra K E]

/-- **A place above `ℓ` apart from a finite set, induced by a complex embedding.** Let `K ⊆ E`
be CM fields with `[K : ℚ] = 2`, `ι : ℂ ≃ PadicAlgCl ℓ`, and `u₀` a finite place of `K` above
the prime `ℓ`. If `2 · |T| < |primesOver ℓ (𝓞 E)|` for a finite set `T` of finite places of
`E`, there are a place `x` of `E` over `u₀` with `x ∉ T` and `conj x ∉ T`, and a complex
embedding `τ` of `E` such that `ι ∘ τ` induces `x`. -/
theorem exists_liesOver_padicPrime_comp_eq_and_notMem (hK : Module.finrank ℚ K = 2) {ℓ : ℕ}
    [Fact ℓ.Prime] (ι : ℂ ≃+* PadicAlgCl ℓ) (u₀ : HeightOneSpectrum (𝓞 K))
    (hℓ : (ℓ : 𝓞 K) ∈ u₀.asIdeal) (T : Finset (HeightOneSpectrum (𝓞 E)))
    (hT : 2 * T.card < ((u₀.asIdeal.under ℤ).primesOver (𝓞 E)).ncard) :
    ∃ (x : HeightOneSpectrum (𝓞 E)) (τ : E →+* ℂ), x.asIdeal.LiesOver u₀.asIdeal ∧
      (ι.toRingHom.comp τ).padicPrime ℓ = x ∧ x ∉ T ∧ x.conjPlace ∉ T := by
  obtain ⟨x, hx, hxT, hcT⟩ := exists_liesOver_notMem_and_conjPlace_notMem hK u₀ T hT
  have hℓx : (ℓ : 𝓞 E) ∈ x.asIdeal := by
    have h : (ℓ : 𝓞 K) ∈ x.asIdeal.under (𝓞 K) := by
      rwa [← LiesOver.over (P := x.asIdeal) (p := u₀.asIdeal)]
    simpa using Ideal.mem_comap.mp h
  obtain ⟨σ, hσ⟩ := TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq ℓ hℓx
  refine ⟨x, ι.symm.toRingHom.comp σ, hx, ?_, hxT, hcT⟩
  rw [← RingHom.comp_assoc]
  simpa using hσ

end IsDedekindDomain.HeightOneSpectrum
