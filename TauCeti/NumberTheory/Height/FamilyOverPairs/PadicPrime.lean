/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Height.FamilyOverPairs.Basic
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding

import Mathlib.LinearAlgebra.Countable
import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.AlgClEmbedding
import TauCeti.NumberTheory.Padics.Cardinality

/-!
# The prime of a number field induced by a pair

Let `K` be a number field with a complex embedding `f : K →+* ℂ`. A pair `ι`, an isomorphism
`ℂ ≃+* PadicAlgCl ℓ` for a prime `ℓ`, restricts along `f` to an embedding
`K →+* PadicAlgCl ℓ`, so it induces a prime `𝔮` of `𝓞 K` over `ℓ`
(`TauCeti.PrimePadicIso.padicPrime`). On `K` the absolute value `w ↦ |ι(f w)|` is the absolute
value `|·|_𝔮` at `𝔮` that extends `|·|_ℓ`: the local-degree root
`|·|_𝔮 = ‖·‖_𝔮 ^ (1 / [K_𝔮 : ℚ_ℓ])` of Mathlib's finite place `‖·‖_𝔮`, which is normalised by
the absolute norm of `𝔮`. Every prime of `K` over `ℓ` arises from some pair over `ℓ`: an
embedding `K →+* PadicAlgCl ℓ` inducing it extends, by the Steinitz extension theorem, to an
isomorphism `ℂ ≃+* PadicAlgCl ℓ` that agrees with it on `f(K)`.

This is part (a) of §7.2 of the ShortGRH roadmap `OneSidedPrimeSumBoundsAndAdmissibleData`.

## Main definitions

* `TauCeti.PrimePadicIso.padicPrime`: the prime of `𝓞 K` induced by a pair and a complex
  embedding of `K`.

## Main results

* `TauCeti.PrimePadicIso.norm_iso_apply_eq_relativeAbsValue`: `|ι(f w)| = |w|_𝔮` for every
  `w ∈ K`, where `𝔮` is the prime of `ι`.
* `TauCeti.PrimePadicIso.natCast_prime_mem_padicPrime`: the prime of `ι` lies over `ℓ(ι)`.
* `TauCeti.PrimePadicIso.exists_prime_eq_and_padicPrime_eq`: every prime of `K` over `ℓ` is the
  prime of a pair over `ℓ`; `TauCeti.PrimePadicIso.exists_padicPrime_eq_iff` combines both
  directions.
-/

public section

open NumberField IsDedekindDomain

namespace TauCeti.PrimePadicIso

variable {K : Type*} [Field K] [NumberField K]

/-- The prime `𝔮` of `𝓞 K` induced by a pair `ι` and a complex embedding `f` of the number field
`K`: the prime of the embedding `ι ∘ f : K →+* PadicAlgCl ℓ`, which consists of the integers `w`
of `K` with `|ι(f w)| < 1`. -/
noncomputable def padicPrime (ι : PrimePadicIso) (f : K →+* ℂ) : HeightOneSpectrum (𝓞 K) :=
  ((ι.iso : ℂ →+* PadicAlgCl ι.prime).comp f).padicPrime ι.prime

/-- An integer `w` of `K` lies in the prime of `ι` exactly when `|ι(f w)| < 1`. -/
@[simp]
theorem mem_padicPrime_iff (ι : PrimePadicIso) (f : K →+* ℂ) {w : 𝓞 K} :
    w ∈ (ι.padicPrime f).asIdeal ↔ ‖ι.iso (f w)‖ < 1 :=
  RingHom.mem_padicPrime_iff _ _

/-- The prime of `ι` contains the prime number `ℓ(ι)`: it lies over `ℓ(ι)`. -/
theorem natCast_prime_mem_padicPrime (ι : PrimePadicIso) (f : K →+* ℂ) :
    (ι.prime : 𝓞 K) ∈ (ι.padicPrime f).asIdeal :=
  RingHom.natCast_p_mem_padicPrime _ _

/-- **The absolute value of a pair on a number field.** For every `w ∈ K`, `|ι(f w)| = |w|_𝔮`,
where `𝔮` is the prime of `ι` and `|·|_𝔮` is the absolute value at `𝔮` extending `|·|_ℓ`: the
local-degree root of the finite place at `𝔮`. -/
theorem norm_iso_apply_eq_relativeAbsValue (ι : PrimePadicIso) (f : K →+* ℂ) (w : K) :
    ‖ι.iso (f w)‖ = (FinitePlace.mk (ι.padicPrime f)).relativeAbsValue ℚ w :=
  DFunLike.congr_fun
    (((ι.iso : ℂ →+* PadicAlgCl ι.prime).comp f).place_eq_relativeAbsValue_padicPrime ι.prime) w

/-- The local-degree power of `|ι(f w)|` is the value at `w` of the finite place of the prime of
`ι`: `|ι(f w)| ^ [K_𝔮 : ℚ_ℓ] = ‖w‖_𝔮`. -/
theorem norm_iso_apply_pow_localDegree (ι : PrimePadicIso) (f : K →+* ℂ) (w : K) :
    ‖ι.iso (f w)‖ ^ (FinitePlace.mk (ι.padicPrime f)).localDegree ℚ =
      FinitePlace.mk (ι.padicPrime f) w :=
  ((ι.iso : ℂ →+* PadicAlgCl ι.prime).comp f).norm_pow_localDegree ι.prime w

/-- **Every prime of a number field is the prime of a pair.** Let `ℓ` be a prime number and `𝔮`
a prime of `𝓞 K` over `ℓ`. For every complex embedding `f` of `K` there is a pair `ι` over `ℓ`
whose prime is `𝔮`. An embedding `σ : K →+* PadicAlgCl ℓ` inducing `𝔮` extends to an isomorphism
`PadicAlgCl ℓ ≃+* ℂ` sending `σ w` to `f w`, whose inverse is the pair. -/
theorem exists_prime_eq_and_padicPrime_eq (f : K →+* ℂ) {ℓ : ℕ} (hℓ : ℓ.Prime)
    {v : HeightOneSpectrum (𝓞 K)} (hv : (ℓ : 𝓞 K) ∈ v.asIdeal) :
    ∃ ι : PrimePadicIso, ι.prime = ℓ ∧ ι.padicPrime f = v := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨σ, hσ⟩ := TauCeti.exists_ringHom_padicAlgCl_padicPrime_eq ℓ hv
  have : Countable K := Countable.of_moduleFinite (R := ℚ)
  let := σ.toAlgebra
  obtain ⟨φ, hφ⟩ := TauCeti.Padic.exists_ringEquiv_complex_apply_algebraMap ℓ (PadicAlgCl ℓ) f
  refine ⟨⟨ℓ, φ.symm⟩, rfl, ?_⟩
  have hcomp : (φ.symm : ℂ →+* PadicAlgCl ℓ).comp f = σ := by
    ext w
    exact φ.symm_apply_eq.mpr (hφ w).symm
  rw [← hσ, padicPrime]
  exact congrArg (fun g : K →+* PadicAlgCl ℓ ↦ g.padicPrime ℓ) hcomp

/-- **The primes of pairs over `ℓ`.** For a prime number `ℓ` and a complex embedding `f` of `K`,
a prime of `𝓞 K` is the prime of some pair over `ℓ` exactly when it lies over `ℓ`. -/
theorem exists_padicPrime_eq_iff (f : K →+* ℂ) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (v : HeightOneSpectrum (𝓞 K)) :
    (∃ ι : PrimePadicIso, ι.prime = ℓ ∧ ι.padicPrime f = v) ↔ (ℓ : 𝓞 K) ∈ v.asIdeal := by
  refine ⟨?_, exists_prime_eq_and_padicPrime_eq f hℓ⟩
  rintro ⟨ι, rfl, rfl⟩
  exact ι.natCast_prime_mem_padicPrime f

end TauCeti.PrimePadicIso
