/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import TauCeti.NumberTheory.NumberField.FinitePlace.Padic.Embedding
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.SplitsCompletely.Basic

/-!
# Primes of `p`-adic embeddings under the Galois group

Let `σ : E →+* F` be an embedding of a number field into a normed division ring over `ℚ_[p]`.
Precomposing `σ` with an automorphism `g` of `E` moves its prime `v_σ` to `g⁻¹ • v_σ`.

Fix `ι : ℂ →+* F`. For a Galois number field `E`, the Galois group permutes the complex
embeddings `τ` simply transitively and the primes above `p` transitively, so every prime above
`p` is the prime of some `ι ∘ τ`. If `p` splits completely, the decomposition groups are trivial
and `τ ↦ v_{ι ∘ τ}` is a bijection from the complex embeddings onto the primes above `p`.

## Main results

* `RingHom.asIdeal_padicPrime_comp_algEquiv`: `v_{σ ∘ g} = g⁻¹ • v_σ`.
* `RingHom.padicPrime_comp_injective`: over a completely split prime `p` of a Galois number
  field, distinct complex embeddings `τ` give distinct primes of `ι ∘ τ`.
* `RingHom.exists_padicPrime_comp_eq`: every prime above `p` is the prime of some `ι ∘ τ`.

## References

`RingHom.asIdeal_padicPrime_comp_algEquiv` has the statement of the lemma of the same name in the
closed Tau Ceti pull request [#49079](https://github.com/TauCetiProject/TauCeti/pull/49079).
-/

public section

open Ideal IsDedekindDomain NumberField MulAction
open scoped Pointwise

namespace RingHom

variable {E : Type*} [Field E] [NumberField E] {F : Type*} [NormedDivisionRing F]
  {p : ℕ} [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- The prime of `σ` lies above the ideal `(p)` of `ℤ`. -/
instance liesOver_span_padicPrime (σ : E →+* F) :
    (σ.padicPrime p).asIdeal.LiesOver (span {(p : ℤ)}) :=
  (TauCeti.NumberField.liesOver_span_natCast_iff (Ideal.IsPrime.ne_top inferInstance)).mpr
    (σ.natCast_p_mem_padicPrime p)

/-- **The prime of an embedding precomposed with an automorphism.** The prime of `σ ∘ g` is the
translate by `g⁻¹` of the prime of `σ`. -/
theorem asIdeal_padicPrime_comp_algEquiv (σ : E →+* F) (g : Gal(E/ℚ)) :
    ((σ.comp (g : E →+* E)).padicPrime p).asIdeal = g⁻¹ • (σ.padicPrime p).asIdeal := by
  ext x
  rw [asIdeal_padicPrime_comp, Ideal.mem_comap, Ideal.mem_inv_pointwise_smul_iff]
  simp only [mem_padicPrime_iff, RingOfIntegers.mapRingHom_apply, RingOfIntegers.coe_smul',
    AlgEquiv.smul_def, RingHom.coe_coe]

variable (ι : ℂ →+* F)

/-- **Distinct embeddings induce distinct primes.** If `p` splits completely in a Galois number
field `E`, then `τ ↦ v_{ι ∘ τ}` is injective on the complex embeddings of `E`. -/
theorem padicPrime_comp_injective [IsGalois ℚ E]
    (hp : ((span {(p : ℤ)}).primesOver (𝓞 E)).ncard = Module.finrank ℚ E) :
    Function.Injective fun τ : E →+* ℂ ↦ (ι.comp τ).padicPrime p := by
  intro τ τ' h
  obtain ⟨σ, rfl⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq (k := ℚ) τ τ'
    (Subsingleton.elim _ _)
  have hstab := (ncard_primesOver_eq_finrank_iff_stabilizer_eq_bot ℚ E (span {(p : ℤ)})
    ((ι.comp τ).padicPrime p).asIdeal).mp hp
  have hg : σ.symm⁻¹ ∈ stabilizer Gal(E/ℚ) ((ι.comp τ).padicPrime p).asIdeal := by
    rw [mem_stabilizer_iff, ← asIdeal_padicPrime_comp_algEquiv, RingHom.comp_assoc]
    exact congrArg HeightOneSpectrum.asIdeal h.symm
  rw [hstab, Subgroup.mem_bot, inv_eq_one] at hg
  ext x
  simp [hg]

/-- **Every prime above `p` is induced.** For a complex embedding `τ₀` of a Galois number field,
every prime above `p` is the prime of `ι ∘ τ` for some embedding `τ`. -/
theorem exists_padicPrime_comp_eq [IsGalois ℚ E] (τ₀ : E →+* ℂ) (w : HeightOneSpectrum (𝓞 E))
    [w.asIdeal.LiesOver (span {(p : ℤ)})] : ∃ τ : E →+* ℂ, (ι.comp τ).padicPrime p = w := by
  obtain ⟨g, hg⟩ := exists_smul_eq_of_isGaloisGroup (span {(p : ℤ)})
    ((ι.comp τ₀).padicPrime p).asIdeal w.asIdeal Gal(E/ℚ)
  refine ⟨τ₀.comp ((g⁻¹ : Gal(E/ℚ)) : E →+* E), HeightOneSpectrum.ext ?_⟩
  rw [← RingHom.comp_assoc, asIdeal_padicPrime_comp_algEquiv, inv_inv, hg]

end RingHom
