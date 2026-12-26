/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.PadicEmbedding

/-!
# `p`-adic embeddings of a CM field and complex conjugation

Let `E` be a CM field with complex conjugation `conj`, `p` a prime and `σ : E →+* F` an embedding
into a normed division ring over `ℚ_[p]`. Precomposing `σ` with `conj` sends the prime `v_σ` of `σ`
to its conjugate place, and precomposes the extension of `σ` to the finite adeles with the
conjugation of finite adeles.

## Main results

* `RingHom.padicPrime_comp_complexConj`: `v_{σ ∘ conj} = conj v_σ`.
* `RingHom.padicPrime_comp_star`: for a complex embedding `τ` and `ι : ℂ →+* F`, the prime of
  `ι ∘ conj ∘ τ` is the conjugate of the prime of `ι ∘ τ`.
* `RingHom.finiteAdeleRingExtension_comp_complexConj_apply`: `(σ ∘ conj)_𝔸 a = σ_𝔸 (conj a)` for
  every finite adele `a`.

## Provenance

The statements are counterparts of `New.adeleExtension_star` and of the conjugate-place
property of `New.placeOfEmb` in `src/Lib/ClassField/Places/ValuationSubrings.lean` of
grh-lean (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC). The
proofs here are new: both are the case `g = conj` of `RingHom.padicPrime_comp_ringEquiv` and
`RingHom.finiteAdeleRingExtension_comp_ringEquiv`, which hold for any field isomorphism `g`.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField NumberField.IsCMField

namespace RingHom

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {F : Type*} [NormedDivisionRing F]
  (σ : E →+* F) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]

/-- **The prime of the conjugate embedding.** For a CM field `E`, the prime of `σ ∘ conj` is the
conjugate of the prime of `σ`: `v_{σ ∘ conj} = conj v_σ`. -/
@[simp]
theorem padicPrime_comp_complexConj :
    (σ.comp (complexConj E : E →+* E)).padicPrime p = (σ.padicPrime p).conjPlace := by
  rw [← AlgEquiv.toRingEquiv_toRingHom, padicPrime_comp_ringEquiv, Equiv.symm_apply_eq,
    HeightOneSpectrum.coe_equivOfRingEquiv_complexConj, conjPlace_conjPlace]

/-- **The prime of the conjugate complex embedding.** For a CM field `E`, a complex embedding `τ`
and an embedding `ι` of `ℂ` into a normed division ring over `ℚ_[p]`, the prime of
`ι ∘ conj ∘ τ` is the conjugate of the prime of `ι ∘ τ`. -/
@[simp]
theorem padicPrime_comp_star (ι : ℂ →+* F) (τ : E →+* ℂ) :
    (ι.comp (star τ)).padicPrime p = ((ι.comp τ).padicPrime p).conjPlace := by
  rw [← padicPrime_comp_complexConj, RingHom.comp_assoc]
  -- on a CM field, `conj ∘ τ = τ ∘ conj`
  exact congrArg (fun τ' ↦ (ι.comp τ').padicPrime p) (isConj_complexConj E τ)

/-- **The adelic extension of the conjugate embedding.** For a CM field `E`, the extension of
`σ ∘ conj` to the finite adeles is the extension of `σ` precomposed with the conjugation of finite
adeles: `(σ ∘ conj)_𝔸 a = σ_𝔸 (conj a)`. -/
theorem finiteAdeleRingExtension_comp_complexConj_apply (a : FiniteAdeleRing (𝓞 E) E) :
    (σ.comp (complexConj E : E →+* E)).finiteAdeleRingExtension p a =
      σ.finiteAdeleRingExtension p (star a) := by
  rw [← AlgEquiv.toRingEquiv_toRingHom, finiteAdeleRingExtension_comp_ringEquiv,
    RingHom.comp_apply, RingHom.coe_coe, ← finiteAdeleConj_def, finiteAdeleConj_apply]

end RingHom
