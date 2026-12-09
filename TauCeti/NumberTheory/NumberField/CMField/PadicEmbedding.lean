/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.CMField.FinitePlace
public import TauCeti.NumberTheory.NumberField.Global.Adeles.PadicEmbedding

/-!
# `p`-adic embeddings of a CM field and complex conjugation

Let `E` be a CM field with complex conjugation `conj`, `p` a prime and `σ : E →+* F` an embedding
into a normed division ring over `ℚ_[p]`. Precomposing `σ` with `conj` conjugates everything that
`σ` induces at its prime: the prime of `σ ∘ conj` is the conjugate place of the prime `v_σ` of `σ`,
and the extension of `σ ∘ conj` to the finite adeles is the extension of `σ` precomposed with the
conjugation of finite adeles.

## Main results

* `RingHom.padicPrime_comp_complexConj`: `v_{σ ∘ conj} = conj v_σ`.
* `RingHom.finiteAdeleRingExtension_comp_complexConj_star`: `(σ ∘ conj)_𝔸 (conj a) = σ_𝔸 a` for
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
theorem padicPrime_comp_complexConj :
    (σ.comp (complexConj E : E →+* E)).padicPrime p = (σ.padicPrime p).conjPlace := by
  rw [show (complexConj E : E →+* E) = ((complexConj E).toRingEquiv : E →+* E) from rfl,
    padicPrime_comp_ringEquiv]
  refine HeightOneSpectrum.ext (Ideal.ext fun x ↦ ?_)
  rw [asIdeal_equivOfRingEquiv_symm, Ideal.mem_comap, mem_asIdeal_conjPlace_iff]
  -- Both sides are `conj x ∈ v_σ`: `mapRingEquiv conj` and `ringOfIntegersComplexConj E` both
  -- restrict `complexConj E` to `𝓞 E`.
  exact Iff.rfl

/-- **The adelic extension of the conjugate embedding.** For a CM field `E`, the extension of
`σ ∘ conj` to the finite adeles, applied to the conjugate of a finite adele `a`, is the extension
of `σ` applied to `a`. -/
theorem finiteAdeleRingExtension_comp_complexConj_star (a : FiniteAdeleRing (𝓞 E) E) :
    (σ.comp (complexConj E : E →+* E)).finiteAdeleRingExtension p (star a) =
      σ.finiteAdeleRingExtension p a := by
  rw [show (complexConj E : E →+* E) = ((complexConj E).toRingEquiv : E →+* E) from rfl,
    finiteAdeleRingExtension_comp_ringEquiv, RingHom.comp_apply, RingHom.coe_coe,
    ← finiteAdeleConj_def, finiteAdeleConj_apply, star_star]

end RingHom
