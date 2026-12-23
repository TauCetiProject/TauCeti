/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.PadicEmbedding
public import TauCeti.NumberTheory.NumberField.CMType.PrescribedCounts

/-!
# CM types with prescribed counts at the places over `p`

Let `E` be a CM field, `p` a prime and `ι : ℂ →+* F` a ring homomorphism into a normed division
ring over `ℚ_[p]`. Each complex embedding `φ` of `E` then induces the finite place of `ι ∘ φ`.
This file determines the numbers of embeddings of a CM type at these places. It is used to
construct CM types whose `p`-adic distribution is prescribed.

## Main results

* `TauCeti.CMType.exists_ncard_inter_setOf_padicPrime_eq_iff`: a CM type with `n v` embeddings at
  each finite place `v` exists exactly when `n v + n v.conjPlace` is the number of embeddings at
  `v`.

## References

* J. Tate, *Classes d'isogénie des variétés abéliennes sur un corps fini (d'après T. Honda)*,
  Séminaire Bourbaki 352 (1968/69), §3 Lemma 2, pp. 100–101, and §4 after Lemma 5,
  pp. 104–105: the counting law.
* J. S. Milne, *Complex Multiplication*, Definition 1.8, p. 11: CM types.
-/

public section

open IsDedekindDomain NumberField NumberField.IsCMField

namespace TauCeti.CMType

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- **CM types with prescribed counts at the places over `p`.** For a CM field `E` and an
embedding `ι` of `ℂ` into a normed division ring over `ℚ_[p]`, there is a CM type with `n v`
embeddings `φ` such that `ι ∘ φ` induces `v`, for each finite place `v`, exactly when
`n v + n v.conjPlace` is the number of all such embeddings. -/
theorem exists_ncard_inter_setOf_padicPrime_eq_iff {F : Type*} [NormedDivisionRing F]
    (ι : ℂ →+* F) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] F]
    (n : HeightOneSpectrum (𝓞 E) → ℕ) :
    (∃ Φ : CMType E, ∀ v,
        ((Φ : Set (E →+* ℂ)) ∩ {φ | (ι.comp φ).padicPrime p = v}).ncard = n v) ↔
      ∀ v, n v + n v.conjPlace = {φ : E →+* ℂ | (ι.comp φ).padicPrime p = v}.ncard := by
  have hstar (φ : E →+* ℂ) : star φ = φ.comp (complexConj E : E →+* E) :=
    isConj_complexConj E φ
  simp only [← Set.preimage_singleton (fun φ : E →+* ℂ => (ι.comp φ).padicPrime p)]
  refine exists_ncard_inter_preimage_eq_iff (nonempty_iff.1 inferInstance)
    (π := fun φ => (ι.comp φ).padicPrime p)
    (g := HeightOneSpectrum.conjPlace) HeightOneSpectrum.conjPlace_conjPlace (fun φ => ?_) n
  rw [hstar, ← RingHom.comp_assoc, RingHom.padicPrime_comp_complexConj]

end TauCeti.CMType
