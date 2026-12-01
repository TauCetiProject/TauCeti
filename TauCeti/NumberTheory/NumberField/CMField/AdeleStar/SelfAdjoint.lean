/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic

import TauCeti.Algebra.Star.SelfAdjoint

/-!
# Self-adjoint scaling of finite adeles of a CM field

On a CM field `E`, complex conjugation is nontrivial (`NumberField.IsCMField.exists_star_ne_self`),
so applying `TauCeti.exists_unit_smul_isSelfAdjoint` to the `E`-star-module `𝔸ᶠ[E]` shows that
any finite adele `w : 𝔸ᶠ[E]` satisfying `w = algebraMap E 𝔸ᶠ[E] x * star w` for some `x : E`
becomes self-adjoint after multiplication by a principal finite idele `y ∈ Eˣ`
(`NumberField.IsCMField.exists_isSelfAdjoint_unitEmbedding_mul`).

## Main results

* `NumberField.IsCMField.exists_star_ne_self`: complex conjugation on a CM field `E` is not the
  identity.
* `NumberField.IsCMField.exists_isSelfAdjoint_unitEmbedding_mul`: if `w : 𝔸ᶠ[E]` satisfies
  `w = algebraMap E 𝔸ᶠ[E] x * star w`, then `y * w` is self-adjoint for some `y : Eˣ`.

## Provenance

* Adapted from `New.exists_isSelfAdjoint_principalIdele_mul` in
  `src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), factored through
  the general star-module lemma `TauCeti.exists_unit_smul_isSelfAdjoint`.
-/

public section

open IsDedekindDomain NumberField

namespace NumberField.IsCMField

/-- Complex conjugation on a CM field is not the identity. -/
theorem exists_star_ne_self (E : Type*) [Field E] [CharZero E] [Algebra.IsIntegral ℚ E]
    [IsCMField E] : ∃ z : E, star z ≠ z := by
  by_contra! h
  exact complexConj_ne_one E (AlgEquiv.ext fun z ↦ (star_eq_complexConj z).symm.trans (h z))

/-- If a finite adele `w` of a CM field `E` satisfies
`w = algebraMap E (FiniteAdeleRing (𝓞 E) E) x * star w` for some `x : E`, then multiplying `w` by
the principal finite idele of some `y : Eˣ` yields a self-adjoint finite adele. -/
theorem exists_isSelfAdjoint_unitEmbedding_mul {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {x : E} {w : FiniteAdeleRing (𝓞 E) E}
    (hw : w = algebraMap E (FiniteAdeleRing (𝓞 E) E) x * star w) :
    ∃ y : Eˣ, IsSelfAdjoint ((FiniteAdeleRing.unitEmbedding (𝓞 E) E y :
      FiniteAdeleRing (𝓞 E) E) * w) := by
  have hw' : w = x • star w := by rwa [Algebra.smul_def]
  obtain ⟨y, hy⟩ := TauCeti.exists_unit_smul_isSelfAdjoint (exists_star_ne_self E) hw'
  refine ⟨y, ?_⟩
  rwa [FiniteAdeleRing.unitEmbedding_apply, ← Algebra.smul_def]

end NumberField.IsCMField
