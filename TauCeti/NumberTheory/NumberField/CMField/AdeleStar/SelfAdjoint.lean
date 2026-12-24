/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic

import TauCeti.Algebra.Star.SelfAdjoint
import TauCeti.NumberTheory.NumberField.CMField.Basic

/-!
# Self-adjoint scaling of finite adeles of a CM field

For a CM field `E`, if a finite adele `w` satisfies `w = algebraMap E (FiniteAdeleRing (𝓞 E) E) x
* star w` for some field scalar `x : E`, then multiplying `w` by the principal finite idele of a
suitable unit `y : Eˣ` produces a self-adjoint finite adele
(`TauCeti.NumberField.IsCMField.exists_isSelfAdjoint_unitEmbedding_mul`). This reduces scalar-
twisted conjugation relations on finite adeles (as arise when applying the idele Hasse principle to
norms of finite ideles) to self-adjoint elements, via the general star-module lemma
`TauCeti.exists_isSelfAdjoint_unit_smul` and nontriviality of CM-field complex conjugation
(`TauCeti.NumberField.IsCMField.exists_star_ne_self`).

The inverse of a purely imaginary `ϖ ∈ E` is a skew-adjoint finite adele
(`TauCeti.NumberField.IsCMField.star_algebraMap_inv_of_star_eq_neg`).

## Main results

* `TauCeti.NumberField.IsCMField.exists_isSelfAdjoint_unitEmbedding_mul`: if `w : 𝔸ᶠ[E]` satisfies
  `w = algebraMap E _ x * star w`, then `y * w` is self-adjoint for some `y : Eˣ`.
* `TauCeti.NumberField.IsCMField.star_algebraMap_inv_of_star_eq_neg`: if `star ϖ = -ϖ`, then the
  image of `ϖ⁻¹` in `𝔸ᶠ[E]` is skew-adjoint.

## Provenance

* Adapted from `New.exists_isSelfAdjoint_principalIdele_mul` in
  `src/Lib/GaloisRep/BaseChange/GlobalRoot.lean` of grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), factored through
  the general star-module lemma `TauCeti.exists_isSelfAdjoint_unit_smul`.
-/

public section

open IsDedekindDomain NumberField

namespace TauCeti.NumberField.IsCMField

/-- If a finite adele `w` of a CM field `E` satisfies
`w = algebraMap E (FiniteAdeleRing (𝓞 E) E) x * star w` for some `x : E`, then multiplying `w` by
the principal finite idele of some `y : Eˣ` yields a self-adjoint finite adele. -/
theorem exists_isSelfAdjoint_unitEmbedding_mul {E : Type*} [Field E] [NumberField E]
    [IsCMField E] {x : E} {w : FiniteAdeleRing (𝓞 E) E}
    (hw : w = algebraMap E (FiniteAdeleRing (𝓞 E) E) x * star w) :
    ∃ y : Eˣ, IsSelfAdjoint ((FiniteAdeleRing.unitEmbedding (𝓞 E) E y :
      FiniteAdeleRing (𝓞 E) E) * w) := by
  have hw' : w = x • star w := by rwa [Algebra.smul_def]
  obtain ⟨y, hy⟩ := TauCeti.exists_isSelfAdjoint_unit_smul (exists_star_ne_self E) hw'
  refine ⟨y, ?_⟩
  rwa [FiniteAdeleRing.unitEmbedding_apply, ← Algebra.smul_def]

/-- The inverse of a purely imaginary `ϖ ∈ E` is skew-adjoint in the finite adeles. -/
theorem star_algebraMap_inv_of_star_eq_neg {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {ϖ : E} (hϖ : star ϖ = -ϖ) :
    star (algebraMap E (FiniteAdeleRing (𝓞 E) E) ϖ⁻¹) =
      -algebraMap E (FiniteAdeleRing (𝓞 E) E) ϖ⁻¹ :=
  skewAdjoint.mem_iff.1 <| TauCeti.algebraMap_mem_skewAdjoint <| skewAdjoint.mem_iff.2 <| by
    rw [star_inv₀, hϖ, inv_neg]

end TauCeti.NumberField.IsCMField
