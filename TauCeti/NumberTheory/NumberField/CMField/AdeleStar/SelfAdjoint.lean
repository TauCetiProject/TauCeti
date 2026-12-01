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

In the idele Hasse principle for CM fields, a finite-idele norm `w : 𝔸ᶠ[E]` frequently differs from
its complex conjugate `star w` by a scalar `x ∈ E`, i.e. `w = algebraMap E 𝔸ᶠ[E] x * star w`. To
pass to self-adjoint ideles (which factor as a principal idele times `v * star v`), this file shows
that multiplying `w` by the principal finite idele of a suitable unit `y ∈ Eˣ` makes `y * w`
self-adjoint (`TauCeti.NumberField.IsCMField.exists_isSelfAdjoint_unitEmbedding_mul`), deduced from
the general star-module lemma `TauCeti.exists_isSelfAdjoint_unit_smul` and nontriviality of complex
conjugation (`TauCeti.NumberField.IsCMField.exists_star_ne_self`).

## Main results

* `TauCeti.NumberField.IsCMField.exists_isSelfAdjoint_unitEmbedding_mul`: if `w : 𝔸ᶠ[E]` satisfies
  `w = algebraMap E _ x * star w`, then `y * w` is self-adjoint for some `y : Eˣ`.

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

end TauCeti.NumberField.IsCMField
