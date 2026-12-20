/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Pointwise

/-!
# Evaluating the pointwise action of functions on finitely supported functions

Mathlib's `Finsupp.pointwiseScalar` lets functions `α → β` act pointwise on `α →₀ γ`,
`(f • g) a = f a • g a`. It is a definition, not an instance (it would form a diamond with
`SMul (α → β) (α →₀ (α → β))`), so a proof that uses it installs it locally. This file records its
evaluation rule, so that such proofs need not rely on unfolding it.

## Main results

* `Finsupp.pointwiseScalar_smul_apply`: `(f • g) a = f a • g a` for the action
  `Finsupp.pointwiseScalar`.
-/

public section

namespace Finsupp

variable {α β γ : Type*} [Zero γ] [SMulZeroClass β γ]

/-- Evaluation of the pointwise action `Finsupp.pointwiseScalar` of functions `α → β` on
`α →₀ γ`: `(f • g) a = f a • g a`. -/
@[simp]
theorem pointwiseScalar_smul_apply (f : α → β) (g : α →₀ γ) (a : α) :
    (letI : SMul (α → β) (α →₀ γ) := pointwiseScalar; f • g) a = f a • g a :=
  (rfl)

end Finsupp
