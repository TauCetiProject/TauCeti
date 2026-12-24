/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Basic identities for linear isometric equivalences

Mathlib's `LinearIsometryEquiv` API has no simp lemma for the inverse of the identity, although the
corresponding lemmas exist for linear and continuous linear equivalences, and no lemma saying that
forgetting a linear isometric equivalence to a continuous linear equivalence and then to a linear
equivalence gives its underlying linear equivalence. This file supplies both.

## Main results

* `LinearIsometryEquiv.refl_symm`: the inverse of the identity is the identity.
* `LinearIsometryEquiv.toContinuousLinearEquiv_toLinearEquiv`: the linear equivalence underlying
  `e` as a continuous linear equivalence is `e.toLinearEquiv`.
-/

public section

namespace LinearIsometryEquiv

section Refl

variable {R E : Type*} [Semiring R] [SeminormedAddCommGroup E] [Module R E]

/-- The inverse of the identity linear isometric equivalence is the identity. -/
@[simp]
theorem refl_symm : (LinearIsometryEquiv.refl R E).symm = .refl R E := by
  ext x
  rw [symm_apply_eq]
  simp

end Refl

section Forget

variable {R R₂ E E₂ : Type*} [Semiring R] [Semiring R₂] {σ₁₂ : R →+* R₂} {σ₂₁ : R₂ →+* R}
  [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂] [SeminormedAddCommGroup E]
  [SeminormedAddCommGroup E₂] [Module R E] [Module R₂ E₂]

/-- The linear equivalence underlying a linear isometric equivalence `e`, viewed as a continuous
linear equivalence, is the linear equivalence underlying `e`. -/
@[simp]
theorem toContinuousLinearEquiv_toLinearEquiv (e : E ≃ₛₗᵢ[σ₁₂] E₂) :
    (e.toContinuousLinearEquiv : E ≃ₛₗ[σ₁₂] E₂) = e.toLinearEquiv :=
  rfl

end Forget

end LinearIsometryEquiv
