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
equivalence gives its underlying linear equivalence. This file supplies both, together with the
restriction of a semilinear isometric equivalence between submodules mapped onto each other
(`LinearIsometryEquiv.ofSubmodules`).

## Main results

* `LinearIsometryEquiv.refl_symm`: the inverse of the identity is the identity.
* `LinearIsometryEquiv.toContinuousLinearEquiv_toLinearEquiv`: the linear equivalence underlying
  `e` as a continuous linear equivalence is `e.toLinearEquiv`.
* `LinearIsometryEquiv.ofSubmodules`: restriction of a semilinear isometric equivalence `U` to an
  isometric equivalence `S₁ ≃ₛₗᵢ[σ₁₂] S₂` between submodules satisfying
  `S₁.map (U.toLinearEquiv : V₁ →ₛₗ[σ₁₂] V₂) = S₂`, with coercion lemmas
  `LinearIsometryEquiv.coe_ofSubmodules_apply` and
  `LinearIsometryEquiv.coe_ofSubmodules_symm_apply`.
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
theorem toContinuousLinearEquiv_toLinearEquiv (e : E ≃ₛₗᵢ[σ₁₂] E₂) :
    (e.toContinuousLinearEquiv : E ≃ₛₗ[σ₁₂] E₂) = e.toLinearEquiv :=
  rfl

end Forget

section RestrictSubmodule

variable {R₁ R₂ V₁ V₂ : Type*} [Ring R₁] [Ring R₂]
  {σ₁₂ : R₁ →+* R₂} {σ₂₁ : R₂ →+* R₁}
  [RingHomInvPair σ₁₂ σ₂₁] [RingHomInvPair σ₂₁ σ₁₂]
  [SeminormedAddCommGroup V₁] [Module R₁ V₁]
  [SeminormedAddCommGroup V₂] [Module R₂ V₂]

/-- Restrict a semilinear isometric equivalence `U : V₁ ≃ₛₗᵢ[σ₁₂] V₂` to an isometric equivalence
`S₁ ≃ₛₗᵢ[σ₁₂] S₂` between submodules with `S₁.map (U.toLinearEquiv : V₁ →ₛₗ[σ₁₂] V₂) = S₂`. -/
def ofSubmodules (U : V₁ ≃ₛₗᵢ[σ₁₂] V₂) (S₁ : Submodule R₁ V₁) (S₂ : Submodule R₂ V₂)
    (h : S₁.map (U.toLinearEquiv : V₁ →ₛₗ[σ₁₂] V₂) = S₂) :
    S₁ ≃ₛₗᵢ[σ₁₂] S₂ :=
  { U.toLinearEquiv.ofSubmodules S₁ S₂ h with
    norm_map' := fun v ↦ U.norm_map (v : V₁) }

/-- Applying `LinearIsometryEquiv.ofSubmodules` agrees with `U` on underlying vectors. -/
@[simp]
theorem coe_ofSubmodules_apply (U : V₁ ≃ₛₗᵢ[σ₁₂] V₂)
    {S₁ : Submodule R₁ V₁} {S₂ : Submodule R₂ V₂}
    (h : S₁.map (U.toLinearEquiv : V₁ →ₛₗ[σ₁₂] V₂) = S₂) (v : S₁) :
    ((U.ofSubmodules S₁ S₂ h v : S₂) : V₂) = U (v : V₁) := by
  rw [← coe_toLinearEquiv]
  simp only [ofSubmodules, LinearEquiv.ofSubmodules_apply, coe_toLinearEquiv]

/-- Applying the inverse of `LinearIsometryEquiv.ofSubmodules` agrees with `U.symm` on underlying
vectors. -/
@[simp]
theorem coe_ofSubmodules_symm_apply (U : V₁ ≃ₛₗᵢ[σ₁₂] V₂)
    {S₁ : Submodule R₁ V₁} {S₂ : Submodule R₂ V₂}
    (h : S₁.map (U.toLinearEquiv : V₁ →ₛₗ[σ₁₂] V₂) = S₂) (v : S₂) :
    (((U.ofSubmodules S₁ S₂ h).symm v : S₁) : V₁) = U.symm (v : V₂) := by
  rw [← coe_toLinearEquiv, toLinearEquiv_symm]
  simp only [ofSubmodules, LinearEquiv.ofSubmodules_symm_apply, coe_symm_toLinearEquiv]

end RestrictSubmodule

end LinearIsometryEquiv
