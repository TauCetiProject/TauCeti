/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import TauCeti.Algebra.Module.Submodule.Map

/-!
# Basic identities for linear isometric equivalences

Mathlib's `LinearIsometryEquiv` API has no simp lemma for the inverse of the identity, although the
corresponding lemmas exist for linear and continuous linear equivalences, and no lemma saying that
forgetting a linear isometric equivalence to a continuous linear equivalence and then to a linear
equivalence gives its underlying linear equivalence. This file supplies both, together with the
restriction of a semilinear isometric equivalence to invariant submodules
(`LinearIsometryEquiv.restrictSubmoduleIsometry`).

## Main results

* `LinearIsometryEquiv.refl_symm`: the inverse of the identity is the identity.
* `LinearIsometryEquiv.toContinuousLinearEquiv_toLinearEquiv`: the linear equivalence underlying
  `e` as a continuous linear equivalence is `e.toLinearEquiv`.
* `LinearIsometryEquiv.restrictSubmoduleIsometry`: restriction of a semilinear isometric
  equivalence to invariant submodules, with coercion lemmas
  `LinearIsometryEquiv.coe_restrictSubmoduleIsometry_apply` and
  `LinearIsometryEquiv.coe_restrictSubmoduleIsometry_symm_apply`.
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
  {S₁ : Submodule R₁ V₁} {S₂ : Submodule R₂ V₂}

/-- Restrict a semilinear isometric equivalence to invariant submodules. -/
def restrictSubmoduleIsometry (U : V₁ ≃ₛₗᵢ[σ₁₂] V₂)
    (h1 : ∀ v : S₁, U (v : V₁) ∈ S₂) (h2 : ∀ v : S₂, U.symm (v : V₂) ∈ S₁) :
    S₁ ≃ₛₗᵢ[σ₁₂] S₂ :=
  { U.toLinearEquiv.ofSubmodules S₁ S₂
      ((Submodule.map_equiv_eq_iff_mapsTo U.toLinearEquiv S₁ S₂).2
        ⟨fun v hv ↦ h1 ⟨v, hv⟩, fun v hv ↦ h2 ⟨v, hv⟩⟩) with
    norm_map' := fun v ↦ U.norm_map (v : V₁) }

/-- Applying `LinearIsometryEquiv.restrictSubmoduleIsometry` agrees with `U` on underlying
vectors. -/
@[simp]
theorem coe_restrictSubmoduleIsometry_apply (U : V₁ ≃ₛₗᵢ[σ₁₂] V₂)
    (h1 : ∀ v : S₁, U (v : V₁) ∈ S₂) (h2 : ∀ v : S₂, U.symm (v : V₂) ∈ S₁) (v : S₁) :
    ((U.restrictSubmoduleIsometry h1 h2 v : S₂) : V₂) = U (v : V₁) := by
  rw [← coe_toLinearEquiv]
  simp only [restrictSubmoduleIsometry, LinearEquiv.ofSubmodules_apply, coe_toLinearEquiv]

/-- Applying the inverse of `LinearIsometryEquiv.restrictSubmoduleIsometry` agrees with `U.symm`
on underlying vectors. -/
@[simp]
theorem coe_restrictSubmoduleIsometry_symm_apply (U : V₁ ≃ₛₗᵢ[σ₁₂] V₂)
    (h1 : ∀ v : S₁, U (v : V₁) ∈ S₂) (h2 : ∀ v : S₂, U.symm (v : V₂) ∈ S₁) (v : S₂) :
    (((U.restrictSubmoduleIsometry h1 h2).symm v : S₁) : V₁) = U.symm (v : V₂) := by
  have hsymm : (U.restrictSubmoduleIsometry h1 h2).symm.toLinearEquiv =
      (U.restrictSubmoduleIsometry h1 h2).toLinearEquiv.symm := rfl
  rw [← coe_toLinearEquiv, hsymm]
  simp only [restrictSubmoduleIsometry, LinearEquiv.ofSubmodules_symm_apply]
  rfl

end RestrictSubmodule

end LinearIsometryEquiv
