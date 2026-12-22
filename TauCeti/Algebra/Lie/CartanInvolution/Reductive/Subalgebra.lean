/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.CartanInvolution.Basic
import TauCeti.Algebra.Lie.Reductive.AdjointClosed
import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Subalgebras stable under a Cartan involution are reductive

Let `θ` be a Cartan involution of a Lie algebra `𝔤₀`. The twisted Killing form
`B_θ(x, y) = -B(x, θ y)` is positive definite, and the adjoint of `ad z` for it is `ad (-θ z)`. So
on a `θ`-stable subalgebra `𝔰` the restriction of `B_θ` is a positive definite form for which the
adjoint of every inner derivation is inner, and `𝔰` is reductive
(`LieEquiv.IsCartanInvolution.hasCentralRadical_of_forall_apply_mem`). By the structure theorem for
reductive Lie algebras, `𝔰 = 𝔷(𝔰) ⊕ [𝔰, 𝔰]` with `[𝔰, 𝔰]` semisimple
(`TauCeti.LieAlgebra.isCompl_center_derivedSeries`).

## References

* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Chapter VII, §2.
-/

public section

open LieAlgebra

namespace LieEquiv.IsCartanInvolution

variable {K L : Type*} [Field K] [LinearOrder K] [LieRing L] [LieAlgebra K L] {θ : L ≃ₗ⁅K⁆ L}

/-- **A subalgebra stable under a Cartan involution is reductive**: its radical is its centre. -/
theorem hasCentralRadical_of_forall_apply_mem (hθ : θ.IsCartanInvolution) {𝔰 : LieSubalgebra K L}
    (h𝔰 : ∀ x ∈ 𝔰, θ x ∈ 𝔰) : HasCentralRadical K 𝔰 := by
  have := hθ.finiteDimensional
  refine LinearMap.BilinForm.hasCentralRadical_of_adjointClosed
    (θ.twistedKillingForm.compl₁₂ 𝔰.incl.toLinearMap 𝔰.incl.toLinearMap)
    (LinearMap.BilinForm.IsRefl.compl₁₂ hθ.isSymm_twistedKillingForm.isRefl _)
    (LinearMap.BilinForm.anisotropic_toQuadraticMap_compl₁₂ _
      hθ.posDef_twistedKillingForm.anisotropic _ Subtype.val_injective)
    fun x ↦ ⟨-⟨θ x, h𝔰 x x.property⟩, fun y z ↦ ?_⟩
  have h := θ.twistedKillingForm_lie_apply hθ.involutive (-θ x) y z
  rw [map_neg, hθ.involutive, neg_neg] at h
  simpa using h

end LieEquiv.IsCartanInvolution
