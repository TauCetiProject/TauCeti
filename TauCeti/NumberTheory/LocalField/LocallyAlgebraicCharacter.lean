/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.AdditiveCharacter
public import TauCeti.Topology.Algebra.Group.LocallyAlgebraicCharacter

/-!
# Locally algebraic first-order deformations of characters of a `p`-adic field

Let `K` be a nonarchimedean local field, `E` a coefficient algebra receiving the `F`-algebra maps
`σ : K → E`, and `A` a commutative `E`-algebra. The first-order deformation of a locally
algebraic character `δ : Kˣ →* Aˣ` (`TauCeti.IsLocallyAlgebraicCharacter`) along the valuation
`v_K`, the unramified direction, is again locally algebraic
(`TauCeti.isLocallyAlgebraicCharacter_dualNumberDeformation_valuationAddHom`).

Now let `K` be a finite extension of `ℚ_p`. The locally algebraic first-order deformations of a
locally algebraic character `δ : Kˣ →* Aˣ` are parametrized by the smooth additive characters
`Hom_sm(Kˣ, A)` (`TauCeti.locallyAlgebraicDualNumberDeformationEquiv`), and, for a topological ring
`A`, the continuous ones of a continuous character by `Hom(Kˣ, A)`
(`MonoidHom.continuousDualNumberDeformationEquiv`). For a Hausdorff topological field `E` with
continuous `ℚ_p`-scalar multiplication and `A = E` these spaces have dimensions `1` and
`1 + [K : ℚ_p]` (`TauCeti.finrank_locallyConstantAddHom_units`,
`TauCeti.finrank_continuousAddHom_units`). For any nontrivial `A` that is a `ℚ_p`-vector space with
continuous `ℚ_p`-scalar multiplication, some continuous direction `ψ` is not locally constant
(`TauCeti.exists_continuous_not_isLocallyConstant_units`), so every character `δ : Kˣ →* Aˣ` has a
continuous direction `ψ` along which `δ (1 + ε ψ)` is not locally algebraic
(`MonoidHom.exists_continuous_not_isLocallyAlgebraicCharacter_dualNumberDeformation`); for
continuous `δ` and a topological ring `A` this is a continuous first-order deformation that is not
locally algebraic.

## Main results

* `TauCeti.isLocallyAlgebraicCharacter_dualNumberDeformation_valuationAddHom`: the deformation of
  a locally algebraic character along the valuation is locally algebraic.
* `MonoidHom.exists_continuous_not_isLocallyAlgebraicCharacter_dualNumberDeformation`: over a
  finite extension of `ℚ_p`, every character has a continuous direction along which its
  deformation is not locally algebraic.

## References

* Y. Ding, *p-adic Hodge parameters in the crystabelline representations of `GL_n`*,
  Publ. Math. IHÉS 142 (2025), §2.1 and §3.2.2.
-/

public section

noncomputable section

namespace TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

/-- The first-order deformation of a locally algebraic character along the valuation `v_K`, the
unramified direction, is locally algebraic. -/
theorem isLocallyAlgebraicCharacter_dualNumberDeformation_valuationAddHom {F E A : Type*}
    [CommSemiring F] [CommSemiring E] [Algebra F K] [Algebra F E] [Fintype (K →ₐ[F] E)]
    [CommRing A] [Algebra E A] {δ : Kˣ →* Aˣ} (hδ : IsLocallyAlgebraicCharacter F E δ) :
    IsLocallyAlgebraicCharacter F E (δ.dualNumberDeformation (valuationAddHom K A)) :=
  isLocallyAlgebraicCharacter_dualNumberDeformation_iff.2
    ⟨hδ, mem_locallyConstantAddHom.1 (valuationAddHom_mem_locallyConstantAddHom K A)⟩

end TauCeti

namespace MonoidHom

open TauCeti

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {p : ℕ} [Fact p.Prime] [FinitePadicExtension K p]
  {E : Type*} [CommSemiring E] [Algebra ℚ_[p] E] [Fintype (K →ₐ[ℚ_[p]] E)]
  {A : Type*} [CommRing A] [Nontrivial A] [Algebra E A] [Module ℚ_[p] A] [TopologicalSpace A]
  [ContinuousSMul ℚ_[p] A]

variable (E) in
/-- **Not every continuous first-order deformation is locally algebraic.** Over a finite extension
`K` of `ℚ_p`, every character `δ : Kˣ →* Aˣ` has a continuous direction `ψ` (one that is not
smooth, such as a branch of `σ ∘ log`) along which `δ (1 + ε ψ)` is not locally algebraic; for
continuous `δ` and a topological ring `A` (continuous multiplication on `A`), this is a continuous
first-order deformation of `δ` that is not locally algebraic. -/
theorem exists_continuous_not_isLocallyAlgebraicCharacter_dualNumberDeformation (δ : Kˣ →* Aˣ) :
    ∃ ψ : Additive Kˣ →+ A, Continuous ψ ∧
      ¬IsLocallyAlgebraicCharacter ℚ_[p] E (δ.dualNumberDeformation ψ) := by
  obtain ⟨ψ, hψ, hψ'⟩ := exists_continuous_not_isLocallyConstant_units p K A
  exact ⟨ψ, hψ, fun h ↦ hψ' (isLocallyAlgebraicCharacter_dualNumberDeformation_iff.1 h).2⟩

end MonoidHom
