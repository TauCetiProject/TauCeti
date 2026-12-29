/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Embedding
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight

import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.GradedAction

/-!
# Kashiwara's lowering generators on weight vectors

The automorphism `Fᵢ ↦ fᵢ = Fᵢ Kᵢ` of the quantized enveloping algebra `U` multiplies `x⁻`, for `x`
of degree `ν` in the half algebra, by a power of `q` and a torus element. So on a weight vector of a
`U`-module, `x⁻` and its image under the automorphism differ by a power of `q`. The same holds for
Kashiwara's embedding `κ`, `θᵢ ↦ fᵢ`, of the half algebra of the bicharacter `q^(-(αᵢ, αⱼ))`, which
therefore maps homogeneous elements of degree `ν` to operators lowering weights by `ν`.

## Main definitions

* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEmbeddingSMul`: the linear map `P ↦ κ(P) m`; for the
  highest vector `m = u_λ` of `V(λ)` this is Kashiwara's map `π_λ : f → V(λ)`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv_negativeHalf_smul`: the exponent is
  `c(ν) + ⟨μ, κ_ν⟩` on vectors of weight `μ`.
* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEmbedding_smul_of_mem_halfGradedPiece`: the same
  comparison between `κ(x)` and `x⁻`.
* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEmbedding_smul_mem_weightSpace`: `κ(x)` maps `M_μ`
  into `M_(μ - ν)` for `x` of degree `ν`.

## References

* M. Kashiwara, *Global crystal bases of quantum groups*, Duke Math. J. 69 (1993), 455–485.
-/

public section

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K M : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  (D : CartanDatum ι X Y) {q : K} [AddCommGroup M] [Module K M]
  [Module (QuantizedEnvelopingAlgebra D q) M] [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

/-- For `x` of degree `ν`, let `y` be the image of `x⁻` under the automorphism `Fᵢ ↦ fᵢ = Fᵢ Kᵢ`.
Then `y m = q^(c(ν) + ⟨μ, κ_ν⟩) x⁻ m` for every vector `m` of weight `μ`, where
`c(ν) = Σ νᵢ dᵢ - (ν, ν) / 2` and `κ_ν = Σ νᵢ dᵢ hᵢ`. -/
theorem kashiwaraEquiv_negativeHalf_smul (hq : q ≠ 0) {mu : X} {m : M}
    (hm : m ∈ weightSpace D q M mu) {ν : ι →₀ ℕ}
    {x : Half (cartanBraiding D q) (cartanBraiding_symm D q)}
    (hx : x ∈ halfGradedPiece _ (cartanBraiding_symm D q) ν) :
    kashiwaraEquiv D q (negativeHalf D q x) • m =
      q ^ (D.kashiwaraExponent ν + D.pairing mu (D.degreeTorus ν)) • negativeHalf D q x • m := by
  rw [kashiwaraEquiv_negativeHalf_of_mem_halfGradedPiece D hx, smul_assoc, mul_smul,
    mem_weightSpace.1 hm, smul_comm (negativeHalf D q x) (_ : K), smul_smul, zpow_add₀ hq]

/-- The linear map `P ↦ κ(P) m` from Kashiwara's half algebra, the half algebra of the bicharacter
`q^(-(αᵢ, αⱼ))`, to a `U`-module, where `κ` is Kashiwara's embedding. For the highest vector of
`V(λ)` this is Kashiwara's map `π_λ`. -/
noncomputable def kashiwaraEmbeddingSMul (hq : q ≠ 0) (m : M) :
    Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹) →ₗ[K] M :=
  ((LinearMap.toSpanSingleton (QuantizedEnvelopingAlgebra D q) M m).restrictScalars K) ∘ₗ
    (kashiwaraEmbedding D hq).toLinearMap

@[simp]
theorem kashiwaraEmbeddingSMul_apply (hq : q ≠ 0) (m : M)
    (x : Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)) :
    kashiwaraEmbeddingSMul D hq m x = kashiwaraEmbedding D hq x • m := (rfl)

/-- For `x` of degree `ν` in Kashiwara's half algebra, the half algebra of the bicharacter
`q^(-(αᵢ, αⱼ))`, Kashiwara's embedding satisfies `κ(x) m = q^(c(ν) + ⟨μ, κ_ν⟩) x⁻ m` for every
vector `m` of weight `μ`, where `x ↦ x⁻` is the map `θᵢ ↦ Fᵢ` (`negativeHalfInv`),
`c(ν) = Σ νᵢ dᵢ - (ν, ν) / 2` and `κ_ν = Σ νᵢ dᵢ hᵢ`. -/
theorem kashiwaraEmbedding_smul_of_mem_halfGradedPiece (hq : q ≠ 0) {mu : X} {m : M}
    (hm : m ∈ weightSpace D q M mu) {ν : ι →₀ ℕ}
    {x : Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)}
    (hx : x ∈ halfGradedPiece _ (cartanBraiding_symm D q⁻¹) ν) :
    kashiwaraEmbedding D hq x • m =
      q ^ (D.kashiwaraExponent ν + D.pairing mu (D.degreeTorus ν)) •
        negativeHalfInv D hq x • m := by
  rw [← kashiwaraEquiv_negativeHalfInv, negativeHalfInv_apply,
    kashiwaraEquiv_negativeHalf_smul D hq hm (halfEquivInv_symm_mem_halfGradedPiece _ _ _ hx)]

/-- For `x` of degree `ν` in Kashiwara's half algebra, `κ(x)` maps `M_μ` into `M_(μ - ν)`. -/
theorem kashiwaraEmbedding_smul_mem_weightSpace (hq : q ≠ 0) {mu nu : X} {m : M}
    (hm : m ∈ weightSpace D q M mu) {ν : ι →₀ ℕ}
    {x : Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)}
    (hx : x ∈ halfGradedPiece _ (cartanBraiding_symm D q⁻¹) ν) (h : nu + D.degreeWeight ν = mu) :
    kashiwaraEmbedding D hq x • m ∈ weightSpace D q M nu := by
  rw [kashiwaraEmbedding_smul_of_mem_halfGradedPiece D hq hm hx, negativeHalfInv_apply]
  exact Submodule.smul_mem _ _ (negativeHalf_smul_mem_weightSpace hm
    (halfEquivInv_symm_mem_halfGradedPiece _ _ _ hx) h)

end TauCeti.QuantizedEnvelopingAlgebra
