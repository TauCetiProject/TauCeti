/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Embedding
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.Weight

/-!
# Kashiwara's lowering generators on weight vectors

The automorphism `Fᵢ ↦ fᵢ = Fᵢ Kᵢ` of the quantized enveloping algebra `U` multiplies `x⁻`, for `x`
of degree `ν` in the half algebra, by a power of `q` and a torus element. So on a weight vector of a
`U`-module, `x⁻` and its image under the automorphism differ by a power of `q`.

## Main results

* `TauCeti.QuantizedEnvelopingAlgebra.kashiwaraEquiv_negativeHalf_smul`: the exponent is
  `c(ν) + ⟨μ, κ_ν⟩` on vectors of weight `μ`.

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

end TauCeti.QuantizedEnvelopingAlgebra
