/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Entropy.DataProcessing
import TauCeti.Analysis.Matrix.Entropy.Isometry
import TauCeti.Analysis.Matrix.PosSemidef.PartialTrace
import TauCeti.LinearAlgebra.Matrix.Trace.Stinespring

/-!
# Quantum mutual information

For a positive semidefinite matrix `ρ` on a bipartite system indexed by `m × n`, with partial traces
`ρ_A = Tr₂ ρ` and `ρ_B = Tr₁ ρ`, the *mutual information* is `S(ρ_A) + S(ρ_B) - S(ρ)`. It equals the
relative entropy `D(ρ ‖ ρ_A ⊗ ρ_B)`, which is always finite, and it does not increase when a quantum
channel acts on the second factor. No normalization of the trace is assumed; `ρ_A` and `ρ_B` may be
singular.

## Main results

* `Matrix.PosSemidef.relativeEntropy_kronecker_partialTrace`:
  `D(ρ ‖ ρ_A ⊗ ρ_B) = S(ρ_A) + S(ρ_B) - S(ρ)`.
* `Matrix.PosSemidef.mutualInformation_kraus_le`: the mutual information does not increase under a
  channel on the second factor, given by Kraus matrices `K j` with `∑ j, (K j)ᴴ * K j = 1`.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  equation (5.110) (p. 270) and Corollary 5.37 (p. 282).
-/

public section

open scoped ComplexOrder Kronecker

namespace Matrix

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- **The mutual information as a relative entropy.** For a positive semidefinite `ρ` on a bipartite
system, `D(ρ ‖ ρ_A ⊗ ρ_B) = S(ρ_A) + S(ρ_B) - S(ρ)`, where `ρ_A = Tr₂ ρ` and `ρ_B = Tr₁ ρ`. -/
theorem PosSemidef.relativeEntropy_kronecker_partialTrace {ρ : Matrix (m × n) (m × n) 𝕜}
    (hρ : ρ.PosSemidef) :
    relativeEntropy ρ (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) =
      ((ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy -
        ρ.vonNeumannEntropy : ℝ) : EReal) := by
  rw [hρ.partialTraceRight.1.relativeEntropy_kronecker_of_ker_le hρ.partialTraceLeft.1
      hρ.ker_mulVecLin_partialTraceRight_kronecker_partialTraceLeft_le,
    hρ.partialTraceRight.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hρ.partialTraceLeft.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, EReal.coe_eq_coe_iff]
  ring

/-- **Monotonicity of the mutual information.** For a positive semidefinite complex `ρ` on a
bipartite system and matrices `K j` with `∑ j, (K j)ᴴ * K j = 1`, the channel
`ρ ↦ ρ' = ∑ j, (1 ⊗ K j) * ρ * (1 ⊗ K j)ᴴ` on the second factor does not increase
`S(ρ_A) + S(ρ_B) - S(ρ)`. -/
theorem PosSemidef.mutualInformation_kraus_le {l J : Type*} [Fintype l] [DecidableEq l] [Fintype J]
    {K : J → Matrix l n ℂ} (hK : ∑ j, (K j)ᴴ * K j = 1) {ρ : Matrix (m × n) (m × n) ℂ}
    (hρ : ρ.PosSemidef) :
    let ρ' : Matrix (m × l) (m × l) ℂ :=
      ∑ j, ((1 : Matrix m m ℂ) ⊗ₖ K j) * ρ * ((1 : Matrix m m ℂ) ⊗ₖ K j)ᴴ
    ρ'.partialTraceRight.vonNeumannEntropy + ρ'.partialTraceLeft.vonNeumannEntropy -
        ρ'.vonNeumannEntropy ≤
      ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy -
        ρ.vonNeumannEntropy := by
  intro ρ'
  have hρ' : ρ'.PosSemidef := posSemidef_sum _ fun j _ ↦ hρ.mul_mul_conjTranspose_same _
  have hK' : ∑ j, ((1 : Matrix m m ℂ) ⊗ₖ K j)ᴴ * ((1 : Matrix m m ℂ) ⊗ₖ K j) = 1 := by
    simpa [conjTranspose_kronecker, hK] using
      sum_one_kronecker_mul_kronecker_mul_conjTranspose (fun j ↦ (K j)ᴴ) (1 : Matrix m m ℂ) 1
  have hprod : ∑ j, ((1 : Matrix m m ℂ) ⊗ₖ K j) * (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) *
      ((1 : Matrix m m ℂ) ⊗ₖ K j)ᴴ = ρ'.partialTraceRight ⊗ₖ ρ'.partialTraceLeft := by
    rw [sum_one_kronecker_mul_kronecker_mul_conjTranspose,
      partialTraceRight_sum_one_kronecker_mul_mul_conjTranspose hK,
      partialTraceLeft_sum_one_kronecker_mul_mul_conjTranspose]
  have h := hρ.relativeEntropy_sum_mul_mul_conjTranspose_le hK'
    (hρ.partialTraceRight.kronecker hρ.partialTraceLeft)
  rwa [hprod, hρ'.relativeEntropy_kronecker_partialTrace,
    hρ.relativeEntropy_kronecker_partialTrace, EReal.coe_le_coe_iff] at h

end Matrix
