/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
public import TauCeti.Analysis.Matrix.PosSemidef.PartialTrace
import TauCeti.Analysis.Matrix.Entropy.DataProcessing
import TauCeti.Analysis.Matrix.Entropy.Isometry
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Basic
import TauCeti.LinearAlgebra.Matrix.Trace.Stinespring

/-!
# Quantum mutual information

The *mutual information* of a matrix `ρ` on a bipartite system, indexed by `ι × κ`, is
`I(A : B) = S(ρ_A) + S(ρ_B) - S(ρ)`, where `S` is the von Neumann entropy and `ρ_A = Tr₂ ρ`,
`ρ_B = Tr₁ ρ` are the two reductions of `ρ`. For a density matrix it measures the correlations
between the two subsystems: it vanishes on product states and is nonnegative by subadditivity.

The main identity writes it as a relative entropy against the product of the reductions,
`D(ρ ‖ ρ_A ⊗ ρ_B) = I(A : B)`, for every positive semidefinite `ρ` (the trace is not used). The
support inclusion `ker (ρ_A ⊗ ρ_B) ≤ ker ρ` lets us split the logarithm of the product inside
the trace even when the reductions are singular. The partial traces then turn
`Tr (ρ log (ρ_A ⊗ ρ_B))` into `-S(ρ_A) - S(ρ_B)`.

Through this identity, the data processing inequality for the relative entropy shows that the
mutual information does not increase under a channel `X ↦ ∑ⱼ (1 ⊗ Kⱼ) X (1 ⊗ Kⱼ)ᴴ` acting on the
second factor: the channel leaves `ρ_A` unchanged, maps `ρ_B` to its image, and maps `ρ_A ⊗ ρ_B` to
the product of the new reductions.

## Main definitions

* `Matrix.mutualInformation`: the mutual information `S(ρ_A) + S(ρ_B) - S(ρ)`.

## Main results

* `Matrix.PosSemidef.relativeEntropy_partialTraceRight_kronecker_partialTraceLeft`: the mutual
  information as a relative entropy, `D(ρ ‖ ρ_A ⊗ ρ_B) = I(A : B)`.
* `Matrix.PosSemidef.ker_mulVecLin_partialTraceRight_kronecker_partialTraceLeft_le`: the support
  inclusion `ker (ρ_A ⊗ ρ_B) ≤ ker ρ`.
* `Matrix.mutualInformation_kronecker_mul_mul_conjTranspose`: invariance under local isometries.
* `Matrix.IsHermitian.mutualInformation_kronecker`: product states have zero mutual information.
* `Matrix.PosSemidef.mutualInformation_nonneg`: `0 ≤ I(A : B)` when `Tr ρ ≤ 1`.
* `Matrix.PosSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft`: subadditivity,
  `S(ρ) ≤ S(ρ_A) + S(ρ_B)` when `Tr ρ ≤ 1`.
* `Matrix.PosSemidef.mutualInformation_sum_one_kronecker_mul_mul_conjTranspose_le`: monotonicity
  of the mutual information under a channel on the second factor.

## References

* J. Watrous, *The Theory of Quantum Information*, Cambridge University Press, 2018,
  equations (5.108)–(5.110) (p. 270) and Corollary 5.37 (p. 282).
-/

public section

open scoped Kronecker ComplexOrder

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- The *quantum mutual information* `I(A : B) = S(ρ_A) + S(ρ_B) - S(ρ)` of a matrix `ρ` on a
bipartite system indexed by `ι × κ`, where `ρ_A = Tr₂ ρ` and `ρ_B = Tr₁ ρ` are its reductions and
`S` is the von Neumann entropy. -/
noncomputable def mutualInformation (ρ : Matrix (ι × κ) (ι × κ) 𝕜) : ℝ :=
  ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy -
    ρ.vonNeumannEntropy

/-- The defining equation of the mutual information, valid for every matrix `ρ`. -/
theorem mutualInformation_def (ρ : Matrix (ι × κ) (ι × κ) 𝕜) :
    ρ.mutualInformation = ρ.partialTraceRight.vonNeumannEntropy +
      ρ.partialTraceLeft.vonNeumannEntropy - ρ.vonNeumannEntropy := by
  rw [mutualInformation]

/-- The zero matrix has zero mutual information. -/
@[simp]
theorem mutualInformation_zero : (0 : Matrix (ι × κ) (ι × κ) 𝕜).mutualInformation = 0 := by
  simp [mutualInformation_def]

/-- The mutual information is symmetric: swapping the two factors does not change it. -/
theorem mutualInformation_reindex_prodComm (ρ : Matrix (ι × κ) (ι × κ) 𝕜) :
    (reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) ρ).mutualInformation =
      ρ.mutualInformation := by
  rw [mutualInformation_def, mutualInformation_def, partialTraceRight_reindex_prodComm,
    partialTraceLeft_reindex_prodComm, vonNeumannEntropy_reindex]
  ring

/-- The mutual information is invariant under local isometries: if `Aᴴ * A = 1` and
`Bᴴ * B = 1`, then `I(A : B)` of `(A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ` equals that of `ρ`, for every `ρ`. -/
theorem mutualInformation_kronecker_mul_mul_conjTranspose {ι' κ' : Type*} [Fintype ι']
    [DecidableEq ι'] [Fintype κ'] [DecidableEq κ'] {A : Matrix ι' ι 𝕜} {B : Matrix κ' κ 𝕜}
    (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) (ρ : Matrix (ι × κ) (ι × κ) 𝕜) :
    ((A ⊗ₖ B) * ρ * (A ⊗ₖ B)ᴴ).mutualInformation = ρ.mutualInformation := by
  have hAB : (A ⊗ₖ B)ᴴ * (A ⊗ₖ B) = 1 := by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul, hA, hB, one_kronecker_one]
  rw [mutualInformation_def, mutualInformation_def, conjTranspose_kronecker,
    partialTraceRight_kronecker_mul_mul_kronecker _ _ hB,
    partialTraceLeft_kronecker_mul_mul_kronecker hA, ← conjTranspose_kronecker,
    vonNeumannEntropy_mul_mul_conjTranspose hA, vonNeumannEntropy_mul_mul_conjTranspose hB,
    vonNeumannEntropy_mul_mul_conjTranspose hAB]

/-- A product `ρ₁ ⊗ ρ₂` of Hermitian matrices of trace one has zero mutual information. -/
theorem IsHermitian.mutualInformation_kronecker {ρ₁ : Matrix ι ι 𝕜} {ρ₂ : Matrix κ κ 𝕜}
    (h₁ : ρ₁.IsHermitian) (h₂ : ρ₂.IsHermitian) (htr₁ : ρ₁.trace = 1) (htr₂ : ρ₂.trace = 1) :
    (ρ₁ ⊗ₖ ρ₂).mutualInformation = 0 := by
  rw [mutualInformation_def, partialTraceRight_kronecker, partialTraceLeft_kronecker,
    h₁.vonNeumannEntropy_kronecker h₂, htr₁, htr₂]
  simp

/-- **The mutual information as a relative entropy.** For a positive semidefinite `ρ` on a
bipartite system, with reductions `ρ_A = Tr₂ ρ` and `ρ_B = Tr₁ ρ`,
`D(ρ ‖ ρ_A ⊗ ρ_B) = S(ρ_A) + S(ρ_B) - S(ρ)`. In particular the relative entropy is finite: the
kernel of `ρ_A ⊗ ρ_B` is contained in the kernel of `ρ`
(`Matrix.PosSemidef.ker_mulVecLin_partialTraceRight_kronecker_partialTraceLeft_le`). -/
theorem PosSemidef.relativeEntropy_partialTraceRight_kronecker_partialTraceLeft
    {ρ : Matrix (ι × κ) (ι × κ) 𝕜} (hρ : ρ.PosSemidef) :
    relativeEntropy ρ (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) = ρ.mutualInformation := by
  rw [mutualInformation_def,
    hρ.partialTraceRight.1.relativeEntropy_kronecker_of_ker_le hρ.partialTraceLeft.1
      hρ.ker_mulVecLin_partialTraceRight_kronecker_partialTraceLeft_le,
    hρ.partialTraceRight.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log,
    hρ.partialTraceLeft.1.vonNeumannEntropy_eq_neg_re_trace_mul_cfc_log, EReal.coe_eq_coe_iff]
  ring

/-- **Nonnegativity of the mutual information** of a positive semidefinite `ρ` of trace at most
one; for a density matrix this is the subadditivity of the von Neumann entropy. -/
theorem PosSemidef.mutualInformation_nonneg {ρ : Matrix (ι × κ) (ι × κ) 𝕜} (hρ : ρ.PosSemidef)
    (htr : RCLike.re ρ.trace ≤ 1) : 0 ≤ ρ.mutualInformation := by
  -- Klein's inequality against `ρ_A ⊗ ρ_B`, whose trace is `(Tr ρ)²`.
  have hk := hρ.re_trace_sub_trace_le_relativeEntropy
    (hρ.partialTraceRight.kronecker hρ.partialTraceLeft)
  rw [hρ.relativeEntropy_partialTraceRight_kronecker_partialTraceLeft, EReal.coe_le_coe_iff,
    trace_kronecker, trace_partialTraceRight, trace_partialTraceLeft, map_sub, RCLike.mul_re]
    at hk
  obtain ⟨h0, him⟩ := RCLike.nonneg_iff.1 hρ.trace_nonneg
  rw [him, mul_zero, sub_zero] at hk
  nlinarith

/-- **Subadditivity of the von Neumann entropy.** For a positive semidefinite `ρ` of trace at most
one on a bipartite system, indexed by `ι × κ`, the entropy is at most the sum of the entropies of
its reductions: `S(ρ) ≤ S(Tr₂ ρ) + S(Tr₁ ρ)`. -/
theorem PosSemidef.vonNeumannEntropy_le_partialTraceRight_add_partialTraceLeft
    {ρ : Matrix (ι × κ) (ι × κ) 𝕜} (hρ : ρ.PosSemidef) (htr : RCLike.re ρ.trace ≤ 1) :
    ρ.vonNeumannEntropy ≤
      ρ.partialTraceRight.vonNeumannEntropy + ρ.partialTraceLeft.vonNeumannEntropy := by
  have h := hρ.mutualInformation_nonneg htr
  rwa [mutualInformation_def, sub_nonneg] at h

/-- **Monotonicity of the mutual information** under a channel acting on the second factor: for
Kraus matrices `K j` with `∑ j, (K j)ᴴ * K j = 1` and a positive semidefinite `ρ`, the mutual
information of `∑ j, (1 ⊗ K j) ρ (1 ⊗ K j)ᴴ` is at most that of `ρ`. -/
theorem PosSemidef.mutualInformation_sum_one_kronecker_mul_mul_conjTranspose_le {μ J : Type*}
    [Fintype μ] [DecidableEq μ] [Fintype J] {K : J → Matrix μ κ ℂ}
    (hK : ∑ j, (K j)ᴴ * K j = 1) {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : ρ.PosSemidef) :
    (∑ j, ((1 : Matrix ι ι ℂ) ⊗ₖ K j) * ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ K j)ᴴ).mutualInformation ≤
      ρ.mutualInformation := by
  set ρ' := ∑ j, ((1 : Matrix ι ι ℂ) ⊗ₖ K j) * ρ * ((1 : Matrix ι ι ℂ) ⊗ₖ K j)ᴴ
  have hρ' : ρ'.PosSemidef := posSemidef_sum _ fun j _ ↦ hρ.mul_mul_conjTranspose_same _
  have hK' : ∑ j, ((1 : Matrix ι ι ℂ) ⊗ₖ K j)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ K j) = 1 := by
    simpa [conjTranspose_kronecker, hK] using
      sum_one_kronecker_mul_kronecker_mul_conjTranspose (fun j ↦ (K j)ᴴ) (1 : Matrix ι ι ℂ) 1
  have hprod : ∑ j, ((1 : Matrix ι ι ℂ) ⊗ₖ K j) * (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ K j)ᴴ = ρ'.partialTraceRight ⊗ₖ ρ'.partialTraceLeft := by
    rw [sum_one_kronecker_mul_kronecker_mul_conjTranspose,
      partialTraceRight_sum_one_kronecker_mul_mul_conjTranspose hK,
      partialTraceLeft_sum_one_kronecker_mul_mul_conjTranspose]
  have h := hρ.relativeEntropy_sum_mul_mul_conjTranspose_le hK'
    (hρ.partialTraceRight.kronecker hρ.partialTraceLeft)
  rwa [hprod, hρ'.relativeEntropy_partialTraceRight_kronecker_partialTraceLeft,
    hρ.relativeEntropy_partialTraceRight_kronecker_partialTraceLeft, EReal.coe_le_coe_iff] at h

end Matrix
