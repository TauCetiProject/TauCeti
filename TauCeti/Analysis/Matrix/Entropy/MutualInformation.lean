/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Entropy
import TauCeti.Analysis.Matrix.Entropy.DataProcessing
import TauCeti.Analysis.Matrix.Entropy.Isometry
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec.Kernel
import TauCeti.LinearAlgebra.Matrix.Trace.Basic

/-!
# Quantum mutual information

The *mutual information* of a matrix `ρ` on a bipartite system, indexed by `ι × κ`, is
`I(A : B) = S(ρ_A) + S(ρ_B) - S(ρ)`, where `S` is the von Neumann entropy and `ρ_A = Tr₂ ρ`,
`ρ_B = Tr₁ ρ` are the two reductions of `ρ`. For a density matrix it measures the correlations
between the two subsystems: it vanishes on product states and is nonnegative by subadditivity.

The main identity writes it as a relative entropy against the product of the reductions,
`D(ρ ‖ ρ_A ⊗ ρ_B) = I(A : B)`, for every positive semidefinite `ρ` (the trace is not used). It
contains the support inclusion `ker (ρ_A ⊗ ρ_B) ≤ ker ρ`, since the relative entropy is finite. The
proof conjugates by the tensor product of the eigenvector unitaries of `ρ_A` and `ρ_B`, which leaves
all entropies unchanged and makes both reductions diagonal. A zero eigenvalue of a reduction then
forces the corresponding diagonal entries, and hence columns, of the positive semidefinite `ρ` to
vanish; on the remaining entries `log (a b) = log a + log b`, and the partial traces turn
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

/-- The identity `D(ρ ‖ ρ_A ⊗ ρ_B) = I(A : B)` when both reductions are real diagonal matrices. -/
private theorem PosSemidef.relativeEntropy_kronecker_partialTrace_of_diagonal
    {ρ : Matrix (ι × κ) (ι × κ) 𝕜} (hρ : ρ.PosSemidef) {a : ι → ℝ} {b : κ → ℝ}
    (ha : ρ.partialTraceRight = diagonal fun i ↦ (a i : 𝕜))
    (hb : ρ.partialTraceLeft = diagonal fun j ↦ (b j : 𝕜)) :
    relativeEntropy ρ (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) = ρ.mutualInformation := by
  -- The real parts of the diagonal entries of `ρ` add up to `a` and to `b`.
  have hsa (i : ι) : ∑ j, RCLike.re (ρ (i, j) (i, j)) = a i := by
    simpa using congrArg RCLike.re (congrFun (congrFun ha i) i)
  have hsb (j : κ) : ∑ i, RCLike.re (ρ (i, j) (i, j)) = b j := by
    simpa using congrArg RCLike.re (congrFun (congrFun hb j) j)
  have hnn (q : ι × κ) : 0 ≤ RCLike.re (ρ q q) := (RCLike.nonneg_iff.1 hρ.diag_nonneg).1
  -- A vanishing entry of `a` or of `b` forces the corresponding diagonal entries, and hence the
  -- corresponding columns, of `ρ` to vanish.
  have hdiag (q : ι × κ) (hq : a q.1 = 0 ∨ b q.2 = 0) : RCLike.re (ρ q q) = 0 := by
    rcases hq with hq | hq
    · rw [← hsa] at hq
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hnn (q.1, j)).1 hq q.2 (Finset.mem_univ _)
    · rw [← hsb] at hq
      exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn (i, q.2)).1 hq q.1 (Finset.mem_univ _)
  have hcol (q : ι × κ) (hq : a q.1 = 0 ∨ b q.2 = 0) (r : ι × κ) : ρ r q = 0 := by
    have hqq : ρ q q = 0 := by rw [← hρ.1.coe_re_apply_self, hdiag q hq, RCLike.ofReal_zero]
    exact hρ.eq_zero_of_apply_self_eq_zero_right hqq
  have hD : ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft =
      diagonal fun q : ι × κ ↦ ((a q.1 * b q.2 : ℝ) : 𝕜) := by
    rw [ha, hb, diagonal_kronecker_diagonal]
    simp only [RCLike.ofReal_mul]
  have hker : LinearMap.ker (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft).mulVecLin ≤
      LinearMap.ker ρ.mulVecLin := by
    rw [hD, ker_mulVecLin_diagonal_le_iff]
    exact fun q hq ↦ hcol q (mul_eq_zero.1 (RCLike.ofReal_eq_zero.1 hq))
  -- On the support, `log (a i * b j) = log (a i) + log (b j)`.
  have hterm (q : ι × κ) : RCLike.re (ρ q q) * Real.log (a q.1 * b q.2) =
      RCLike.re (ρ q q) * Real.log (a q.1) + RCLike.re (ρ q q) * Real.log (b q.2) := by
    by_cases hq : a q.1 = 0 ∨ b q.2 = 0
    · simp [hdiag q hq]
    · rw [not_or] at hq
      rw [Real.log_mul hq.1 hq.2, mul_add]
  have hlog : RCLike.re (ρ * cfc Real.log (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft)).trace =
      -ρ.partialTraceRight.vonNeumannEntropy - ρ.partialTraceLeft.vonNeumannEntropy := by
    rw [hD, cfc_diagonal_ofReal, trace_mul_diagonal, ha, hb, vonNeumannEntropy_diagonal_ofReal,
      vonNeumannEntropy_diagonal_ofReal]
    simp only [map_sum, RCLike.re_mul_ofReal, hterm, Finset.sum_add_distrib,
      Fintype.sum_prod_type]
    rw [Finset.sum_comm (f := fun x y ↦ RCLike.re (ρ (x, y) (x, y)) * Real.log (b y))]
    simp only [← Finset.sum_mul, hsa, hsb, Real.negMulLog, neg_mul, Finset.sum_neg_distrib,
      neg_neg, sub_neg_eq_add]
  rw [hρ.1.relativeEntropy_eq_neg_vonNeumannEntropy_sub hker, hlog, mutualInformation_def]
  congr 1
  ring

/-- **The mutual information as a relative entropy.** For a positive semidefinite `ρ` on a
bipartite system, with reductions `ρ_A = Tr₂ ρ` and `ρ_B = Tr₁ ρ`,
`D(ρ ‖ ρ_A ⊗ ρ_B) = S(ρ_A) + S(ρ_B) - S(ρ)`. In particular the relative entropy is finite: the
kernel of `ρ_A ⊗ ρ_B` is contained in the kernel of `ρ`
(`Matrix.PosSemidef.ker_mulVecLin_partialTraceRight_kronecker_partialTraceLeft_le`). -/
theorem PosSemidef.relativeEntropy_partialTraceRight_kronecker_partialTraceLeft
    {ρ : Matrix (ι × κ) (ι × κ) 𝕜} (hρ : ρ.PosSemidef) :
    relativeEntropy ρ (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) = ρ.mutualInformation := by
  -- Conjugate by `V = star U₁ ⊗ star U₂`, where `U₁` and `U₂` are the eigenvector unitaries of the
  -- two reductions; this makes both reductions diagonal.
  have hA := hρ.partialTraceRight.isHermitian
  have hB := hρ.partialTraceLeft.isHermitian
  set U₁ : Matrix ι ι 𝕜 := (hA.eigenvectorUnitary : Matrix ι ι 𝕜)
  set U₂ : Matrix κ κ 𝕜 := (hB.eigenvectorUnitary : Matrix κ κ 𝕜)
  have hU₁ : U₁ * star U₁ = 1 := hA.eigenvectorUnitary.property.2
  have hU₂ : U₂ * star U₂ = 1 := hB.eigenvectorUnitary.property.2
  have hU₁' : (star U₁)ᴴ * star U₁ = 1 := by rwa [← star_eq_conjTranspose, star_star]
  have hU₂' : (star U₂)ᴴ * star U₂ = 1 := by rwa [← star_eq_conjTranspose, star_star]
  set V : Matrix (ι × κ) (ι × κ) 𝕜 := star U₁ ⊗ₖ star U₂
  have hVt : Vᴴ = U₁ ⊗ₖ U₂ := by
    rw [conjTranspose_kronecker, ← star_eq_conjTranspose, ← star_eq_conjTranspose, star_star,
      star_star]
  have hV : Vᴴ * V = 1 := by rw [hVt, ← mul_kronecker_mul, hU₁, hU₂, one_kronecker_one]
  have h₁ : (V * ρ * Vᴴ).partialTraceRight = star U₁ * ρ.partialTraceRight * U₁ := by
    rw [hVt]
    exact partialTraceRight_kronecker_mul_mul_kronecker _ _ hU₂ ρ
  have h₂ : (V * ρ * Vᴴ).partialTraceLeft = star U₂ * ρ.partialTraceLeft * U₂ := by
    rw [hVt]
    exact partialTraceLeft_kronecker_mul_mul_kronecker hU₁ _ _ ρ
  have hσ : V * (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) * Vᴴ =
      (V * ρ * Vᴴ).partialTraceRight ⊗ₖ (V * ρ * Vᴴ).partialTraceLeft := by
    rw [h₁, h₂, hVt, ← mul_kronecker_mul, ← mul_kronecker_mul]
  have key := (hρ.mul_mul_conjTranspose_same V).relativeEntropy_kronecker_partialTrace_of_diagonal
    (h₁.trans hA.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary)
    (h₂.trans hB.star_eigenvectorUnitary_mul_mul_eigenvectorUnitary)
  -- The conjugation leaves the relative entropy and the mutual information unchanged.
  rwa [← hσ, relativeEntropy_mul_mul_conjTranspose hV,
    mutualInformation_kronecker_mul_mul_conjTranspose hU₁' hU₂'] at key

omit [DecidableEq ι] [DecidableEq κ] in
/-- **Support inclusion.** For a positive semidefinite `ρ` on a bipartite system, the kernel of the
product `ρ_A ⊗ ρ_B` of its reductions is contained in the kernel of `ρ`. -/
theorem PosSemidef.ker_mulVecLin_partialTraceRight_kronecker_partialTraceLeft_le
    {ρ : Matrix (ι × κ) (ι × κ) 𝕜} (hρ : ρ.PosSemidef) :
    LinearMap.ker (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft).mulVecLin ≤
      LinearMap.ker ρ.mulVecLin := by
  classical
  by_contra h
  have h' := relativeEntropy_eq_top_iff.2 h
  rw [hρ.relativeEntropy_partialTraceRight_kronecker_partialTraceLeft] at h'
  exact EReal.coe_ne_top _ h'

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
  -- The channel leaves the first reduction unchanged and maps the second reduction to its image.
  have h₁ : ρ'.partialTraceRight = ρ.partialTraceRight := by
    rw [partialTraceRight_sum]
    simp only [conjTranspose_kronecker, conjTranspose_one,
      partialTraceRight_one_kronecker_mul_mul_one_kronecker]
    rw [← partialTraceRight_sum, ← Matrix.mul_sum, ← kronecker_sum, hK, one_kronecker_one,
      Matrix.mul_one]
  have h₂ : ρ'.partialTraceLeft = ∑ j, K j * ρ.partialTraceLeft * (K j)ᴴ := by
    simp only [ρ', partialTraceLeft_sum, conjTranspose_kronecker, conjTranspose_one,
      partialTraceLeft_one_kronecker_mul_mul_one_kronecker]
  -- Hence it maps the product of the reductions of `ρ` to the product of those of `ρ'`.
  have hσ : ∑ j, ((1 : Matrix ι ι ℂ) ⊗ₖ K j) * (ρ.partialTraceRight ⊗ₖ ρ.partialTraceLeft) *
      ((1 : Matrix ι ι ℂ) ⊗ₖ K j)ᴴ = ρ'.partialTraceRight ⊗ₖ ρ'.partialTraceLeft := by
    simp only [h₁, h₂, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, kronecker_sum]
  have hL : ∑ j, ((1 : Matrix ι ι ℂ) ⊗ₖ K j)ᴴ * ((1 : Matrix ι ι ℂ) ⊗ₖ K j) = 1 := by
    simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.one_mul,
      ← kronecker_sum, hK, one_kronecker_one]
  have h := hρ.relativeEntropy_sum_mul_mul_conjTranspose_le hL
    (hρ.partialTraceRight.kronecker hρ.partialTraceLeft)
  rwa [hσ, hρ'.relativeEntropy_partialTraceRight_kronecker_partialTraceLeft,
    hρ.relativeEntropy_partialTraceRight_kronecker_partialTraceLeft, EReal.coe_le_coe_iff] at h

end Matrix
