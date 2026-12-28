/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.RelativeBound
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Spectra of Hermitian matrices under a relatively bounded perturbation

Let `A` be a positive semidefinite matrix over `𝕜 = ℝ` or `ℂ` and `W` a Hermitian matrix with
`‖W v‖ ≤ b ‖A v‖` for every vector `v` of Euclidean space, where `0 ≤ b`. Then

  `spec (A + W) ⊆ ⋃ λ ∈ spec A, [(1 - b) λ, (1 + b) λ]`.

More generally, let `H` be a Hermitian matrix with `‖H - (A + W + c)‖ ≤ δ` in the Euclidean
operator norm, for a real shift `c`. Its spectrum is contained in the union of the intervals
`[c + (1 - b) λ - δ, c + (1 + b) λ + δ]`. If the nonzero eigenvalues of `A` are at least `γ`,
`b ≤ 1` and `2 δ < (1 - b) γ`, then `H` has exactly `dim ker A` eigenvalues in `[c - δ, c + δ]`,
counted with multiplicity, and all the others are at least `c + (1 - b) γ - δ`.

These are the matrix forms of the results of
`TauCeti.Analysis.InnerProductSpace.EigenvalueInequalities.RelativeBound`, for the Euclidean
operators of the matrices. The hypothesis on `W` does not bound `‖W‖` independently of `A`.

## Main results

* `Matrix.IsHermitian.posSemidef_smul_mul_self_sub_mul_self_iff`: the relative bound is the matrix
  inequality `W² ≤ b² A²`.
* `Matrix.PosSemidef.abs_eigenvalues₀_sub_le_of_norm_le`: the sorted eigenvalues satisfy
  `|λₖ(H) - c - λₖ(A)| ≤ b λₖ(A) + δ`.
* `Matrix.PosSemidef.spectrum_subset_of_norm_le` and
  `Matrix.PosSemidef.spectrum_add_subset_of_norm_le`: the inclusions of spectra, with and without
  shift and error.
* `Matrix.PosSemidef.card_eigenvalues_mem_Icc_eq_of_norm_le`: a separated band of eigenvalues
  keeps its multiplicity.
* `Matrix.PosSemidef.card_eigenvalues_add_rank_of_norm_le`: the number of eigenvalues in
  `[c - δ, c + δ]`.
* `Matrix.PosSemidef.abs_sub_le_or_le_of_norm_le`: the gap above them.

## References

* S. Bravyi, M. B. Hastings and S. Michalakis, *Topological quantum order: stability under local
  perturbations*, [arXiv:1001.0344v1](https://arxiv.org/abs/1001.0344v1), (3.1) and Lemma 3.1,
  p. 12.
-/

public section

open Module.End (HasEigenvalue)
open scoped ComplexOrder Matrix.Norms.L2Operator

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] {A W H : Matrix ι ι 𝕜}
  {b c δ : ℝ}

/-- For Hermitian matrices, the relative bound `‖W v‖ ≤ b ‖A v‖` for every `v` is the matrix
inequality `W² ≤ b² A²`. -/
theorem IsHermitian.posSemidef_smul_mul_self_sub_mul_self_iff (hA : A.IsHermitian)
    (hW : W.IsHermitian) (hb : 0 ≤ b) :
    (b ^ 2 • (A * A) - W * W).PosSemidef ↔
      ∀ v : EuclideanSpace 𝕜 ι, ‖toEuclideanLin W v‖ ≤ b * ‖toEuclideanLin A v‖ := by
  rw [← (isSymmetric_toEuclideanLin_iff.mpr hA).comp_self_le_smul_comp_self_iff
    (isSymmetric_toEuclideanLin_iff.mpr hW) hb, LinearMap.le_def, ← isPositive_toEuclideanLin_iff,
    map_sub, toLpLin_mul_same, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, toLpLin_mul_same]

/-- The error bound `‖H - (A + W + c)‖ ≤ δ` for matrices, applied to vectors. -/
private theorem norm_toEuclideanLin_sub_le (hR : ‖H - (A + W + c • (1 : Matrix ι ι 𝕜))‖ ≤ δ)
    (v : EuclideanSpace 𝕜 ι) :
    ‖toEuclideanLin H v - (toEuclideanLin A v + toEuclideanLin W v + (c : 𝕜) • v)‖ ≤
      δ * ‖v‖ := by
  have h := (toEuclideanCLM (𝕜 := 𝕜) (H - (A + W + c • (1 : Matrix ι ι 𝕜)))).le_of_opNorm_le
    ((l2_opNorm_toEuclideanCLM _).trans_le hR) v
  rw [map_sub, map_add, map_add, RCLike.real_smul_eq_coe_smul (K := 𝕜), map_smul, map_one] at h
  exact h

/-- A real number is an eigenvalue of the Euclidean operator of a matrix exactly when it belongs to
the real spectrum of the matrix. -/
private theorem hasEigenvalue_toEuclideanLin_iff {μ : ℝ} :
    HasEigenvalue (toEuclideanLin A) (μ : 𝕜) ↔ μ ∈ spectrum ℝ A := by
  rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum_toLpLin,
    ← RCLike.algebraMap_eq_ofReal]
  exact spectrum.algebraMap_mem_iff 𝕜

/-- **Sorted eigenvalues under a relatively bounded perturbation.** Let `A` be positive
semidefinite, `W` Hermitian with `‖W v‖ ≤ b ‖A v‖` for every `v`, where `0 ≤ b ≤ 1`, and `H`
Hermitian with `‖H - (A + W + c)‖ ≤ δ`. Then the decreasingly sorted eigenvalues satisfy
`|λₖ(H) - c - λₖ(A)| ≤ b λₖ(A) + δ`. -/
theorem PosSemidef.abs_eigenvalues₀_sub_le_of_norm_le (hA : A.PosSemidef)
    (hW : W.IsHermitian) (hH : H.IsHermitian) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h : ∀ v : EuclideanSpace 𝕜 ι, ‖toEuclideanLin W v‖ ≤ b * ‖toEuclideanLin A v‖)
    (hR : ‖H - (A + W + c • (1 : Matrix ι ι 𝕜))‖ ≤ δ) (k : Fin (Fintype.card ι)) :
    |hH.eigenvalues₀ k - c - hA.isHermitian.eigenvalues₀ k| ≤
      b * hA.isHermitian.eigenvalues₀ k + δ := by
  rw [IsHermitian.eigenvalues₀_eq_eigenvalues, IsHermitian.eigenvalues₀_eq_eigenvalues]
  exact (isPositive_toEuclideanLin_iff.2 hA).abs_eigenvalues_sub_le_of_norm_apply_le
    (isSymmetric_toEuclideanLin_iff.2 hW) (isSymmetric_toEuclideanLin_iff.2 hH) hb hb1 h
    (norm_toEuclideanLin_sub_le hR) finrank_euclideanSpace k

/-- **Spectral inclusion for a relatively bounded perturbation, with shift and error.** Let `A` be
positive semidefinite, `W` Hermitian with `‖W v‖ ≤ b ‖A v‖` for every `v`, where `0 ≤ b`, and `H`
Hermitian with `‖H - (A + W + c)‖ ≤ δ`. Then the spectrum of `H` lies in the union of the intervals
`[c + (1 - b) λ - δ, c + (1 + b) λ + δ]` over the spectrum of `A`. -/
theorem PosSemidef.spectrum_subset_of_norm_le (hA : A.PosSemidef) (hW : W.IsHermitian)
    (hH : H.IsHermitian) (hb : 0 ≤ b)
    (h : ∀ v : EuclideanSpace 𝕜 ι, ‖toEuclideanLin W v‖ ≤ b * ‖toEuclideanLin A v‖)
    (hR : ‖H - (A + W + c • (1 : Matrix ι ι 𝕜))‖ ≤ δ) :
    spectrum ℝ H ⊆ ⋃ μ ∈ spectrum ℝ A,
      Set.Icc (c + (1 - b) * μ - δ) (c + (1 + b) * μ + δ) := by
  intro ν hν
  obtain ⟨μ, hμ, hνμ⟩ := (isPositive_toEuclideanLin_iff.2 hA).exists_hasEigenvalue_mem_Icc
    (isSymmetric_toEuclideanLin_iff.2 hW) (isSymmetric_toEuclideanLin_iff.2 hH) hb h
    (norm_toEuclideanLin_sub_le hR) (hasEigenvalue_toEuclideanLin_iff.2 hν)
  exact Set.mem_biUnion (hasEigenvalue_toEuclideanLin_iff.1 hμ) hνμ

/-- **Spectral inclusion for a relatively bounded perturbation.** Let `A` be positive semidefinite
and `W` a matrix with `‖W v‖ ≤ b ‖A v‖` for every `v`, where `0 ≤ b`. Then the real spectrum of
`A + W` lies in the union of the intervals `[(1 - b) λ, (1 + b) λ]` over the spectrum of `A`. The
matrix `W` need not be Hermitian. -/
theorem PosSemidef.spectrum_add_subset_of_norm_le (hA : A.PosSemidef) (hb : 0 ≤ b)
    (h : ∀ v : EuclideanSpace 𝕜 ι, ‖toEuclideanLin W v‖ ≤ b * ‖toEuclideanLin A v‖) :
    spectrum ℝ (A + W) ⊆ ⋃ μ ∈ spectrum ℝ A, Set.Icc ((1 - b) * μ) ((1 + b) * μ) := by
  intro ν hν
  have hA' := isPositive_toEuclideanLin_iff.2 hA
  have hν' := hasEigenvalue_toEuclideanLin_iff.2 hν
  rw [map_add] at hν'
  obtain ⟨μ, hμ, hle⟩ :=
    hA'.isSymmetric.exists_hasEigenvalue_norm_sub_le_of_hasEigenvalue_add hb h hν'
  rw [← RCLike.ofReal_sub, RCLike.norm_ofReal,
    abs_of_nonneg (eigenvalue_nonneg_of_nonneg hμ hA'.re_inner_nonneg_right),
    abs_le] at hle
  exact Set.mem_biUnion (hasEigenvalue_toEuclideanLin_iff.1 hμ)
    ⟨by linarith [hle.2], by linarith [hle.1]⟩

open Finset in
/-- **Separated bands keep their multiplicity.** In the situation of
`Matrix.PosSemidef.spectrum_subset_of_norm_le`, suppose that the eigenvalues of `A` below `p`
are at most `o`, those above `q` are at least `r`, and that the gaps are larger than the errors:
`(1 + b) o + δ < (1 - b) p - δ` and `(1 + b) q + δ < (1 - b) r - δ`. Then the band
`[c + (1 - b) p - δ, c + (1 + b) q + δ]` contains as many eigenvalues of `H` as `[p, q]` contains
eigenvalues of `A`, counted with multiplicity. -/
theorem PosSemidef.card_eigenvalues_mem_Icc_eq_of_norm_le (hA : A.PosSemidef)
    (hW : W.IsHermitian) (hH : H.IsHermitian) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h : ∀ v : EuclideanSpace 𝕜 ι, ‖toEuclideanLin W v‖ ≤ b * ‖toEuclideanLin A v‖)
    (hR : ‖H - (A + W + c • (1 : Matrix ι ι 𝕜))‖ ≤ δ) {o p q r : ℝ}
    (hlow : ∀ μ ∈ spectrum ℝ A, μ < p → μ ≤ o) (hhigh : ∀ μ ∈ spectrum ℝ A, q < μ → r ≤ μ)
    (hop : (1 + b) * o + δ < (1 - b) * p - δ) (hqr : (1 + b) * q + δ < (1 - b) * r - δ) :
    #{i | hH.eigenvalues i ∈ Set.Icc (c + (1 - b) * p - δ) (c + (1 + b) * q + δ)} =
      #{i | hA.isHermitian.eigenvalues i ∈ Set.Icc p q} := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype,
    hH.card_eigenvalues_eq_card_eigenvalues₀
      (· ∈ Set.Icc (c + (1 - b) * p - δ) (c + (1 + b) * q + δ)),
    hA.isHermitian.card_eigenvalues_eq_card_eigenvalues₀ (· ∈ Set.Icc p q)]
  refine congrArg card (filter_congr fun k _ ↦ ?_)
  rw [IsHermitian.eigenvalues₀_eq_eigenvalues, IsHermitian.eigenvalues₀_eq_eigenvalues]
  exact (isPositive_toEuclideanLin_iff.2 hA).eigenvalues_mem_Icc_iff
    (isSymmetric_toEuclideanLin_iff.2 hW) (isSymmetric_toEuclideanLin_iff.2 hH) hb hb1 h
    (norm_toEuclideanLin_sub_le hR)
    (fun μ hμ ↦ hlow μ (hasEigenvalue_toEuclideanLin_iff.1 hμ))
    (fun μ hμ ↦ hhigh μ (hasEigenvalue_toEuclideanLin_iff.1 hμ)) hop hqr finrank_euclideanSpace k

open Finset in
/-- **The low-lying eigenvalues keep the multiplicity of the kernel.** In the situation of
`Matrix.PosSemidef.spectrum_subset_of_norm_le`, if the nonzero eigenvalues of `A` are at
least `γ` and `2 δ < (1 - b) γ`, then the number of eigenvalues of `H` within `δ` of `c`, counted
with multiplicity, is the dimension `card ι - rank A` of the kernel of `A`. -/
theorem PosSemidef.card_eigenvalues_add_rank_of_norm_le (hA : A.PosSemidef)
    (hW : W.IsHermitian) (hH : H.IsHermitian) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h : ∀ v : EuclideanSpace 𝕜 ι, ‖toEuclideanLin W v‖ ≤ b * ‖toEuclideanLin A v‖)
    (hR : ‖H - (A + W + c • (1 : Matrix ι ι 𝕜))‖ ≤ δ) {γ : ℝ}
    (hγ : ∀ μ ∈ spectrum ℝ A, μ ≠ 0 → γ ≤ μ) (hδ : 2 * δ < (1 - b) * γ) :
    #{i | |hH.eigenvalues i - c| ≤ δ} + A.rank = Fintype.card ι := by
  rw [← Fintype.card_subtype, hH.card_eigenvalues_eq_card_eigenvalues₀ (|· - c| ≤ δ)]
  refine .trans ?_ hA.isHermitian.card_eigenvalues₀_eq_zero_add_rank
  refine congrArg (#· + A.rank) (filter_congr fun k _ ↦ ?_)
  rw [IsHermitian.eigenvalues₀_eq_eigenvalues, IsHermitian.eigenvalues₀_eq_eigenvalues]
  exact (isPositive_toEuclideanLin_iff.2 hA).abs_eigenvalues_sub_le_iff
    (isSymmetric_toEuclideanLin_iff.2 hW) (isSymmetric_toEuclideanLin_iff.2 hH) hb hb1 h
    (norm_toEuclideanLin_sub_le hR) (fun μ hμ ↦ hγ μ (hasEigenvalue_toEuclideanLin_iff.1 hμ))
    hδ finrank_euclideanSpace k

/-- **The gap above the low-lying eigenvalues.** In the situation of
`Matrix.PosSemidef.spectrum_subset_of_norm_le`, if the nonzero eigenvalues of `A` are at
least `γ`, then every element of the spectrum of `H` is within `δ` of `c` or is at least
`c + (1 - b) γ - δ`. -/
theorem PosSemidef.abs_sub_le_or_le_of_norm_le (hA : A.PosSemidef) (hW : W.IsHermitian)
    (hH : H.IsHermitian) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (h : ∀ v : EuclideanSpace 𝕜 ι, ‖toEuclideanLin W v‖ ≤ b * ‖toEuclideanLin A v‖)
    (hR : ‖H - (A + W + c • (1 : Matrix ι ι 𝕜))‖ ≤ δ) {γ : ℝ}
    (hγ : ∀ μ ∈ spectrum ℝ A, μ ≠ 0 → γ ≤ μ) {ν : ℝ} (hν : ν ∈ spectrum ℝ H) :
    |ν - c| ≤ δ ∨ c + (1 - b) * γ - δ ≤ ν :=
  (isPositive_toEuclideanLin_iff.2 hA).abs_sub_le_or_le_of_hasEigenvalue
    (isSymmetric_toEuclideanLin_iff.2 hW) (isSymmetric_toEuclideanLin_iff.2 hH) hb hb1 h
    (norm_toEuclideanLin_sub_le hR) (fun μ hμ ↦ hγ μ (hasEigenvalue_toEuclideanLin_iff.1 hμ))
    (hasEigenvalue_toEuclideanLin_iff.2 hν)

end Matrix
