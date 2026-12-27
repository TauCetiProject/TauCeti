/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Exponential
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Gram
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Eigenvalues.Gram
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Eigenvalues
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Normalization
import TauCeti.Probability.RandomMatrices.Ginibre.Gram
import TauCeti.Probability.RandomMatrices.Ginibre.Invariant
import TauCeti.Topology.Order.FiniteFamily

/-!
# Eigenvalues of complex Gaussian Gram matrices

Let `X` be a `p × ν` matrix with independent standard complex Gaussian entries
(`TauCeti.Probability.ginibreComplex p ν`) and let `p ≤ ν`. This file proves that the eigenvalues of
`X * Xᴴ` form the Laguerre ensemble with `β = 2` and parameter `ν - p`: their joint density is
proportional to `∏ᵢ xᵢ ^ (ν - p) e^{-xᵢ} ∏_{i<j} |xᵢ - xⱼ| ^ 2` on the positive orthant, and the
normalization of the ordered density is a product of factorials. The matrix of eigenvectors is
independent of the eigenvalues and has Haar law. For `ν ≤ p` the nonzero eigenvalues are those of
the companion matrix `Xᴴ * X`.

The input is the law of the Gram matrix, a multiple of `(det A) ^ ν * exp (-tr A) d_* A` on the cone
of positive definite matrices. The passage from such a law to the eigenvalues is the same over `ℝ`
and `ℂ` and is proved for both, with `β = finrank ℝ 𝕜`. The eigenvalues of real Gaussian Gram
matrices are treated in `TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Wishart`.

## Main results

* `TauCeti.Probability.eq_map_prod_haarProb_laguerreBetaEnsemble`: a probability law proportional to
  `(det A) ^ a * exp (-(d / 2) tr A) d_* A` has Laguerre eigenvalues and Haar eigenvectors.
* `TauCeti.Probability.map_rowGram_ginibreComplex_eq_map_prod_haarProb`: the law of `X * Xᴴ`.
* `TauCeti.Probability.map_orderedEigenvalues_rowGram_ginibreComplex` and
  `TauCeti.Probability.map_orderedEigenvalues_rowGram_ginibreComplex_eq_withDensity`: the law of the
  ordered eigenvalues and its density.
* `TauCeti.Probability.map_comp_orderedEigenvalues_rowGram_ginibreComplex`: symmetric statistics.
* `TauCeti.Probability.map_orderedEigenvalues_rowGram_ginibreComplex_one`: for `p = 1` the
  eigenvalue has the Gamma law of shape `ν` and rate `1`, which is exponential for `ν = 1`.
* `TauCeti.Probability.map_orderedEigenvalues_rowGram_ginibreComplex_of_le`: the case `ν ≤ p`.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010), Chapter 3.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Section 3.2.
-/

public section

noncomputable section

open Matrix Matrix.UnitaryGroup MeasureTheory Module ProbabilityTheory Real Set selfAdjoint
open scoped ComplexOrder ENNReal Nat TauCeti.SelfAdjointMatrix

namespace TauCeti.Probability

open TauCeti.SelfAdjointMatrix

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- On the positive definite cone `(det A) ^ α * exp (-(θ tr A))` is the product of the weights
`t ^ α * exp (-θ t)` at the eigenvalues, and `A` is positive definite exactly when all eigenvalues
are positive. -/
private theorem indicator_posDef_det_rpow_mul_exp_trace_eq_prod (α θ : ℝ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    {A : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) |
      (A : Matrix (Fin n) (Fin n) 𝕜).PosDef}.indicator (fun A ↦
        ENNReal.ofReal (RCLike.re (A : Matrix (Fin n) (Fin n) 𝕜).det ^ α *
          rexp (-(θ * RCLike.re (A : Matrix (Fin n) (Fin n) 𝕜).trace)))) A =
      ENNReal.ofReal (∏ i, (Ioi (0 : ℝ)).indicator (fun t ↦ t ^ α * rexp (-θ * t))
        (orderedEigenvalues A i)) := by
  set g := (Ioi (0 : ℝ)).indicator fun t ↦ t ^ α * rexp (-θ * t) with hg
  have hA := isHermitian_coe A
  rw [← hA.apply_eigenvalues_eq (F := fun d : Fin n → ℝ ↦ ∏ i, g (d i))
    fun σ x ↦ Equiv.prod_comp σ fun i ↦ g (x i)]
  by_cases hpd : (A : Matrix (Fin n) (Fin n) 𝕜).PosDef
  · have hpos := hA.posDef_iff_eigenvalues_pos.1 hpd
    rw [indicator_of_mem (by exact hpd), hA.det_eq_prod_eigenvalues, hA.trace_eq_sum_eigenvalues,
      ← RCLike.ofReal_prod, ← RCLike.ofReal_sum, RCLike.ofReal_re, RCLike.ofReal_re]
    simp only [hg, indicator_of_mem (mem_Ioi.2 (hpos _)), Finset.prod_mul_distrib]
    rw [Real.finsetProd_rpow _ _ fun i _ ↦ (hpos i).le, ← Real.exp_sum, ← Finset.mul_sum, neg_mul]
  · obtain ⟨i, hi⟩ : ∃ i, hA.eigenvalues i ≤ 0 := by
      by_contra h
      simp only [not_exists, not_le] at h
      exact hpd (hA.posDef_iff_eigenvalues_pos.2 h)
    rw [indicator_of_notMem (by exact hpd), Finset.prod_eq_zero (Finset.mem_univ i) (by
      simp only [hg, indicator_of_notMem (notMem_Ioi.2 hi)]), ENNReal.ofReal_zero]

/-- **Row and column Gram eigenvalues.** The `k`-th decreasing eigenvalue of `X * Xᴴ` for an `m × n`
matrix `X` is the `k`-th decreasing eigenvalue of the Gram matrix `Xᴴ * X` of its columns for
`k < n`, and zero otherwise. -/
theorem orderedEigenvalues_rowGram_eq_dite {m : ℕ} (X : Matrix (Fin m) (Fin n) 𝕜) (k : Fin m) :
    orderedEigenvalues (rowGram X) k =
      if hk : (k : ℕ) < n then orderedEigenvalues (rowGram Xᴴ) ⟨k, hk⟩ else 0 := by
  have hG := (isHermitian_coe (rowGram X)).eigenvalues₀_congr (coe_rowGram X)
    (isHermitian_mul_conjTranspose_self X)
  have hH := (isHermitian_coe (rowGram Xᴴ)).eigenvalues₀_congr
    ((coe_rowGram Xᴴ).trans (by rw [conjTranspose_conjTranspose]))
    (isHermitian_conjTranspose_mul_self X)
  rw [orderedEigenvalues, Function.comp_apply, hG, eigenvalues₀_mul_conjTranspose_self_eq_dite]
  simp only [Fin.val_cast, Fintype.card_fin, orderedEigenvalues, Function.comp_apply, hH,
    Fin.cast_mk]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]
  {μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜))} [IsProbabilityMeasure μ]

/-- **The Laguerre ensemble of the cone of positive definite matrices.** Let `d = finrank ℝ 𝕜` and
`h = 1 + d (n - 1) / 2`. If a probability measure on the self-adjoint `n × n` matrices over `ℝ` or
`ℂ` is a multiple of `(det A) ^ a * exp (-(d / 2) tr A) d_* A` on the positive definite cone,
with `h - 1 < a`, then it is the law of `U diag(λ) U⋆`, where the decreasing vector `λ` has as its
law `n!` times the Laguerre ensemble at `β = d` with parameter `a - h` on the strictly decreasing
chamber, and the frame `U` is independent of `λ` with Haar probability law. -/
theorem eq_map_prod_haarProb_laguerreBetaEnsemble {a : ℝ} (ha : dimDivRank 𝕜 n - 1 < a) {c : ℝ≥0∞}
    (hμ : μ = c • detExpMeasure 𝕜 n a (finrank ℝ 𝕜 / 2)) :
    μ = (((n ! : ℝ≥0∞) • (laguerreBetaEnsemble (finrank ℝ 𝕜) (a - dimDivRank 𝕜 n) n).restrict
      {x | StrictAnti x}).prod (haarProb (unitaryGroup (Fin n) 𝕜))).map
        fun q ↦ selfAdjointConj q.2 (selfAdjointDiagonal q.1) := by
  have hd : (0 : ℝ) < finrank ℝ 𝕜 := by exact_mod_cast finrank_pos
  have hα : -1 < a - dimDivRank 𝕜 n := by linarith
  have hZ := laguerreBetaPartition_pos hd hα n
  rw [laguerreBetaPartition_def, laguerreBetaWeight_eq_oneBodyBetaWeight,
    ← oneBodyBetaPartition_def] at hZ
  rw [laguerreBetaEnsemble_eq_oneBodyBetaEnsemble]
  refine eq_map_prod_haarProb_oneBodyBetaEnsemble (c := c) ?_ ?_ hZ ?_
  · exact (by fun_prop : Measurable fun t : ℝ ↦
      t ^ (a - dimDivRank 𝕜 n) * rexp (-((finrank ℝ 𝕜 : ℝ) / 2) * t)).indicator measurableSet_Ioi
  · exact fun t ↦ indicator_nonneg (fun s (hs : 0 < s) ↦ by positivity) t
  · rw [hμ, detExpMeasure_eq_withDensity_coordVolume, ← withDensity_indicator
      measurableSet_setOf_posDef,
      funext (indicator_posDef_det_rpow_mul_exp_trace_eq_prod (𝕜 := 𝕜) (n := n) _ _)]

end RCLike

section Complex

variable {p ν : ℕ}

/-- **Eigenvalues and eigenvectors of a complex Gaussian Gram matrix.** For `p ≤ ν`, if the `p × ν`
matrix `X` has independent standard complex Gaussian entries, then `X * Xᴴ` has the law of
`U diag(λ) U⋆`, where the decreasing eigenvalue vector `λ` has as its law `p!` times the Laguerre
ensemble at `β = 2` with parameter `ν - p` on the strictly decreasing chamber, and the unitary frame
`U` is independent of `λ` with Haar probability law. -/
theorem map_rowGram_ginibreComplex_eq_map_prod_haarProb (hp : p ≤ ν) :
    (ginibreComplex p ν).map rowGram =
      (((p ! : ℝ≥0∞) • (laguerreBetaEnsemble 2 (ν - p) p).restrict {x | StrictAnti x}).prod
        (haarProb (unitaryGroup (Fin p) ℂ))).map
          fun q ↦ selfAdjointConj q.2 (selfAdjointDiagonal q.1) := by
  have : IsProbabilityMeasure ((ginibreComplex p ν).map rowGram) :=
    (Measure.isProbabilityMeasure_map_iff measurable_rowGram.aemeasurable).2 inferInstance
  obtain ⟨c, -, h⟩ := exists_map_rowGram_ginibreComplex_eq_smul_detExpMeasure hp
  have hpν : (p : ℝ) ≤ ν := by exact_mod_cast hp
  have hθ : (finrank ℝ ℂ : ℝ) = 2 := by rw [Complex.finrank_real_complex, Nat.cast_ofNat]
  have key := eq_map_prod_haarProb_laguerreBetaEnsemble (μ := (ginibreComplex p ν).map rowGram)
    (a := ν) (by rw [dimDivRank_complex]; linarith) (by rw [h, hθ, div_self two_ne_zero])
  rwa [hθ, dimDivRank_complex] at key

/-- **Ordered eigenvalue law of a complex Gaussian Gram matrix.** For `p ≤ ν`, if the `p × ν` matrix
`X` has independent standard complex Gaussian entries, then the decreasing eigenvalue vector of
`X * Xᴴ` has as its law `p!` times the Laguerre ensemble at `β = 2` with parameter `ν - p` on the
strictly decreasing chamber. -/
theorem map_orderedEigenvalues_rowGram_ginibreComplex (hp : p ≤ ν) :
    (ginibreComplex p ν).map (fun X ↦ orderedEigenvalues (rowGram X)) =
      (p ! : ℝ≥0∞) • (laguerreBetaEnsemble 2 (ν - p) p).restrict {x | StrictAnti x} := by
  have hpν : (p : ℝ) ≤ ν := by exact_mod_cast hp
  have := isProbabilityMeasure_laguerreBetaEnsemble two_pos (by linarith : (-1 : ℝ) < ν - p) p
  rw [← Function.comp_def, ← Measure.map_map continuous_orderedEigenvalues.measurable
    measurable_rowGram, map_rowGram_ginibreComplex_eq_map_prod_haarProb hp,
    map_orderedEigenvalues_map_selfAdjointConj_diagonal]
  exact (Measure.ae_smul_measure (ae_restrict_mem isOpen_setOf_strictAnti.measurableSet) _).mono
    fun _ hd ↦ hd.antitone

/-- **Ordered eigenvalue density of a complex Gaussian Gram matrix**, with its normalization. For
`p ≤ ν`, if the `p × ν` matrix `X` has independent standard complex Gaussian entries, then the
decreasing eigenvalue vector of `X * Xᴴ` has the density
`p! Z⁻¹ ∏ᵢ xᵢ ^ (ν - p) e^{-xᵢ} ∏_{i<j} |xᵢ - xⱼ| ^ 2` on the strictly decreasing tuples with
positive entries and zero elsewhere, where `Z = ∏_{j<p} (ν - p + j)! (j + 1)!`. -/
theorem map_orderedEigenvalues_rowGram_ginibreComplex_eq_withDensity (hp : p ≤ ν) :
    (ginibreComplex p ν).map (fun X ↦ orderedEigenvalues (rowGram X)) =
      volume.withDensity ({x : Fin p → ℝ | StrictAnti x ∧ ∀ i, 0 < x i}.indicator fun x ↦
        ENNReal.ofReal (p ! / (∏ j ∈ Finset.range p, ((ν - p + j) ! * (j + 1) ! : ℝ)) *
          (∏ i, x i ^ (ν - p) * rexp (-x i)) * ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2)) := by
  rw [map_orderedEigenvalues_rowGram_ginibreComplex hp,
    smul_restrict_setOf_strictAnti_laguerreBetaEnsemble_eq_withDensity,
    laguerreBetaPartition_beta_two_eq_prod_factorial hp]
  simp only [← Nat.cast_sub hp, rpow_natCast, rpow_two, div_self (two_ne_zero' ℝ), neg_one_mul]

/-- **Symmetric statistics of the eigenvalues of a complex Gaussian Gram matrix.** For `p ≤ ν`, a
statistic of the eigenvalues of `X * Xᴴ` that does not depend on their order has the law of the same
statistic of the Laguerre ensemble at `β = 2` with parameter `ν - p`. -/
theorem map_comp_orderedEigenvalues_rowGram_ginibreComplex (hp : p ≤ ν) {E : Type*}
    [MeasurableSpace E] {F : (Fin p → ℝ) → E} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin p)) (x : Fin p → ℝ), F (x ∘ σ) = F x) :
    (ginibreComplex p ν).map (fun X ↦ F (orderedEigenvalues (rowGram X))) =
      (laguerreBetaEnsemble 2 (ν - p) p).map F := by
  have h : Measurable fun X : Matrix (Fin p) (Fin ν) ℂ ↦ orderedEigenvalues (rowGram X) :=
    continuous_orderedEigenvalues.measurable.comp measurable_rowGram
  rw [← map_smul_restrict_setOf_strictAnti_laguerreBetaEnsemble _ _ hF hFσ,
    ← map_orderedEigenvalues_rowGram_ginibreComplex hp, Measure.map_map hF h, Function.comp_def]

/-- **The squared length of a complex Gaussian row is a Gamma variable.** For `ν ≥ 1`, the single
eigenvalue of `X * Xᴴ`, where `X` is a `1 × ν` matrix with independent standard complex Gaussian
entries, has the Gamma law of shape `ν` and rate `1`. -/
theorem map_orderedEigenvalues_rowGram_ginibreComplex_one (hν : 1 ≤ ν) :
    (ginibreComplex 1 ν).map (fun X ↦ orderedEigenvalues (rowGram X) 0) = gammaMeasure ν 1 := by
  have hν' : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  rw [map_comp_orderedEigenvalues_rowGram_ginibreComplex hν (measurable_pi_apply 0) fun σ x ↦ by
      rw [Subsingleton.elim σ 1, Equiv.Perm.coe_one, Function.comp_id],
    laguerreBetaEnsemble_one_map_eval_zero two_pos (by rw [Nat.cast_one]; linarith),
    div_self two_ne_zero, Nat.cast_one, sub_add_cancel]

/-- For a `1 × 1` matrix `X` with a standard complex Gaussian entry, the eigenvalue of `X * Xᴴ` is
exponentially distributed with rate `1`. -/
theorem map_orderedEigenvalues_rowGram_ginibreComplex_one_one :
    (ginibreComplex 1 1).map (fun X ↦ orderedEigenvalues (rowGram X) 0) = expMeasure 1 := by
  rw [map_orderedEigenvalues_rowGram_ginibreComplex_one le_rfl, expMeasure, Nat.cast_one]

/-- **Ordered eigenvalue law of a complex Gaussian Gram matrix with at most as many columns as
rows.** For `ν ≤ p`, if the `p × ν` matrix `X` has independent standard complex Gaussian entries,
then the decreasing eigenvalue vector of `X * Xᴴ` is the decreasing eigenvalue vector of the
companion `ν × ν` Gram matrix `Xᴴ * X`, which has as its law `ν!` times the Laguerre ensemble at
`β = 2` with parameter `p - ν` on the strictly decreasing chamber, followed by `p - ν` zeros. -/
theorem map_orderedEigenvalues_rowGram_ginibreComplex_of_le (hν : ν ≤ p) :
    (ginibreComplex p ν).map (fun X ↦ orderedEigenvalues (rowGram X)) =
      ((ν ! : ℝ≥0∞) • (laguerreBetaEnsemble 2 (p - ν) ν).restrict {x | StrictAnti x}).map
        fun (d : Fin ν → ℝ) (k : Fin p) ↦ if hk : (k : ℕ) < ν then d ⟨k, hk⟩ else 0 := by
  have hpad : Measurable fun (d : Fin ν → ℝ) (k : Fin p) ↦
      if hk : (k : ℕ) < ν then d ⟨k, hk⟩ else 0 :=
    .of_eval fun k ↦ by split_ifs <;> fun_prop
  have hgram : Measurable fun Y : Matrix (Fin ν) (Fin p) ℂ ↦ orderedEigenvalues (rowGram Y) :=
    continuous_orderedEigenvalues.measurable.comp measurable_rowGram
  rw [← map_orderedEigenvalues_rowGram_ginibreComplex hν, ← map_conjTranspose_ginibreComplex p ν,
    Measure.map_map hgram (by fun_prop), Measure.map_map hpad (hgram.comp (by fun_prop))]
  refine congrArg (fun f ↦ Measure.map f _) (funext fun X ↦ funext fun k ↦ ?_)
  exact orderedEigenvalues_rowGram_eq_dite X k

end Complex

end TauCeti.Probability
