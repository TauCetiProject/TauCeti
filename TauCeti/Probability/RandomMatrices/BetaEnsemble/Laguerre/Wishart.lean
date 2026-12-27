/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Gram
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Wishart.Agreement
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Gram
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Normalization
import TauCeti.Probability.RandomMatrices.Ginibre.Invariant
import TauCeti.Topology.Order.FiniteFamily

/-!
# Eigenvalues of Wishart matrices

The eigenvalues of a real Wishart matrix form the Laguerre beta ensemble at `β = 1`, the Laguerre
orthogonal ensemble. Precisely, for a dimension `p` and a real degree `ν > p - 1`, the decreasing
eigenvalue vector of the nonsingular Wishart law `nonsingularWishartMeasure ν 1`, whose density
against Lebesgue measure on symmetric matrices is proportional to
`(det A) ^ ((ν - p - 1) / 2) exp (-tr A / 2)` on the positive-definite cone, has the density

`p! Z⁻¹ ∏ᵢ xᵢ ^ ((ν - p - 1) / 2) e^{-xᵢ / 2} ∏_{i<j} |xᵢ - xⱼ|`

on the positive strictly decreasing chamber, where
`Z = TauCeti.Probability.laguerreBetaPartition 1 ((ν - p - 1) / 2) p` is the explicit Gamma product
`2 ^ (ν p / 2) ∏_{j<p} Γ((ν - j) / 2) Γ(1 + (j + 1) / 2) / Γ(3 / 2)`. Moreover the matrix is
`U diag(λ) Uᵀ` for a decreasing eigenvalue vector `λ` with this law and an independent orthogonal
frame `U` with Haar probability law. For a natural degree `ν ≥ p` the Wishart law is the law of
the Gram matrix `X Xᵀ` of a real `p × ν` matrix `X` with independent standard Gaussian entries,
so these are the eigenvalue laws of Gaussian Gram matrices.

For a natural degree `ν ≤ p` the eigenvalues of `X Xᵀ` can be read off the companion `ν × ν` Gram
matrix `Xᵀ X`, and `Xᵀ` is again a matrix of independent standard Gaussian entries, with the
dimensions exchanged. So the decreasing eigenvalue vector of `X Xᵀ` is the decreasing eigenvalue
vector of `Xᵀ X`, whose law is `ν!` times the Laguerre ensemble at `β = 1` with parameter
`(p - ν - 1) / 2` on the strictly decreasing chamber, followed by `p - ν` deterministic zeros. For
`ν < p` this makes `X Xᵀ` singular; for `ν = p` there are no zeros and the two descriptions agree.

In the nonsingular case `ν > p - 1`, every statistic of the eigenvalues that does not depend on
their order has the law of the same statistic of the Laguerre ensemble on `p` particles. In the
companion description for `ν ≤ p`, such a statistic is evaluated at the padded vector above: the
`ν` companion eigenvalues followed by `p - ν` zeros. For `p = 1` the single eigenvalue has the `χ²`
law `TauCeti.Probability.chiSquaredMeasure ν` with `ν` degrees of freedom.

The Wishart law of scale `1` is a multiple of the matrix Gamma law
`(det A) ^ (ν / 2) * exp (-tr A / 2) d_* A`
(`TauCeti.Probability.nonsingularWishartMeasure_one_eq_smul_detExpMeasure`), so its eigenvalue law
is the case `𝕜 = ℝ` of `TauCeti.Probability.eq_map_prod_haarProb_laguerreBetaEnsemble`.

## Main results

* `TauCeti.Probability.nonsingularWishartMeasure_one_eq_smul_detExpMeasure`: the Wishart law of
  scale `1` as a matrix Gamma law, with its constant.
* `TauCeti.Probability.nonsingularWishartMeasure_one_eq_map_prod_haarProb`: the Wishart law is
  the law of `U diag(λ) Uᵀ` with independent ordered eigenvalues `λ` and Haar frame `U`.
* `TauCeti.Probability.map_orderedEigenvalues_nonsingularWishartMeasure_one`: the ordered
  eigenvalue law is `p!` times the Laguerre ensemble at `β = 1` on the decreasing chamber.
* `TauCeti.Probability.map_orderedEigenvalues_nonsingularWishartMeasure_one_eq_withDensity`: the
  ordered eigenvalue density with the explicit normalization.
* `TauCeti.Probability.map_comp_orderedEigenvalues_nonsingularWishartMeasure_one`: symmetric
  statistics of the eigenvalues have the law of the same statistic of the Laguerre ensemble.
* `TauCeti.Probability.map_orderedEigenvalues_wishartGramMeasure_one` and
  `TauCeti.Probability.map_orderedEigenvalues_wishartGram_columns_ginibreReal`: the same for the
  Gram sum of `ν ≥ p` independent standard Gaussian vectors, and for `X Xᵀ` with `X` a real
  Ginibre matrix.
* `TauCeti.Probability.map_orderedEigenvalues_wishartGram_columns_ginibreReal_of_le` and
  `TauCeti.Probability.map_orderedEigenvalues_wishartGramMeasure_one_of_le`: for `ν ≤ p`, the
  ordered eigenvalue law is `ν!` times the Laguerre ensemble at `β = 1` on `ν` particles with
  parameter `(p - ν - 1) / 2` on the decreasing chamber, followed by `p - ν` zeros.
* `TauCeti.Probability.map_orderedEigenvalues_nonsingularWishartMeasure_one_eval_zero`: for
  `p = 1` the eigenvalue has the `χ²` law with `ν` degrees of freedom.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), proof of Theorem 2.5.2 (the spectral change of variables).
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Theorem 3.2.18.
-/

public section

noncomputable section

open MeasureTheory Matrix Matrix.UnitaryGroup Module ProbabilityTheory Real Set selfAdjoint
open scoped ENNReal Nat TauCeti.SelfAdjointMatrix

namespace TauCeti.Probability

open TauCeti.SelfAdjointMatrix

variable {p : ℕ}

/-- The Wishart law of degree `ν > p - 1` and scale `1` is the matrix Gamma law
`(det A) ^ (ν / 2) * exp (-tr A / 2) d_* A` divided by `2 ^ (ν p / 2) Γ_p(ν / 2)`. -/
theorem nonsingularWishartMeasure_one_eq_smul_detExpMeasure {ν : ℝ} (hν : (p : ℝ) - 1 < ν) :
    nonsingularWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ) =
      ENNReal.ofReal ((2 : ℝ) ^ (ν * p / 2) * multivariateGamma p (ν / 2))⁻¹ •
        detExpMeasure ℝ p (ν / 2) (1 / 2) := by
  have hK : 0 < multivariateGamma p (ν / 2) := multivariateGamma_pos (by linarith)
  rw [nonsingularWishartMeasure_of_posDef PosDef.one hν, detExpMeasure_eq_withDensity_coordVolume,
    coordVolume_real, ← withDensity_indicator measurableSet_setOf_posDef,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine congrArg _ (funext fun A ↦ ?_)
  rw [Pi.smul_apply, smul_eq_mul, nonsingularWishartPDF_def]
  by_cases hA : (A : Matrix (Fin p) (Fin p) ℝ).PosDef
  · rw [indicator_of_mem (by exact hA), ← ENNReal.ofReal_mul (by positivity),
      nonsingularWishartPDFReal_of_posDef _ _ hA, inv_one, one_mul, det_one, one_rpow, mul_one,
      dimDivRank_real, div_eq_inv_mul, RCLike.re_to_real, RCLike.re_to_real,
      show (ν - p - 1) / 2 = ν / 2 - ((p : ℝ) + 1) / 2 by ring, neg_div, one_div_mul_eq_div]
  · rw [indicator_of_notMem (by exact hA), nonsingularWishartPDFReal_of_not_posDef _ _ hA,
      ENNReal.ofReal_zero, mul_zero]

/-- **Eigenvalues and eigenvectors of a Wishart matrix**. For `ν > p - 1`, the Wishart law of
degree `ν` and scale `1` is the law of `U diag(λ) Uᵀ`, where the decreasing eigenvalue vector `λ`
has `p!` times the Laguerre ensemble at `β = 1` with parameter `(ν - p - 1) / 2` on the strictly
decreasing chamber as its law and the orthogonal frame `U` is independent of `λ` with Haar
probability law. -/
theorem nonsingularWishartMeasure_one_eq_map_prod_haarProb {ν : ℝ} (hν : (p : ℝ) - 1 < ν) :
    nonsingularWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ) =
      (((p ! : ℝ≥0∞) • (laguerreBetaEnsemble 1 ((ν - p - 1) / 2) p).restrict
        {x | StrictAnti x}).prod (haarProb (orthogonalGroup (Fin p) ℝ))).map
          fun q ↦ selfAdjointConj q.2 (selfAdjointDiagonal q.1) := by
  have := isProbabilityMeasure_nonsingularWishartMeasure PosDef.one hν
  have h := eq_map_prod_haarProb_laguerreBetaEnsemble
    (μ := nonsingularWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ)) (a := ν / 2)
    (by rw [dimDivRank_real]; linarith)
    (by rw [nonsingularWishartMeasure_one_eq_smul_detExpMeasure hν, finrank_self, Nat.cast_one])
  rwa [finrank_self, Nat.cast_one, dimDivRank_real,
    show ν / 2 - ((p : ℝ) + 1) / 2 = (ν - p - 1) / 2 by ring] at h

/-- **Ordered eigenvalue law of a Wishart matrix**. For `ν > p - 1`, the decreasing eigenvalue
vector of the Wishart law of degree `ν` and scale `1` has `p!` times the Laguerre ensemble at
`β = 1` with parameter `(ν - p - 1) / 2` on the strictly decreasing chamber as its law: its density
is `p! Z⁻¹ ∏ᵢ xᵢ ^ ((ν - p - 1) / 2) e^{-xᵢ / 2} ∏_{i<j} |xᵢ - xⱼ|` on the positive part of the
chamber, with `Z = TauCeti.Probability.laguerreBetaPartition 1 ((ν - p - 1) / 2) p`. -/
theorem map_orderedEigenvalues_nonsingularWishartMeasure_one {ν : ℝ} (hν : (p : ℝ) - 1 < ν) :
    (nonsingularWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ)).map orderedEigenvalues =
      (p ! : ℝ≥0∞) • (laguerreBetaEnsemble 1 ((ν - p - 1) / 2) p).restrict {x | StrictAnti x} := by
  rw [nonsingularWishartMeasure_one_eq_map_prod_haarProb hν,
    map_orderedEigenvalues_map_selfAdjointConj_diagonal]
  exact (Measure.ae_smul_measure (ae_restrict_mem isOpen_setOf_strictAnti.measurableSet) _).mono
    fun _ hd ↦ hd.antitone

/-- **Ordered eigenvalue density of a Wishart matrix** with the explicit Gamma-product
normalization. For `ν > p - 1`, the decreasing eigenvalue vector of the Wishart law of degree `ν`
and scale `1` has the density `p! Z⁻¹ ∏ᵢ xᵢ ^ ((ν - p - 1) / 2) e^{-xᵢ / 2} ∏_{i<j} |xᵢ - xⱼ|` on
the strictly decreasing tuples with positive entries and zero elsewhere, where
`Z = 2 ^ (ν p / 2) ∏_{j<p} Γ((ν - j) / 2) Γ(1 + (j + 1) / 2) / Γ(3 / 2)`. -/
theorem map_orderedEigenvalues_nonsingularWishartMeasure_one_eq_withDensity {ν : ℝ}
    (hν : (p : ℝ) - 1 < ν) :
    (nonsingularWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ)).map orderedEigenvalues =
      volume.withDensity ({x : Fin p → ℝ | StrictAnti x ∧ ∀ i, 0 < x i}.indicator fun x ↦
        ENNReal.ofReal (p ! / (2 ^ (ν * p / 2) * ∏ j ∈ Finset.range p,
            Real.Gamma ((ν - j) / 2) * Real.Gamma (1 + (j + 1) / 2) / Real.Gamma (3 / 2)) *
          (∏ i, x i ^ ((ν - p - 1) / 2) * rexp (-(1 / 2) * x i)) *
            ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j|)) := by
  rw [map_orderedEigenvalues_nonsingularWishartMeasure_one hν,
    smul_restrict_setOf_strictAnti_laguerreBetaEnsemble_eq_withDensity,
    laguerreBetaPartition_beta_one_eq_prod_Gamma hν]
  simp only [rpow_one]

/-- **Symmetric statistics of the eigenvalues of a Wishart matrix**. For `ν > p - 1`, a statistic
of the eigenvalues that does not depend on their order has, under the Wishart law of degree `ν`
and scale `1`, the law of the same statistic of the Laguerre ensemble at `β = 1` with parameter
`(ν - p - 1) / 2`. -/
theorem map_comp_orderedEigenvalues_nonsingularWishartMeasure_one {ν : ℝ} (hν : (p : ℝ) - 1 < ν)
    {X : Type*} [MeasurableSpace X] {F : (Fin p → ℝ) → X} (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin p)) (x : Fin p → ℝ), F (x ∘ σ) = F x) :
    (nonsingularWishartMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ)).map (F ∘ orderedEigenvalues) =
      (laguerreBetaEnsemble 1 ((ν - p - 1) / 2) p).map F := by
  rw [← Measure.map_map hF continuous_orderedEigenvalues.measurable,
    map_orderedEigenvalues_nonsingularWishartMeasure_one hν,
    map_smul_restrict_setOf_strictAnti_laguerreBetaEnsemble _ _ hF hFσ]

/-- **Ordered eigenvalue law of a Gaussian Gram matrix**. For a natural degree `ν ≥ p`, the
decreasing eigenvalue vector of the Gram sum of `ν` independent standard Gaussian vectors of
`ℝᵖ` has `p!` times the Laguerre ensemble at `β = 1` with parameter `(ν - p - 1) / 2` on the
strictly decreasing chamber as its law. -/
theorem map_orderedEigenvalues_wishartGramMeasure_one {ν : ℕ} (hp : p ≤ ν) :
    (wishartGramMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ)).map orderedEigenvalues =
      (p ! : ℝ≥0∞) • (laguerreBetaEnsemble 1 ((ν - p - 1) / 2) p).restrict {x | StrictAnti x} := by
  rw [wishartGramMeasure_eq_nonsingularWishartMeasure PosDef.one hp,
    map_orderedEigenvalues_nonsingularWishartMeasure_one]
  have : (p : ℝ) ≤ ν := by exact_mod_cast hp
  linarith

/-- **Eigenvalues of `X Xᵀ` for a real Ginibre matrix `X`**. For `p ≤ ν`, if the `p × ν` matrix `X`
has independent standard Gaussian entries, then the decreasing eigenvalue vector of the Gram
matrix `X Xᵀ`, the Gram sum of the columns of `X`, has `p!` times the Laguerre ensemble at `β = 1`
with parameter `(ν - p - 1) / 2` on the strictly decreasing chamber as its law. -/
theorem map_orderedEigenvalues_wishartGram_columns_ginibreReal {ν : ℕ} (hp : p ≤ ν) :
    (ginibreReal p ν).map (fun X ↦ orderedEigenvalues (wishartGram fun j ↦ WithLp.toLp 2 fun i ↦
      X i j)) =
      (p ! : ℝ≥0∞) • (laguerreBetaEnsemble 1 ((ν - p - 1) / 2) p).restrict {x | StrictAnti x} := by
  rw [← map_orderedEigenvalues_wishartGramMeasure_one hp, ← map_wishartGram_columns_ginibreReal,
    Measure.map_map continuous_orderedEigenvalues.measurable measurable_wishartGram_columns]
  rfl

/-- The Gram sum of the columns of a real matrix `X` is `X Xᵀ`, the Gram matrix of its rows. -/
theorem wishartGram_columns_eq_rowGram {ν : ℕ} (X : Matrix (Fin p) (Fin ν) ℝ) :
    (wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ X i j) = rowGram X :=
  Subtype.ext <| by
    rw [coe_wishartGram_columns, coe_rowGram, conjTranspose_eq_transpose_of_trivial]

/-- **Ordered eigenvalue law of a Gaussian Gram matrix with at most as many columns as rows**. For
`ν ≤ p`, if the `p × ν` matrix `X` has independent standard Gaussian entries, then the decreasing
eigenvalue vector of `X Xᵀ` is the decreasing eigenvalue vector of the companion `ν × ν` Gram
matrix `Xᵀ X`, which has `ν!` times the Laguerre ensemble at `β = 1` with parameter
`(p - ν - 1) / 2` on the strictly decreasing chamber as its law, followed by `p - ν` deterministic
zeros. For `ν < p` the matrix `X Xᵀ` is singular. -/
theorem map_orderedEigenvalues_wishartGram_columns_ginibreReal_of_le {ν : ℕ} (hν : ν ≤ p) :
    (ginibreReal p ν).map (fun X ↦ orderedEigenvalues (wishartGram fun j ↦ WithLp.toLp 2 fun i ↦
      X i j)) =
      ((ν ! : ℝ≥0∞) • (laguerreBetaEnsemble 1 ((p - ν - 1) / 2) ν).restrict
        {x | StrictAnti x}).map fun (d : Fin ν → ℝ) (k : Fin p) ↦
          if hk : (k : ℕ) < ν then d ⟨k, hk⟩ else 0 := by
  have hpad : Measurable fun (d : Fin ν → ℝ) (k : Fin p) ↦
      if hk : (k : ℕ) < ν then d ⟨k, hk⟩ else 0 :=
    .of_eval fun k ↦ by split_ifs <;> fun_prop
  have hgram : Measurable fun Y : Matrix (Fin ν) (Fin p) ℝ ↦
      orderedEigenvalues (wishartGram fun j ↦ WithLp.toLp 2 fun i ↦ Y i j) :=
    continuous_orderedEigenvalues.measurable.comp measurable_wishartGram_columns
  rw [← map_orderedEigenvalues_wishartGram_columns_ginibreReal hν, ← map_transpose_ginibreReal p ν,
    Measure.map_map hgram (by fun_prop), Measure.map_map hpad (hgram.comp (by fun_prop))]
  refine congrArg (fun f ↦ Measure.map f _) (funext fun X ↦ funext fun k ↦ ?_)
  simp only [Function.comp_apply, wishartGram_columns_eq_rowGram]
  exact orderedEigenvalues_rowGram_eq_dite X k

/-- **Ordered eigenvalue law of a Wishart matrix of degree at most the dimension**. For a natural
degree `ν ≤ p`, the decreasing eigenvalue vector of the Gram sum of `ν` independent standard
Gaussian vectors of `ℝᵖ` is `ν!` times the Laguerre ensemble at `β = 1` with parameter
`(p - ν - 1) / 2` on the strictly decreasing chamber, the law of its first `ν` eigenvalues,
followed by `p - ν` deterministic zeros. For `ν < p` the matrix is singular. -/
theorem map_orderedEigenvalues_wishartGramMeasure_one_of_le {ν : ℕ} (hν : ν ≤ p) :
    (wishartGramMeasure ν (1 : Matrix (Fin p) (Fin p) ℝ)).map orderedEigenvalues =
      ((ν ! : ℝ≥0∞) • (laguerreBetaEnsemble 1 ((p - ν - 1) / 2) ν).restrict
        {x | StrictAnti x}).map fun (d : Fin ν → ℝ) (k : Fin p) ↦
          if hk : (k : ℕ) < ν then d ⟨k, hk⟩ else 0 := by
  rw [← map_orderedEigenvalues_wishartGram_columns_ginibreReal_of_le hν,
    ← map_wishartGram_columns_ginibreReal,
    Measure.map_map continuous_orderedEigenvalues.measurable measurable_wishartGram_columns]
  rfl

/-- **A one-dimensional Wishart matrix is `χ²`**. For `ν > 0`, the single eigenvalue of the
`1 × 1` Wishart law of degree `ν` and scale `1` has the `χ²` law with `ν` degrees of freedom. -/
theorem map_orderedEigenvalues_nonsingularWishartMeasure_one_eval_zero {ν : ℝ} (hν : 0 < ν) :
    (nonsingularWishartMeasure ν (1 : Matrix (Fin 1) (Fin 1) ℝ)).map
        (fun A ↦ orderedEigenvalues A 0) = chiSquaredMeasure ν := by
  have h := map_comp_orderedEigenvalues_nonsingularWishartMeasure_one (p := 1) (ν := ν)
    (by simpa using hν) (measurable_pi_apply 0) fun σ x ↦ by
      rw [Subsingleton.elim σ 1, Equiv.Perm.coe_one, Function.comp_id]
  rw [show (fun A ↦ orderedEigenvalues A 0) = (fun x : Fin 1 → ℝ ↦ x 0) ∘ orderedEigenvalues
    from rfl, h, laguerreBetaEnsemble_one_map_eval_zero one_pos (by norm_num; linarith),
    chiSquaredMeasure_eq_gammaMeasure hν]
  congr 1
  push_cast
  ring

end TauCeti.Probability
