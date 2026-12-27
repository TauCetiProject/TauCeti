/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.GramRatio
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Jacobi.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.MeasureTheory.Measure.Prod.Map
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Eigenvalues
import TauCeti.Probability.RandomMatrices.Ginibre.Gram
import TauCeti.Topology.Order.FiniteFamily

/-!
# The Jacobi ensemble as the eigenvalue law of a ratio of Gaussian Gram matrices

Let `X` and `Y` be independent `p × m₁` and `p × m₂` matrices with independent standard Gaussian
entries, real or complex, with `p ≤ m₁` and `p ≤ m₂`, and let `A = X * Xᴴ` and `B = Y * Yᴴ`. This
file proves that the eigenvalues of the ratio

`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)`

form a Jacobi ensemble on `(0, 1)`. In the real case `β = 1` and the parameters are
`(m₁ - p - 1) / 2` and `(m₂ - p - 1) / 2`; in the complex case `β = 2` and the parameters are
`m₁ - p` and `m₂ - p`. The ordered eigenvalues have an explicit density, normalized by Gamma
functions in the real case and by factorials in the complex case. The eigenvectors are independent
of the eigenvalues and have Haar law, and the ratio is independent of the sum `A + B`.

The Gram matrices have matrix Gamma laws with the same rate, and the change of variables
`TauCeti.SelfAdjointMatrix.map_betaRatio_add_prod_detExpMeasure` turns their product into the
product of a matrix Beta law and a matrix Gamma law. The matrix Beta law is a function of the
eigenvalues, so its eigenvalues form a beta ensemble. These steps are the same over `ℝ` and `ℂ` and
are proved for both, with `β = finrank ℝ 𝕜`, for arbitrary matrix Gamma laws with parameters above
the critical value.

## Main results

* `TauCeti.Probability.indepFun_betaRatio_add`,
  `TauCeti.Probability.exists_hasLaw_betaRatio_smul_detBetaMeasure`,
  `TauCeti.Probability.hasLaw_betaRatio_map_prod_haarProb` and
  `TauCeti.Probability.hasLaw_orderedEigenvalues_betaRatio`: the ratio of two independent matrix
  Gamma variables, its independence of the sum, its law and its eigenvalues.
* `TauCeti.Probability.indepFun_betaRatio_rowGram_add_ginibreReal` and
  `TauCeti.Probability.hasLaw_betaRatio_rowGram_ginibreReal`: the ratio of real Gaussian Gram
  matrices is independent of their sum, and its law.
* `TauCeti.Probability.hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal` and
  `TauCeti.Probability.hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal_withDensity`: the law
  of its ordered eigenvalues and their density.
* `TauCeti.Probability.hasLaw_comp_orderedEigenvalues_betaRatio_rowGram_ginibreReal`: symmetric
  statistics.
* `TauCeti.Probability.hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal_one`: for `p = 1` the
  ratio has the law `Beta(m₁ / 2, m₂ / 2)`.

The complex versions have `ginibreComplex` in place of `ginibreReal`; for `p = 1` the law is
`Beta(m₁, m₂)`.

## References

* P. J. Forrester, *Log-Gases and Random Matrices*, Princeton University Press (2010), Chapter 3.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Section 3.3.
-/

public section

noncomputable section

open Matrix Matrix.UnitaryGroup MeasureTheory Module ProbabilityTheory Real Set selfAdjoint
open scoped ComplexOrder ENNReal Nat TauCeti.SelfAdjointMatrix

namespace TauCeti.Probability

open TauCeti.SelfAdjointMatrix

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- For self-adjoint `U`, the conditions `0 < U` and `U < 1` say that all eigenvalues of `U` lie in
`(0, 1)`, and `(det U) ^ a * (det (1 - U)) ^ b` is the product of the weights `t ^ a (1 - t) ^ b` at
the eigenvalues. -/
private theorem indicator_det_rpow_mul_det_one_sub_rpow_eq_prod (a b : ℝ)
    (U : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)) :
    {U : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) |
      (U : Matrix (Fin n) (Fin n) 𝕜).PosDef ∧ (1 - U : Matrix (Fin n) (Fin n) 𝕜).PosDef}.indicator
        (fun U ↦ ENNReal.ofReal (RCLike.re (U : Matrix (Fin n) (Fin n) 𝕜).det ^ a *
          RCLike.re (1 - U : Matrix (Fin n) (Fin n) 𝕜).det ^ b)) U =
      ENNReal.ofReal (∏ i, jacobiOneBodyWeight a b (orderedEigenvalues U i)) := by
  have hU := isHermitian_coe U
  rw [← hU.apply_eigenvalues_eq (F := fun d : Fin n → ℝ ↦ ∏ i, jacobiOneBodyWeight a b (d i))
    fun σ x ↦ Equiv.prod_comp σ fun i ↦ jacobiOneBodyWeight a b (x i)]
  have hlt : (1 - U : Matrix (Fin n) (Fin n) 𝕜).PosDef ↔ ∀ i, hU.eigenvalues i < 1 := by
    rw [← one_smul ℝ (1 : Matrix (Fin n) (Fin n) 𝕜), hU.posDef_smul_one_sub_iff]
    exact ⟨fun h i ↦ h _, fun h i ↦ by simpa using h (Fintype.equivOfCardEq (Fintype.card_fin _) i)⟩
  have hdet : (1 - U : Matrix (Fin n) (Fin n) 𝕜).det =
      ((∏ i, (1 - hU.eigenvalues i) : ℝ) : 𝕜) := by
    have h := Matrix.eval_charpoly (U : Matrix (Fin n) (Fin n) 𝕜) 1
    rw [map_one, hU.charpoly_eq, Polynomial.eval_prod] at h
    simpa using h.symm
  by_cases hmem : ∀ i, hU.eigenvalues i ∈ Ioo (0 : ℝ) 1
  · rw [indicator_of_mem (by exact ⟨hU.posDef_iff_eigenvalues_pos.2 fun i ↦ (hmem i).1,
      hlt.2 fun i ↦ (hmem i).2⟩), hdet, hU.det_eq_prod_eigenvalues, ← RCLike.ofReal_prod,
      RCLike.ofReal_re, RCLike.ofReal_re, Finset.prod_congr rfl fun i _ ↦
      jacobiOneBodyWeight_of_mem (hmem i), Finset.prod_mul_distrib,
      Real.finsetProd_rpow _ _ fun i _ ↦ (hmem i).1.le,
      Real.finsetProd_rpow _ _ fun i _ ↦ sub_nonneg.2 (hmem i).2.le]
  · obtain ⟨i, hi⟩ := not_forall.1 hmem
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (jacobiOneBodyWeight_of_notMem hi),
      ENNReal.ofReal_zero, indicator_of_notMem]
    exact fun h ↦ hmem fun j ↦ ⟨hU.posDef_iff_eigenvalues_pos.1 h.1 j, hlt.1 h.2 j⟩

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

/-- **The Jacobi ensemble of the matrix Beta law.** Let `d = finrank ℝ 𝕜` and
`h = 1 + d (n - 1) / 2`. If a probability measure on the self-adjoint `n × n` matrices over `ℝ` or
`ℂ` is a multiple of `(det U) ^ (a - h) * (det (1 - U)) ^ (b - h) dU` on `0 < U < 1`, with
`h - 1 < a` and `h - 1 < b`, then it is the law of `V diag(λ) V⋆`, where the decreasing vector `λ`
has as its law `n!` times the Jacobi ensemble at `β = d` with parameters `a - h` and `b - h` on the
strictly decreasing chamber, and the frame `V` is independent of `λ` with Haar probability law. -/
theorem eq_map_prod_haarProb_jacobiBetaEnsemble
    {μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜))} [IsProbabilityMeasure μ]
    {a b : ℝ} (ha : dimDivRank 𝕜 n - 1 < a) (hb : dimDivRank 𝕜 n - 1 < b) {c : ℝ≥0∞}
    (hμ : μ = c • detBetaMeasure 𝕜 n a b) :
    μ = (((n ! : ℝ≥0∞) • (jacobiBetaEnsemble (finrank ℝ 𝕜) (a - dimDivRank 𝕜 n)
      (b - dimDivRank 𝕜 n) n).restrict {x | StrictAnti x}).prod
        (haarProb (unitaryGroup (Fin n) 𝕜))).map
          fun q ↦ selfAdjointConj q.2 (selfAdjointDiagonal q.1) := by
  have hZ := jacobiBetaPartition_pos (β := finrank ℝ 𝕜) (a := a - dimDivRank 𝕜 n)
    (b := b - dimDivRank 𝕜 n) (Nat.cast_nonneg _) (by linarith) (by linarith) n
  rw [jacobiBetaPartition_def] at hZ
  rw [jacobiBetaEnsemble_def]
  refine eq_map_prod_haarProb_oneBodyBetaEnsemble (c := c) (measurable_jacobiOneBodyWeight _ _)
    (jacobiOneBodyWeight_nonneg _ _) hZ ?_
  rw [hμ, detBetaMeasure_def, ← withDensity_indicator measurableSet_setOf_posDef_and_one_sub,
    funext (indicator_det_rpow_mul_det_one_sub_rpow_eq_prod (𝕜 := 𝕜) (n := n) _ _)]

section Ratio

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A B : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)} {a b θ : ℝ} {c₁ c₂ : ℝ≥0∞}

/-- The joint law of the ratio and the sum of two independent positive definite matrices whose laws
are multiples of `detExpMeasure 𝕜 n a θ` and `detExpMeasure 𝕜 n b θ`. -/
private theorem map_betaRatio_prodMk_add_eq_smul_prod
    (hA : HasLaw A (c₁ • detExpMeasure 𝕜 n a θ) P) (hB : HasLaw B (c₂ • detExpMeasure 𝕜 n b θ) P)
    (hAB : IndepFun A B P) :
    P.map (fun ω ↦ (betaRatio (A ω) (B ω), A ω + B ω)) =
      (c₁ * c₂) • (detBetaMeasure 𝕜 n a b).prod (detExpMeasure 𝕜 n (a + b) θ) := by
  have hφ : Measurable fun p : selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) ×
      selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜) ↦ (betaRatio p.1 p.2, p.1 + p.2) :=
    measurable_betaRatio.prodMk (measurable_fst.add measurable_snd)
  have h := AEMeasurable.map_map_of_aemeasurable (μ := P) hφ.aemeasurable
    (hA.aemeasurable.prodMk hB.aemeasurable)
  rw [(indepFun_iff_map_prod_eq_prod_map_map hA.aemeasurable hB.aemeasurable).1 hAB, hA.map_eq,
    hB.map_eq, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
    Measure.map_smul _ hφ.aemeasurable, map_betaRatio_add_prod_detExpMeasure] at h
  exact h.symm

/-- **The ratio is independent of the sum.** Let `A` and `B` be independent random positive definite
matrices over `ℝ` or `ℂ` whose laws are proportional to `(det A) ^ a * exp (-θ tr A) d_* A` and
`(det B) ^ b * exp (-θ tr B) d_* B`, with the same `θ`. Then
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` is independent of `A + B`. -/
theorem indepFun_betaRatio_add (hA : HasLaw A (c₁ • detExpMeasure 𝕜 n a θ) P)
    (hB : HasLaw B (c₂ • detExpMeasure 𝕜 n b θ) P) (hAB : IndepFun A B P) :
    IndepFun (fun ω ↦ betaRatio (A ω) (B ω)) (fun ω ↦ A ω + B ω) P := by
  have hR : AEMeasurable (fun ω ↦ betaRatio (A ω) (B ω)) P :=
    measurable_betaRatio.comp_aemeasurable (hA.aemeasurable.prodMk hB.aemeasurable)
  have hS : AEMeasurable (fun ω ↦ A ω + B ω) P := hA.aemeasurable.add hB.aemeasurable
  have : IsProbabilityMeasure (P.map fun ω ↦ (betaRatio (A ω) (B ω), A ω + B ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hR.prodMk hS)).2 inferInstance
  have hfst : (P.map fun ω ↦ (betaRatio (A ω) (B ω), A ω + B ω)).map Prod.fst =
      P.map fun ω ↦ betaRatio (A ω) (B ω) :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hR.prodMk hS)
  have hsnd : (P.map fun ω ↦ (betaRatio (A ω) (B ω), A ω + B ω)).map Prod.snd =
      P.map fun ω ↦ A ω + B ω :=
    AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hR.prodMk hS)
  have h := Measure.eq_prod_map_fst_map_snd_of_eq_smul_prod
    (map_betaRatio_prodMk_add_eq_smul_prod hA hB hAB)
  rw [hfst, hsnd] at h
  exact (indepFun_iff_map_prod_eq_prod_map_map hR hS).2 h

/-- **The matrix Beta law of the ratio, up to normalization.** Let `A` and `B` be independent random
positive definite matrices over `ℝ` or `ℂ` whose laws are proportional to
`(det A) ^ a * exp (-θ tr A) d_* A` and `(det B) ^ b * exp (-θ tr B) d_* B`, with the same `θ`. Then
the law of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` is a multiple of
`(det U) ^ (a - h) * (det (1 - U)) ^ (b - h) dU` on `0 < U < 1`, where `h = dimDivRank 𝕜 n`. -/
theorem exists_hasLaw_betaRatio_smul_detBetaMeasure (hA : HasLaw A (c₁ • detExpMeasure 𝕜 n a θ) P)
    (hB : HasLaw B (c₂ • detExpMeasure 𝕜 n b θ) P) (hAB : IndepFun A B P) :
    ∃ c : ℝ≥0∞, HasLaw (fun ω ↦ betaRatio (A ω) (B ω)) (c • detBetaMeasure 𝕜 n a b) P := by
  have hR : AEMeasurable (fun ω ↦ betaRatio (A ω) (B ω)) P :=
    measurable_betaRatio.comp_aemeasurable (hA.aemeasurable.prodMk hB.aemeasurable)
  have hS : AEMeasurable (fun ω ↦ A ω + B ω) P := hA.aemeasurable.add hB.aemeasurable
  have hfst : (P.map fun ω ↦ (betaRatio (A ω) (B ω), A ω + B ω)).map Prod.fst =
      P.map fun ω ↦ betaRatio (A ω) (B ω) :=
    AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hR.prodMk hS)
  rw [map_betaRatio_prodMk_add_eq_smul_prod hA hB hAB,
    Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, smul_smul] at hfst
  exact ⟨_, hR, hfst.symm⟩

/-- **Eigenvalues and eigenvectors of the ratio.** Let `A` and `B` be independent random positive
definite `n × n` matrices over `ℝ` or `ℂ` whose laws are proportional to
`(det A) ^ a * exp (-θ tr A) d_* A` and `(det B) ^ b * exp (-θ tr B) d_* B`, with the same `θ` and
with `a` and `b` larger than `h - 1`, where `d = finrank ℝ 𝕜` and `h = 1 + d (n - 1) / 2`. Then
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has the law of `V diag(λ) V⋆`, where the decreasing vector
`λ` has as its law `n!` times the Jacobi ensemble at `β = d` with parameters `a - h` and `b - h` on
the strictly decreasing chamber, and the frame `V` is independent of `λ` with Haar probability
law. -/
theorem hasLaw_betaRatio_map_prod_haarProb (ha : dimDivRank 𝕜 n - 1 < a)
    (hb : dimDivRank 𝕜 n - 1 < b) (hA : HasLaw A (c₁ • detExpMeasure 𝕜 n a θ) P)
    (hB : HasLaw B (c₂ • detExpMeasure 𝕜 n b θ) P) (hAB : IndepFun A B P) :
    HasLaw (fun ω ↦ betaRatio (A ω) (B ω))
      ((((n ! : ℝ≥0∞) • (jacobiBetaEnsemble (finrank ℝ 𝕜) (a - dimDivRank 𝕜 n)
        (b - dimDivRank 𝕜 n) n).restrict {x | StrictAnti x}).prod
          (haarProb (unitaryGroup (Fin n) 𝕜))).map
            fun q ↦ selfAdjointConj q.2 (selfAdjointDiagonal q.1)) P := by
  obtain ⟨c, h⟩ := exists_hasLaw_betaRatio_smul_detBetaMeasure hA hB hAB
  have : IsProbabilityMeasure (P.map fun ω ↦ betaRatio (A ω) (B ω)) :=
    (Measure.isProbabilityMeasure_map_iff h.aemeasurable).2 inferInstance
  exact ⟨h.aemeasurable, eq_map_prod_haarProb_jacobiBetaEnsemble ha hb h.map_eq⟩

/-- **Ordered eigenvalue law of the ratio.** Let `A` and `B` be independent random positive definite
`n × n` matrices over `ℝ` or `ℂ` whose laws are proportional to `(det A) ^ a * exp (-θ tr A) d_* A`
and `(det B) ^ b * exp (-θ tr B) d_* B`, with the same `θ` and with `a` and `b` larger than `h - 1`,
where `d = finrank ℝ 𝕜` and `h = 1 + d (n - 1) / 2`. Then the decreasing eigenvalue vector of
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has as its law `n!` times the Jacobi ensemble at `β = d`
with parameters `a - h` and `b - h` on the strictly decreasing chamber. -/
theorem hasLaw_orderedEigenvalues_betaRatio (ha : dimDivRank 𝕜 n - 1 < a)
    (hb : dimDivRank 𝕜 n - 1 < b) (hA : HasLaw A (c₁ • detExpMeasure 𝕜 n a θ) P)
    (hB : HasLaw B (c₂ • detExpMeasure 𝕜 n b θ) P) (hAB : IndepFun A B P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (A ω) (B ω)))
      ((n ! : ℝ≥0∞) • (jacobiBetaEnsemble (finrank ℝ 𝕜) (a - dimDivRank 𝕜 n)
        (b - dimDivRank 𝕜 n) n).restrict {x | StrictAnti x}) P := by
  have := isProbabilityMeasure_jacobiBetaEnsemble (β := finrank ℝ 𝕜) (a := a - dimDivRank 𝕜 n)
    (b := b - dimDivRank 𝕜 n) (Nat.cast_nonneg _) (by linarith) (by linarith) n
  refine HasLaw.fun_comp ⟨continuous_orderedEigenvalues.measurable.aemeasurable, ?_⟩
    (hasLaw_betaRatio_map_prod_haarProb ha hb hA hB hAB)
  exact map_orderedEigenvalues_map_selfAdjointConj_diagonal <|
    (Measure.ae_smul_measure (ae_restrict_mem isOpen_setOf_strictAnti.measurableSet) _).mono
      fun _ hd ↦ hd.antitone

end Ratio

end RCLike

section Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p m₁ m₂ : ℕ}
  {X : Ω → Matrix (Fin p) (Fin m₁) ℝ} {Y : Ω → Matrix (Fin p) (Fin m₂) ℝ}

/-- The law of the Gram matrix of the rows of a real Ginibre matrix, up to normalization. -/
private theorem exists_hasLaw_rowGram_ginibreReal {m : ℕ} {Z : Ω → Matrix (Fin p) (Fin m) ℝ}
    (h : p ≤ m) (hZ : HasLaw Z (ginibreReal p m) P) :
    ∃ c : ℝ≥0∞, HasLaw (fun ω ↦ rowGram (Z ω)) (c • detExpMeasure ℝ p (m / 2) (1 / 2)) P := by
  obtain ⟨c, -, hc⟩ := exists_map_rowGram_ginibreReal_eq_smul_detExpMeasure h
  exact ⟨c, HasLaw.fun_comp ⟨measurable_rowGram.aemeasurable, hc⟩ hZ⟩

/-- The Jacobi parameter of a real Gram matrix with `m` columns. -/
private theorem div_two_sub_dimDivRank_real (m p : ℕ) :
    (m : ℝ) / 2 - dimDivRank ℝ p = (m - p - 1) / 2 := by
  rw [dimDivRank_real]
  ring

/-- For `p ≤ m` the shape `m / 2` of a real Gram matrix is in the range of the Jacobi ensemble. -/
private theorem dimDivRank_real_sub_one_lt {m : ℕ} (h : p ≤ m) :
    dimDivRank ℝ p - 1 < (m : ℝ) / 2 := by
  have h' : (p : ℝ) ≤ m := by exact_mod_cast h
  rw [dimDivRank_real]
  linarith

/-- **The ratio of real Gaussian Gram matrices is independent of their sum.** Let `p ≤ m₁` and
`p ≤ m₂`, let `X` and `Y` be independent `p × m₁` and `p × m₂` matrices with independent standard
Gaussian entries, and put `A = X * Xᵀ` and `B = Y * Yᵀ`. Then
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` is independent of `A + B`. -/
theorem indepFun_betaRatio_rowGram_add_ginibreReal (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreReal p m₁) P) (hY : HasLaw Y (ginibreReal p m₂) P)
    (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ betaRatio (rowGram (X ω)) (rowGram (Y ω)))
      (fun ω ↦ rowGram (X ω) + rowGram (Y ω)) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨c₁, hA⟩ := exists_hasLaw_rowGram_ginibreReal h₁ hX
  obtain ⟨c₂, hB⟩ := exists_hasLaw_rowGram_ginibreReal h₂ hY
  exact indepFun_betaRatio_add hA hB (hXY.comp measurable_rowGram measurable_rowGram)

/-- **Eigenvalues and eigenvectors of the ratio of real Gaussian Gram matrices.** Let `p ≤ m₁` and
`p ≤ m₂`, let `X` and `Y` be independent `p × m₁` and `p × m₂` matrices with independent standard
Gaussian entries, and put `A = X * Xᵀ` and `B = Y * Yᵀ`. Then
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has the law of `V diag(λ) Vᵀ`, where the decreasing vector
`λ` has as its law `p!` times the Jacobi ensemble at `β = 1` with parameters `(m₁ - p - 1) / 2` and
`(m₂ - p - 1) / 2` on the strictly decreasing chamber, and the orthogonal frame `V` is independent
of `λ` with Haar probability law. -/
theorem hasLaw_betaRatio_rowGram_ginibreReal (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreReal p m₁) P) (hY : HasLaw Y (ginibreReal p m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ betaRatio (rowGram (X ω)) (rowGram (Y ω)))
      ((((p ! : ℝ≥0∞) • (jacobiBetaEnsemble 1 ((m₁ - p - 1) / 2) ((m₂ - p - 1) / 2) p).restrict
        {x | StrictAnti x}).prod (haarProb (unitaryGroup (Fin p) ℝ))).map
          fun q ↦ selfAdjointConj q.2 (selfAdjointDiagonal q.1)) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨c₁, hA⟩ := exists_hasLaw_rowGram_ginibreReal h₁ hX
  obtain ⟨c₂, hB⟩ := exists_hasLaw_rowGram_ginibreReal h₂ hY
  have h := hasLaw_betaRatio_map_prod_haarProb (dimDivRank_real_sub_one_lt h₁)
    (dimDivRank_real_sub_one_lt h₂) hA hB (hXY.comp measurable_rowGram measurable_rowGram)
  rwa [finrank_self, Nat.cast_one, div_two_sub_dimDivRank_real, div_two_sub_dimDivRank_real] at h

/-- **The Jacobi ensemble at `β = 1` as an eigenvalue law.** Let `p ≤ m₁` and `p ≤ m₂`, let `X` and
`Y` be independent `p × m₁` and `p × m₂` matrices with independent standard Gaussian entries, and
put `A = X * Xᵀ` and `B = Y * Yᵀ`. Then the decreasing eigenvalue vector of
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has as its law `p!` times the Jacobi ensemble at `β = 1`
with parameters `(m₁ - p - 1) / 2` and `(m₂ - p - 1) / 2` on the strictly decreasing chamber. -/
theorem hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreReal p m₁) P) (hY : HasLaw Y (ginibreReal p m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω))))
      ((p ! : ℝ≥0∞) • (jacobiBetaEnsemble 1 ((m₁ - p - 1) / 2) ((m₂ - p - 1) / 2) p).restrict
        {x | StrictAnti x}) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨c₁, hA⟩ := exists_hasLaw_rowGram_ginibreReal h₁ hX
  obtain ⟨c₂, hB⟩ := exists_hasLaw_rowGram_ginibreReal h₂ hY
  have h := hasLaw_orderedEigenvalues_betaRatio (dimDivRank_real_sub_one_lt h₁)
    (dimDivRank_real_sub_one_lt h₂) hA hB (hXY.comp measurable_rowGram measurable_rowGram)
  rwa [finrank_self, Nat.cast_one, div_two_sub_dimDivRank_real, div_two_sub_dimDivRank_real] at h

/-- **The eigenvalue density of the ratio of real Gaussian Gram matrices**, with its normalization.
Let `p ≤ m₁` and `p ≤ m₂`, let `X` and `Y` be independent `p × m₁` and `p × m₂` matrices with
independent standard Gaussian entries, and put `A = X * Xᵀ` and `B = Y * Yᵀ`. Then the decreasing
eigenvalue vector of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has the density
`p! Z⁻¹ ∏ᵢ xᵢ ^ ((m₁ - p - 1) / 2) (1 - xᵢ) ^ ((m₂ - p - 1) / 2) ∏_{i<j} |xᵢ - xⱼ|` on the strictly
decreasing tuples with entries in `(0, 1)` and zero elsewhere, where
`Z = ∏_{j<p} Γ((m₁ - j) / 2) Γ((m₂ - j) / 2) Γ(1 + (j + 1) / 2) / (Γ((m₁ + m₂ - j) / 2) Γ(3 / 2))`.
-/
theorem hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal_withDensity (h₁ : p ≤ m₁)
    (h₂ : p ≤ m₂) (hX : HasLaw X (ginibreReal p m₁) P) (hY : HasLaw Y (ginibreReal p m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω))))
      (volume.withDensity ({x : Fin p → ℝ | StrictAnti x ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1}.indicator
        fun x ↦ ENNReal.ofReal (p ! / (∏ j ∈ Finset.range p, Real.Gamma ((m₁ - j) / 2) *
          Real.Gamma ((m₂ - j) / 2) * Real.Gamma (1 + (j + 1) / 2) /
            (Real.Gamma ((m₁ + m₂ - j) / 2) * Real.Gamma (3 / 2))) *
          (∏ i, x i ^ (((m₁ : ℝ) - p - 1) / 2) * (1 - x i) ^ (((m₂ : ℝ) - p - 1) / 2)) *
            ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j|))) P := by
  have h₁' : (p : ℝ) ≤ m₁ := by exact_mod_cast h₁
  have h₂' : (p : ℝ) ≤ m₂ := by exact_mod_cast h₂
  have h := hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal h₁ h₂ hX hY hXY
  rw [smul_restrict_setOf_strictAnti_jacobiBetaEnsemble_eq_withDensity,
    jacobiBetaPartition_beta_one_eq_prod_Gamma (by linarith) (by linarith)] at h
  simpa only [rpow_one] using h

/-- **Symmetric statistics of the eigenvalues of the ratio of real Gaussian Gram matrices.** Let
`p ≤ m₁` and `p ≤ m₂`, let `X` and `Y` be independent `p × m₁` and `p × m₂` matrices with
independent standard Gaussian entries, and put `A = X * Xᵀ` and `B = Y * Yᵀ`. A statistic of the
eigenvalues of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` that does not depend on their order has the
law of the same statistic of the Jacobi ensemble at `β = 1` with parameters `(m₁ - p - 1) / 2` and
`(m₂ - p - 1) / 2`. -/
theorem hasLaw_comp_orderedEigenvalues_betaRatio_rowGram_ginibreReal (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreReal p m₁) P) (hY : HasLaw Y (ginibreReal p m₂) P)
    (hXY : IndepFun X Y P) {E : Type*} [MeasurableSpace E] {F : (Fin p → ℝ) → E}
    (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin p)) (x : Fin p → ℝ), F (x ∘ σ) = F x) :
    HasLaw (fun ω ↦ F (orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω)))))
      ((jacobiBetaEnsemble 1 ((m₁ - p - 1) / 2) ((m₂ - p - 1) / 2) p).map F) P :=
  HasLaw.fun_comp
    ⟨hF.aemeasurable, map_smul_restrict_setOf_strictAnti_jacobiBetaEnsemble _ _ _ hF hFσ⟩
    (hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal h₁ h₂ hX hY hXY)

/-- **The one-dimensional ratio is a Beta variable.** Let `m₁, m₂ ≥ 1` and let `X` and `Y` be
independent `1 × m₁` and `1 × m₂` matrices with independent standard Gaussian entries. Then the
single eigenvalue of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)`, where `A = X * Xᵀ` and `B = Y * Yᵀ`,
has the law `Beta(m₁ / 2, m₂ / 2)`. -/
theorem hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreReal_one
    {X : Ω → Matrix (Fin 1) (Fin m₁) ℝ} {Y : Ω → Matrix (Fin 1) (Fin m₂) ℝ} (h₁ : 1 ≤ m₁)
    (h₂ : 1 ≤ m₂) (hX : HasLaw X (ginibreReal 1 m₁) P) (hY : HasLaw Y (ginibreReal 1 m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω))) 0)
      (betaMeasure (m₁ / 2) (m₂ / 2)) P := by
  have h₁' : (1 : ℝ) ≤ m₁ := by exact_mod_cast h₁
  have h₂' : (1 : ℝ) ≤ m₂ := by exact_mod_cast h₂
  have h := hasLaw_comp_orderedEigenvalues_betaRatio_rowGram_ginibreReal h₁ h₂ hX hY hXY
    (measurable_pi_apply 0) fun σ x ↦ by
      rw [Subsingleton.elim σ 1, Equiv.Perm.coe_one, Function.comp_id]
  rw [jacobiBetaEnsemble_one_map_eval_zero _ (by rw [Nat.cast_one]; linarith)
    (by rw [Nat.cast_one]; linarith), Nat.cast_one,
    show ((m₁ : ℝ) - 1 - 1) / 2 + 1 = m₁ / 2 by ring,
    show ((m₂ : ℝ) - 1 - 1) / 2 + 1 = m₂ / 2 by ring] at h
  exact h

end Real

section Complex

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p m₁ m₂ : ℕ}
  {X : Ω → Matrix (Fin p) (Fin m₁) ℂ} {Y : Ω → Matrix (Fin p) (Fin m₂) ℂ}

/-- The law of the Gram matrix of the rows of a complex Ginibre matrix, up to normalization. -/
private theorem exists_hasLaw_rowGram_ginibreComplex {m : ℕ} {Z : Ω → Matrix (Fin p) (Fin m) ℂ}
    (h : p ≤ m) (hZ : HasLaw Z (ginibreComplex p m) P) :
    ∃ c : ℝ≥0∞, HasLaw (fun ω ↦ rowGram (Z ω)) (c • detExpMeasure ℂ p m 1) P := by
  obtain ⟨c, -, hc⟩ := exists_map_rowGram_ginibreComplex_eq_smul_detExpMeasure h
  exact ⟨c, HasLaw.fun_comp ⟨measurable_rowGram.aemeasurable, hc⟩ hZ⟩

/-- For `p ≤ m` the shape `m` of a complex Gram matrix is in the range of the Jacobi ensemble. -/
private theorem dimDivRank_complex_sub_one_lt {m : ℕ} (h : p ≤ m) :
    dimDivRank ℂ p - 1 < (m : ℝ) := by
  have h' : (p : ℝ) ≤ m := by exact_mod_cast h
  rw [dimDivRank_complex]
  linarith

/-- **The ratio of complex Gaussian Gram matrices is independent of their sum.** Let `p ≤ m₁` and
`p ≤ m₂`, let `X` and `Y` be independent `p × m₁` and `p × m₂` matrices with independent standard
complex Gaussian entries, and put `A = X * Xᴴ` and `B = Y * Yᴴ`. Then
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` is independent of `A + B`. -/
theorem indepFun_betaRatio_rowGram_add_ginibreComplex (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreComplex p m₁) P) (hY : HasLaw Y (ginibreComplex p m₂) P)
    (hXY : IndepFun X Y P) :
    IndepFun (fun ω ↦ betaRatio (rowGram (X ω)) (rowGram (Y ω)))
      (fun ω ↦ rowGram (X ω) + rowGram (Y ω)) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨c₁, hA⟩ := exists_hasLaw_rowGram_ginibreComplex h₁ hX
  obtain ⟨c₂, hB⟩ := exists_hasLaw_rowGram_ginibreComplex h₂ hY
  exact indepFun_betaRatio_add hA hB (hXY.comp measurable_rowGram measurable_rowGram)

/-- **Eigenvalues and eigenvectors of the ratio of complex Gaussian Gram matrices.** Let `p ≤ m₁`
and `p ≤ m₂`, let `X` and `Y` be independent `p × m₁` and `p × m₂` matrices with independent
standard complex Gaussian entries, and put `A = X * Xᴴ` and `B = Y * Yᴴ`. Then
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has the law of `V diag(λ) Vᴴ`, where the decreasing vector
`λ` has as its law `p!` times the Jacobi ensemble at `β = 2` with parameters `m₁ - p` and `m₂ - p`
on the strictly decreasing chamber, and the unitary frame `V` is independent of `λ` with Haar
probability law. -/
theorem hasLaw_betaRatio_rowGram_ginibreComplex (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreComplex p m₁) P) (hY : HasLaw Y (ginibreComplex p m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ betaRatio (rowGram (X ω)) (rowGram (Y ω)))
      ((((p ! : ℝ≥0∞) • (jacobiBetaEnsemble 2 (m₁ - p) (m₂ - p) p).restrict
        {x | StrictAnti x}).prod (haarProb (unitaryGroup (Fin p) ℂ))).map
          fun q ↦ selfAdjointConj q.2 (selfAdjointDiagonal q.1)) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨c₁, hA⟩ := exists_hasLaw_rowGram_ginibreComplex h₁ hX
  obtain ⟨c₂, hB⟩ := exists_hasLaw_rowGram_ginibreComplex h₂ hY
  have h := hasLaw_betaRatio_map_prod_haarProb (dimDivRank_complex_sub_one_lt h₁)
    (dimDivRank_complex_sub_one_lt h₂) hA hB (hXY.comp measurable_rowGram measurable_rowGram)
  rwa [Complex.finrank_real_complex, Nat.cast_ofNat, dimDivRank_complex] at h

/-- **The Jacobi ensemble at `β = 2` as an eigenvalue law.** Let `p ≤ m₁` and `p ≤ m₂`, let `X` and
`Y` be independent `p × m₁` and `p × m₂` matrices with independent standard complex Gaussian
entries, and put `A = X * Xᴴ` and `B = Y * Yᴴ`. Then the decreasing eigenvalue vector of
`(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has as its law `p!` times the Jacobi ensemble at `β = 2`
with parameters `m₁ - p` and `m₂ - p` on the strictly decreasing chamber. -/
theorem hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreComplex (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreComplex p m₁) P) (hY : HasLaw Y (ginibreComplex p m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω))))
      ((p ! : ℝ≥0∞) • (jacobiBetaEnsemble 2 (m₁ - p) (m₂ - p) p).restrict
        {x | StrictAnti x}) P := by
  have := hX.isProbabilityMeasure
  obtain ⟨c₁, hA⟩ := exists_hasLaw_rowGram_ginibreComplex h₁ hX
  obtain ⟨c₂, hB⟩ := exists_hasLaw_rowGram_ginibreComplex h₂ hY
  have h := hasLaw_orderedEigenvalues_betaRatio (dimDivRank_complex_sub_one_lt h₁)
    (dimDivRank_complex_sub_one_lt h₂) hA hB (hXY.comp measurable_rowGram measurable_rowGram)
  rwa [Complex.finrank_real_complex, Nat.cast_ofNat, dimDivRank_complex] at h

/-- **The eigenvalue density of the ratio of complex Gaussian Gram matrices**, with its
normalization. Let `p ≤ m₁` and `p ≤ m₂`, let `X` and `Y` be independent `p × m₁` and `p × m₂`
matrices with independent standard complex Gaussian entries, and put `A = X * Xᴴ` and `B = Y * Yᴴ`.
Then the decreasing eigenvalue vector of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has the density
`p! Z⁻¹ ∏ᵢ xᵢ ^ (m₁ - p) (1 - xᵢ) ^ (m₂ - p) ∏_{i<j} |xᵢ - xⱼ| ^ 2` on the strictly decreasing
tuples with entries in `(0, 1)` and zero elsewhere, where
`Z = ∏_{j<p} (m₁ - p + j)! (m₂ - p + j)! (j + 1)! / (m₁ + m₂ - p + j)!`. -/
theorem hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreComplex_withDensity (h₁ : p ≤ m₁)
    (h₂ : p ≤ m₂) (hX : HasLaw X (ginibreComplex p m₁) P) (hY : HasLaw Y (ginibreComplex p m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω))))
      (volume.withDensity ({x : Fin p → ℝ | StrictAnti x ∧ ∀ i, x i ∈ Ioo (0 : ℝ) 1}.indicator
        fun x ↦ ENNReal.ofReal (p ! / (∏ j ∈ Finset.range p,
          ((m₁ - p + j) ! * (m₂ - p + j) ! * (j + 1) ! / (m₁ + m₂ - p + j) ! : ℝ)) *
          (∏ i, x i ^ (m₁ - p) * (1 - x i) ^ (m₂ - p)) *
            ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ 2))) P := by
  have h := hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreComplex h₁ h₂ hX hY hXY
  rw [smul_restrict_setOf_strictAnti_jacobiBetaEnsemble_eq_withDensity,
    jacobiBetaPartition_beta_two_eq_prod_factorial h₁ h₂] at h
  simpa only [← Nat.cast_sub h₁, ← Nat.cast_sub h₂, rpow_natCast, rpow_two] using h

/-- **Symmetric statistics of the eigenvalues of the ratio of complex Gaussian Gram matrices.** Let
`p ≤ m₁` and `p ≤ m₂`, let `X` and `Y` be independent `p × m₁` and `p × m₂` matrices with
independent standard complex Gaussian entries, and put `A = X * Xᴴ` and `B = Y * Yᴴ`. A statistic of
the eigenvalues of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` that does not depend on their order has
the law of the same statistic of the Jacobi ensemble at `β = 2` with parameters `m₁ - p` and
`m₂ - p`. -/
theorem hasLaw_comp_orderedEigenvalues_betaRatio_rowGram_ginibreComplex (h₁ : p ≤ m₁) (h₂ : p ≤ m₂)
    (hX : HasLaw X (ginibreComplex p m₁) P) (hY : HasLaw Y (ginibreComplex p m₂) P)
    (hXY : IndepFun X Y P) {E : Type*} [MeasurableSpace E] {F : (Fin p → ℝ) → E}
    (hF : Measurable F)
    (hFσ : ∀ (σ : Equiv.Perm (Fin p)) (x : Fin p → ℝ), F (x ∘ σ) = F x) :
    HasLaw (fun ω ↦ F (orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω)))))
      ((jacobiBetaEnsemble 2 (m₁ - p) (m₂ - p) p).map F) P :=
  HasLaw.fun_comp
    ⟨hF.aemeasurable, map_smul_restrict_setOf_strictAnti_jacobiBetaEnsemble _ _ _ hF hFσ⟩
    (hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreComplex h₁ h₂ hX hY hXY)

/-- **The one-dimensional ratio is a Beta variable.** Let `m₁, m₂ ≥ 1` and let `X` and `Y` be
independent `1 × m₁` and `1 × m₂` matrices with independent standard complex Gaussian entries. Then
the single eigenvalue of `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)`, where `A = X * Xᴴ` and
`B = Y * Yᴴ`, has the law `Beta(m₁, m₂)`. -/
theorem hasLaw_orderedEigenvalues_betaRatio_rowGram_ginibreComplex_one
    {X : Ω → Matrix (Fin 1) (Fin m₁) ℂ} {Y : Ω → Matrix (Fin 1) (Fin m₂) ℂ} (h₁ : 1 ≤ m₁)
    (h₂ : 1 ≤ m₂) (hX : HasLaw X (ginibreComplex 1 m₁) P) (hY : HasLaw Y (ginibreComplex 1 m₂) P)
    (hXY : IndepFun X Y P) :
    HasLaw (fun ω ↦ orderedEigenvalues (betaRatio (rowGram (X ω)) (rowGram (Y ω))) 0)
      (betaMeasure m₁ m₂) P := by
  have h₁' : (1 : ℝ) ≤ m₁ := by exact_mod_cast h₁
  have h₂' : (1 : ℝ) ≤ m₂ := by exact_mod_cast h₂
  have h := hasLaw_comp_orderedEigenvalues_betaRatio_rowGram_ginibreComplex h₁ h₂ hX hY hXY
    (measurable_pi_apply 0) fun σ x ↦ by
      rw [Subsingleton.elim σ 1, Equiv.Perm.coe_one, Function.comp_id]
  rwa [jacobiBetaEnsemble_one_map_eval_zero _ (by rw [Nat.cast_one]; linarith)
    (by rw [Nat.cast_one]; linarith), Nat.cast_one, sub_add_cancel, sub_add_cancel] at h

end Complex

end TauCeti.Probability
