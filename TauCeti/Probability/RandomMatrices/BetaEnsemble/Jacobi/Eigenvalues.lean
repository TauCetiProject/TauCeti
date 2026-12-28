/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Gram.Ratio
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Jacobi.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.PosDef.Measurable
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.MatrixBeta.Basic
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Eigenvalues
import TauCeti.Topology.Order.FiniteFamily

/-!
# The Jacobi ensemble as the eigenvalue law of a matrix Beta law

Let `A` and `B` be independent random positive definite matrices over `𝕜 = ℝ` or `ℂ` with matrix
Gamma laws of the same rate. The ratio `(A + B) ^ (-1/2) * A * (A + B) ^ (-1/2)` has a matrix Beta
law (`ProbabilityTheory.HasLaw.exists_hasLaw_betaRatio_smul_detBetaMeasure`), whose density is a
function of the eigenvalues. This file proves that the eigenvalues form the Jacobi ensemble at
`β = finrank ℝ 𝕜`, and that the ratio has the law of the diagonal matrix of its decreasing
eigenvalues conjugated by an independent Haar frame.

## Main results

* `TauCeti.Probability.eq_map_prod_haarProb_jacobiBetaEnsemble`: the matrix Beta law.
* `TauCeti.Probability.hasLaw_betaRatio_map_prod_haarProb` and
  `TauCeti.Probability.hasLaw_orderedEigenvalues_betaRatio`: the law of the ratio and of its
  eigenvalues.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Section 3.3.
-/

public section

noncomputable section

open Matrix Matrix.UnitaryGroup MeasureTheory Module ProbabilityTheory Real Set selfAdjoint
open scoped ComplexOrder ENNReal Nat TauCeti.SelfAdjointMatrix

namespace TauCeti.Probability

open TauCeti.SelfAdjointMatrix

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
    simpa only [one_smul, one_mul] using hU.posDef_one_sub_smul_iff 1
  have hdet : (1 - U : Matrix (Fin n) (Fin n) 𝕜).det =
      ((∏ i, (1 - hU.eigenvalues i) : ℝ) : 𝕜) := by
    simpa using hU.det_one_sub_smul 1
  classical
  simp only [jacobiOneBodyWeight_def, indicator_apply, Fintype.prod_ite_zero, mem_ofPred_eq,
    hU.posDef_iff_eigenvalues_pos, hlt, ← forall_and, mem_Ioo, apply_ite ENNReal.ofReal,
    ENNReal.ofReal_zero]
  refine ite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
  rw [hdet, RCLike.ofReal_re, hU.re_det_eq_prod_eigenvalues, Finset.prod_mul_distrib,
    Real.finsetProd_rpow _ _ fun i _ ↦ (h i).1.le,
    Real.finsetProd_rpow _ _ fun i _ ↦ sub_nonneg.2 (h i).2.le]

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
  rw [hμ, detBetaMeasure_def,
    ← withDensity_indicator measurableSet_setOf_posDef_and_one_sub_selfAdjoint,
    funext (indicator_det_rpow_mul_det_one_sub_rpow_eq_prod (𝕜 := 𝕜) (n := n) _ _)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A B : Ω → selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜)} {a b θ : ℝ} {c₁ c₂ : ℝ≥0∞}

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
  obtain ⟨c, h⟩ := hA.exists_hasLaw_betaRatio_smul_detBetaMeasure hB hAB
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

end TauCeti.Probability
