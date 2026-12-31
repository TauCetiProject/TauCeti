/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.Gamma
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Laguerre.Basic
import TauCeti.Analysis.Matrix.PosDef.Measurable
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.RandomMatrices.BetaEnsemble.Eigenvalues

/-!
# The Laguerre ensemble as the eigenvalue law of a matrix Gamma law

Let `𝕜` be `ℝ` or `ℂ` and `d = finrank ℝ 𝕜`. A probability law proportional to
`(det A) ^ a * exp (-(d / 2) tr A) d_* A` on the cone of positive definite matrices over `𝕜` has a
density that is a function of the eigenvalues. This file proves that the eigenvalues form the
Laguerre ensemble at `β = d`, and that the matrix has the law of the diagonal matrix of its
decreasing eigenvalues conjugated by an independent Haar frame.

## Main results

* `TauCeti.Probability.indicator_posDef_det_rpow_mul_exp_trace_eq_prod`: the function
  `1_{A > 0} (det A) ^ α * exp (-(θ tr A))` is the product of the one-particle weights of the
  Laguerre ensemble at the eigenvalues of `A`.
* `TauCeti.Probability.eq_map_prod_haarProb_laguerreBetaEnsemble`: the law of such a matrix.

## References

* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley (1982), Section 3.2.
-/

public section

noncomputable section

open Matrix Matrix.UnitaryGroup MeasureTheory Module Real Set selfAdjoint
open scoped ComplexOrder ENNReal Nat TauCeti.SelfAdjointMatrix

namespace TauCeti.Probability

open TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}

/-- On the positive definite cone `(det A) ^ α * exp (-(θ tr A))` is the product of the weights
`t ^ α * exp (-θ t)` at the eigenvalues, and `A` is positive definite exactly when all eigenvalues
are positive. -/
theorem indicator_posDef_det_rpow_mul_exp_trace_eq_prod (α θ : ℝ)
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
  classical
  simp only [hg, indicator_apply, Fintype.prod_ite_zero, mem_ofPred_eq,
    hA.posDef_iff_eigenvalues_pos, mem_Ioi, apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
  refine ite_congr rfl (fun h ↦ ?_) fun _ ↦ rfl
  rw [hA.re_det_eq_prod_eigenvalues, hA.re_trace_eq_sum_eigenvalues, Finset.prod_mul_distrib,
    Real.finsetProd_rpow _ _ fun i _ ↦ (h i).le, ← Real.exp_sum, ← Finset.mul_sum, neg_mul]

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
  have hZ := laguerreBetaPartition_pos hd (by linarith : -1 < a - dimDivRank 𝕜 n) n
  rw [laguerreBetaPartition_eq_oneBodyBetaPartition] at hZ
  rw [laguerreBetaEnsemble_eq_oneBodyBetaEnsemble]
  refine eq_map_prod_haarProb_oneBodyBetaEnsemble (c := c) ?_ ?_ hZ ?_
  · exact (by fun_prop : Measurable fun t : ℝ ↦
      t ^ (a - dimDivRank 𝕜 n) * rexp (-((finrank ℝ 𝕜 : ℝ) / 2) * t)).indicator measurableSet_Ioi
  · exact fun t ↦ indicator_nonneg (fun s (hs : 0 < s) ↦ by positivity) t
  · rw [hμ, detExpMeasure_eq_withDensity_coordVolume, posCone_def,
      ← withDensity_indicator measurableSet_setOf_posDef_selfAdjoint,
      funext (indicator_posDef_det_rpow_mul_exp_trace_eq_prod (𝕜 := 𝕜) (n := n) _ _)]

end TauCeti.Probability
