/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.OneBody

/-!
# Self-adjoint matrices whose eigenvalues form a beta ensemble

Let `𝕜` be `ℝ` or `ℂ` and `d = finrank ℝ 𝕜`, and let `w : ℝ → ℝ` be a measurable nonnegative
function such that the beta ensemble with exponent `β = d` and one-particle weight `w` has a
positive partition function. If the law of a random self-adjoint matrix has a density proportional
to `∏ᵢ w(λᵢ)`, a product over its eigenvalues `λᵢ`, then its decreasing eigenvalue vector `λ` is the
decreasing rearrangement of this ensemble, and the matrix has the law of `U diag(λ) U⋆` for a Haar
distributed frame `U` independent of `λ`. The exponent `d` comes from the Jacobian of the spectral
decomposition (`TauCeti.eq_map_prod_haarProb_of_withDensity_ofReal_mul`).

The partition function must be positive, but its value is not needed. The normalizing constant of
the matrix density need not be known either: both sides are probability measures.

## Main result

* `TauCeti.Probability.eq_map_prod_haarProb_oneBodyBetaEnsemble`: the law of such a matrix.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), proof of Theorem 2.5.2.
-/

public section

noncomputable section

open Matrix MeasureTheory Module Set UnitaryGroup selfAdjoint
open scoped ENNReal Nat TauCeti.SelfAdjointMatrix

namespace TauCeti.Probability

open TauCeti.SelfAdjointMatrix (coordVolume coordVolume_def)

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n : ℕ} {w : ℝ → ℝ}
  {μ : Measure (selfAdjoint.submodule ℝ (Matrix (Fin n) (Fin n) 𝕜))} [IsProbabilityMeasure μ]

/-- **Eigenvalues and eigenvectors for a density `∏ᵢ w(λᵢ)`.** Let `w` be measurable and nonnegative
with a positive partition function at the exponent `finrank ℝ 𝕜`. If a probability measure on the
self-adjoint matrices over `ℝ` or `ℂ` is a multiple of `∏ᵢ w(λᵢ(A)) dA`, then it is the law of
`U diag(λ) U⋆`, where the decreasing vector `λ` has as its law `n!` times the beta ensemble with
exponent `finrank ℝ 𝕜` and one-particle weight `w` on the strictly decreasing chamber, and the
frame `U` is independent of `λ` with Haar probability law. -/
theorem eq_map_prod_haarProb_oneBodyBetaEnsemble (hw : Measurable w) (hw0 : ∀ t, 0 ≤ w t)
    (hZ : 0 < oneBodyBetaPartition (finrank ℝ 𝕜) w n) {c : ℝ≥0∞}
    (hμ : μ = c • (coordVolume 𝕜 n).withDensity fun A ↦
      ENNReal.ofReal (∏ i, w (orderedEigenvalues A i))) :
    μ = (((n ! : ℝ≥0∞) • (oneBodyBetaEnsemble (finrank ℝ 𝕜) w n).restrict
      {x | StrictAnti x}).prod (haarProb (unitaryGroup (Fin n) 𝕜))).map
        fun q ↦ selfAdjointConj q.2 (selfAdjointDiagonal q.1) := by
  have := isProbabilityMeasure_oneBodyBetaEnsemble hw0 hZ
  -- An infinite multiple of a measure has total mass `0` or `∞`, not `1`.
  have h1 := congrArg (· univ) hμ.symm
  simp only [measure_univ, smul_apply, smul_eq_mul] at h1
  have hc : c ≠ ∞ := (ENNReal.lt_top_of_mul_ne_top_left (h1.trans_ne ENNReal.one_ne_top)
    (right_ne_zero_of_mul_eq_one h1)).ne
  set k : ℝ≥0∞ := ENNReal.ofReal (2 ^ (-(finrank ℝ 𝕜 * (n : ℝ) * ((n : ℝ) - 1) / 4))) with hk
  have hck : c * k ≠ ∞ := ENNReal.mul_ne_top hc ENNReal.ofReal_ne_top
  refine eq_map_prod_haarProb_of_withDensity_ofReal_mul (w := fun d ↦ ∏ i, w (d i))
    (Finset.measurable_prod _ fun i _ ↦ hw.comp (measurable_pi_apply i))
    (K := (c * k).toReal) ENNReal.toReal_nonneg hZ ?_ ?_
    (oneBodyBetaEnsemble_setOf_strictAnti (finrank ℝ 𝕜) w n)
  · rw [hμ, coordVolume_def, withDensity_smul_measure, smul_smul, ← hk, ← withDensity_smul' _ _ hck]
    refine congrArg _ (funext fun A ↦ ?_)
    rw [Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hck]
  · simp only [oneBodyBetaEnsemble_def, oneBodyBetaWeight_def, Real.rpow_natCast]

end TauCeti.Probability
