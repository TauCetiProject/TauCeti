/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.CoordVolume
public import TauCeti.MeasureTheory.Measure.SelfAdjointMatrix.SpectralIntegration
public import TauCeti.Probability.RandomMatrices.BetaEnsemble.OneBody
import TauCeti.Topology.Order.FiniteFamily

/-!
# Self-adjoint matrices whose eigenvalues form a beta ensemble

Let `𝕜` be `ℝ` or `ℂ` and `d = finrank ℝ 𝕜`. If the law of a random self-adjoint matrix has a
density proportional to `∏ᵢ w(λᵢ)`, a product over its eigenvalues `λᵢ`, then its decreasing
eigenvalue vector `λ` is the decreasing rearrangement of the beta ensemble with exponent `β = d` and
one-particle weight `w`, and the matrix has the law of `U diag(λ) U⋆` for a Haar distributed frame
`U` independent of `λ`. The exponent `d` comes from the Jacobian of the spectral decomposition
(`TauCeti.eq_map_prod_haarProb_of_withDensity_ofReal_mul`).

The normalizing constant of the density need not be known: both sides are probability measures.

## Main results

* `TauCeti.Probability.eq_map_prod_haarProb_oneBodyBetaEnsemble`: the matrix law.
* `TauCeti.Probability.map_orderedEigenvalues_eq_smul_restrict_oneBodyBetaEnsemble`: the law of the
  ordered eigenvalues.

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

/-- **Eigenvalues and eigenvectors for a density `∏ᵢ w(λᵢ)`.** If a probability measure on the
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
  have hc : c ≠ ∞ := by
    rintro rfl
    have h1 := congrArg (· univ) hμ
    simp only [measure_univ, smul_apply, smul_eq_mul, ENNReal.top_mul'] at h1
    split_ifs at h1
    exacts [one_ne_zero h1, ENNReal.one_ne_top h1]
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

/-- **Ordered eigenvalues for a density `∏ᵢ w(λᵢ)`.** If a probability measure on the self-adjoint
matrices over `ℝ` or `ℂ` is a multiple of `∏ᵢ w(λᵢ(A)) dA`, then its decreasing eigenvalue vector
has as its law `n!` times the beta ensemble with exponent `finrank ℝ 𝕜` and one-particle weight `w`
on the strictly decreasing chamber. -/
theorem map_orderedEigenvalues_eq_smul_restrict_oneBodyBetaEnsemble (hw : Measurable w)
    (hw0 : ∀ t, 0 ≤ w t) (hZ : 0 < oneBodyBetaPartition (finrank ℝ 𝕜) w n) {c : ℝ≥0∞}
    (hμ : μ = c • (coordVolume 𝕜 n).withDensity fun A ↦
      ENNReal.ofReal (∏ i, w (orderedEigenvalues A i))) :
    μ.map orderedEigenvalues = (n ! : ℝ≥0∞) • (oneBodyBetaEnsemble (finrank ℝ 𝕜) w n).restrict
      {x | StrictAnti x} := by
  have := isProbabilityMeasure_oneBodyBetaEnsemble hw0 hZ
  rw [eq_map_prod_haarProb_oneBodyBetaEnsemble hw hw0 hZ hμ,
    map_orderedEigenvalues_map_selfAdjointConj_diagonal]
  exact (Measure.ae_smul_measure (ae_restrict_mem isOpen_setOf_strictAnti.measurableSet) _).mono
    fun _ hd ↦ hd.antitone

end TauCeti.Probability
