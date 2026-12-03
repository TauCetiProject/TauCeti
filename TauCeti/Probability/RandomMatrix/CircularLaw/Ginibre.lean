/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.CircularLaw
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.Hermitization
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.HasLaw
import TauCeti.Probability.RandomMatrices.Ginibre.Frobenius
import TauCeti.Probability.RandomMatrices.Ginibre.SmallSingularValues
import TauCeti.Probability.RandomMatrix.CircularLaw.SingularValueLaw

/-!
# The circular law for complex Ginibre matrices

Let `X n` be an `(n + 1) × (n + 1)` complex Ginibre matrix, whose entries are independent
standard proper complex Gaussians, for every `n`, all on one probability space and with any
coupling between different sizes. Almost surely the empirical eigenvalue measures of
`X n / √(n + 1)` converge weakly to the circular law, the uniform probability measure on the
unit disc.

The proof is Girko's hermitization,
`Matrix.ae_tendsto_eigenvalueMeasure_of_ae_ae_tendsto_singularValueMeasure`. At every shift `z`
the singular-value measures of `X n / √(n + 1) - z • 1` converge almost surely to a deterministic
law whose logarithmic integral is the logarithmic potential of the circular law at `z`
(`TauCeti.Probability.exists_ae_tendsto_singularValueMeasure_of_hasLaw`). The normalized squared
Frobenius norms tend to one almost surely
(`TauCeti.Probability.ae_tendsto_frobenius_norm_sq_div_sq_ginibreComplex`), which controls the
large singular values. The logarithmic tails at zero vanish almost surely
(`TauCeti.Probability.ae_log_tail_zero_singularValueMeasure_shifted_ginibreComplex`), which
controls the small ones.

## Main results

* `TauCeti.Probability.ae_tendsto_eigenvalueMeasure_ginibreComplex`: the almost-sure circular law
  for complex Ginibre matrices.

## References

* C. Bordenave and D. Chafaï, *Around the circular law*, Probab. Surv. 9 (2012), 1–89,
  Lemma 4.3 and §4.2. Their Theorem 3.5 proves the same statement by another route, from the
  explicit eigenvalue density of the complex Ginibre ensemble.
* T. Tao, V. Vu, and M. Krishnapur, *Random matrices: universality of ESDs and the circular law*,
  Ann. Probab. 38 (2010), https://arxiv.org/abs/0807.4898.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.Frobenius NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **The circular law for complex Ginibre matrices.** Let `X n` be an `(n + 1) × (n + 1)`
complex Ginibre matrix for every `n`, all on one probability space. Almost surely the empirical
eigenvalue measures of `X n / √(n + 1)` converge weakly to the circular law. The matrices of
different sizes may be dependent. -/
theorem ae_tendsto_eigenvalueMeasure_ginibreComplex
    {X : (n : ℕ) → Ω → Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ}
    (hX : ∀ n, HasLaw (X n) (ginibreComplex (n + 1) (n + 1)) P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n : ℕ ↦ (Complex.ofReal ((Real.sqrt (n + 1))⁻¹) • X n ω).eigenvalueMeasure) atTop
      (𝓝 (⟨circularLaw, inferInstance⟩ : ProbabilityMeasure ℂ)) := by
  have := (hX 0).isProbabilityMeasure
  -- The entry arrays have the product law of standard proper complex Gaussians.
  let Y (n : ℕ) (ω : Ω) (ij : Fin (n + 1) × Fin (n + 1)) : ℂ := X n ω ij.1 ij.2
  have hY (n : ℕ) : HasLaw (Y n) (Measure.pi fun _ ↦ properComplexGaussianScalar) P := by
    obtain ⟨hind, hlaw⟩ := hasLaw_ginibreComplex_iff.1 (hX n)
    exact hasLaw_pi_iff.2 ⟨hind, fun ij ↦ hlaw ij.1 ij.2⟩
  have hshift (n : ℕ) (ω : Ω) (z : ℂ) :
      (-(z • 1) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).addInvSqrtCardSmulEntries (Y n ω) =
        Complex.ofReal ((Real.sqrt (n + 1))⁻¹) • X n ω - z • 1 := by
    ext i j
    simp [Y, Complex.real_smul, sub_eq_neg_add]
  have hXm (n : ℕ) : AEMeasurable (fun ω ↦ Complex.ofReal ((Real.sqrt (n + 1))⁻¹) • X n ω) P :=
    (measurable_const_smul _).comp_aemeasurable (hX n).aemeasurable
  refine ae_tendsto_eigenvalueMeasure_of_ae_ae_tendsto_singularValueMeasure hXm
    integrable_posLog_norm_circularLaw ?_ ?_ ?_
  · -- Large singular values: the normalized squared Frobenius norms are eventually below `2`.
    filter_upwards [ae_tendsto_frobenius_norm_sq_div_sq_ginibreComplex hX] with ω hω
    refine ⟨2, ?_⟩
    filter_upwards [hω.eventually (gt_mem_nhds one_lt_two)] with n hn
    have hc : ‖Complex.ofReal ((Real.sqrt (n + 1))⁻¹)‖ ^ 2 = ((n : ℝ) + 1)⁻¹ := by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
        Real.sq_sqrt (by positivity)]
    rw [norm_smul, mul_pow, hc, Fintype.card_fin, Nat.cast_add_one, NNReal.coe_ofNat]
    calc ((n : ℝ) + 1)⁻¹ * ‖X n ω‖ ^ 2 / ((n : ℝ) + 1) = ‖X n ω‖ ^ 2 / ((n : ℝ) + 1) ^ 2 := by
          field_simp
      _ ≤ 2 := hn.le
  · -- Singular-value laws converge to a limit whose logarithmic integral is the potential.
    refine ae_of_all _ fun z ↦ ?_
    obtain ⟨ν, -, hlog, hlim⟩ := exists_ae_tendsto_singularValueMeasure_of_hasLaw hY
      (by simpa using integral_pow_mul_conj_pow_properComplexGaussianScalar 1 0)
      (by simpa using integral_pow_mul_conj_pow_properComplexGaussianScalar 2 0)
      integral_norm_sq_properComplexGaussianScalar z
    filter_upwards [hlim] with ω hω
    exact ⟨ν, by simpa only [hshift] using hω, hlog⟩
  · -- Small singular values: the logarithmic tails at zero vanish.
    refine ae_of_all _ fun z ↦ ?_
    simpa only [neg_add_eq_sub] using
      ae_log_tail_zero_singularValueMeasure_shifted_ginibreComplex hX fun _ ↦ -(z • 1)

end TauCeti.Probability
