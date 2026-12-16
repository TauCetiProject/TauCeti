/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SpectralMeasure.Basic
public import TauCeti.Probability.Distributions.CircularLaw
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.RandomMatrices.Ginibre.Frobenius
import TauCeti.Probability.RandomMatrix.CircularLaw.IID

/-!
# The circular law for complex Ginibre matrices

Let `X n` be an `(n + 1) × (n + 1)` complex Ginibre matrix, whose entries are independent
standard proper complex Gaussians, for every `n`, all on one probability space and with any
coupling between different sizes. Almost surely the empirical eigenvalue measures of
`X n / √(n + 1)` converge weakly to the circular law, the uniform probability measure on the
unit disc.

The entries are independent standard proper complex Gaussians, of mean zero and `E |ξ|² = 1`,
so this is the case of the circular law for i.i.d. entries under almost surely bounded
normalized Frobenius norms, `TauCeti.Probability.ae_tendsto_eigenvalueMeasure_of_frobenius_le`.
For Ginibre matrices the squared Frobenius norms divided by the number of entries tend to one
almost surely whatever the coupling
(`TauCeti.Probability.ae_tendsto_frobenius_norm_sq_div_sq_ginibreComplex`).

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
open scoped Topology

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
  refine ae_tendsto_eigenvalueMeasure_of_frobenius_le
    (fun n ↦ (hasLaw_ginibreComplex_iff.1 (hX n)).1)
    (fun n ↦ (hasLaw_ginibreComplex_iff.1 (hX n)).2)
    integral_id_properComplexGaussianScalar integral_norm_sq_properComplexGaussianScalar ?_
  -- The normalized squared Frobenius norms tend to one, so they are eventually below `2`.
  filter_upwards [ae_tendsto_frobenius_norm_sq_div_sq_ginibreComplex hX] with ω hω
  exact ⟨2, (hω.eventually (gt_mem_nhds one_lt_two)).mono fun _ h ↦ h.le⟩

end TauCeti.Probability
