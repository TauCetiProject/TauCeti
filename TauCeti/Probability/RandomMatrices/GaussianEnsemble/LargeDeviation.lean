/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.BetaGas.LargeDeviation.Principle
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues

/-!
# Large deviations of the GOE and GUE empirical spectral measures

For `β = 1` (GOE) and `β = 2` (GUE), the empirical spectral measure of the matrix
`TauCeti.Probability.gaussianEnsemble β N g` built from independent standard Gaussian coordinates
`g` has the law of the empirical measure of the Gaussian beta gas of `N` particles with potential
`x ² / 2`: its eigenvalues in uniformly random order form the Hermite beta ensemble
(`TauCeti.Probability.map_spectralMeasure_gaussianEnsemble`), which is that gas
(`TauCeti.Probability.betaGasMeasure_quadratic_eq_hermite`); together these give
`TauCeti.Probability.hasLaw_spectralMeasure_gaussianEnsemble`. The large deviation principle of the
Gaussian beta gas (`TauCeti.Probability.hasLDP_betaGasMeasure_sq_div_two`) therefore transfers to
the spectral measures: at speed `N²` they satisfy the large deviation principle with the good rate
function `(β / 2) (E_V(μ) - 3 / 4)` for `V x = x ^ 2 / 2`, which vanishes only at the standard
semicircle law (Anderson–Guionnet–Zeitouni, Theorem 2.6.1).

Since the probabilities of leaving a neighbourhood of the semicircle law decay like `exp (-c N²)`,
the Borel–Cantelli lemma gives the semicircle law almost surely for the spectral measures of
matrices `gaussianEnsemble β (n + 1) (G n)` built on one probability space from arrays `G n` with
independent standard Gaussian coordinates, whatever the joint law of the arrays `G n` for
different `n`.

## Main results

* `TauCeti.Probability.hasLDP_map_spectralMeasure_gaussianEnsemble`: the large deviation principle
  for the laws of the GOE and GUE spectral measures.
* `TauCeti.Probability.hasLDP_map_spectralMeasure_gaussianEnsemble_of_hasLaw`: the same principle
  for matrices built from arrays with independent standard Gaussian coordinates on any probability
  space.
* `TauCeti.Probability.ae_tendsto_spectralMeasure_gaussianEnsemble_of_hasLaw`: the almost sure
  semicircle law for such matrices on one probability space, for any coupling of the arrays and
  every `β` (for `β ≠ 1`, `gaussianEnsemble β` is the GUE).

## References

* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), Theorem 2.5.2 and Theorem 2.6.1.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {β : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Large deviations of the GOE and GUE spectral measures** (Anderson–Guionnet–Zeitouni,
Theorem 2.6.1). For `β = 1` (GOE) and `β = 2` (GUE), the laws of the empirical spectral measures of
`TauCeti.Probability.gaussianEnsemble β N g`, for arrays `g` of independent standard Gaussian
coordinates and `N = n + 1`, satisfy the large deviation principle at inverse speed `N⁻²` with the
good rate function `(β / 2) (E_V(μ) - 3 / 4)` for `V x = x ^ 2 / 2`, which vanishes only at the
standard semicircle law. -/
theorem hasLDP_map_spectralMeasure_gaussianEnsemble (hβ : β = 1 ∨ β = 2) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0) ^ 2)⁻¹)
      (fun n ↦ (Measure.pi fun _ : Fin (n + 1) × Fin (n + 1) ↦ gaussianReal 0 1).map
        fun g ↦ (gaussianEnsemble β (n + 1) g).spectralMeasure
          (isHermitian_gaussianEnsemble β (n + 1) g))
      (fun μ ↦ ENNReal.ofReal ((β : ℝ) / 2) *
        (logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ - ((3 / 4 : ℝ) : EReal)).toENNReal) :=
  (hasLDP_betaGasMeasure_sq_div_two (by rcases hβ with rfl | rfl <;> norm_num)).congr
    (.of_forall fun _ ↦ (hasLaw_spectralMeasure_gaussianEnsemble hβ HasLaw.id).map_eq.symm)

/-- **Large deviations of the GOE and GUE spectral measures on a probability space**
(Anderson–Guionnet–Zeitouni, Theorem 2.6.1). For `β = 1` (GOE) and `β = 2` (GUE), if each array
`G n` has independent standard Gaussian coordinates, the laws of the empirical spectral measures of
`TauCeti.Probability.gaussianEnsemble β (n + 1) (G n)` satisfy the large deviation principle at
inverse speed `(n + 1)⁻²` with the good rate function `(β / 2) (E_V(μ) - 3 / 4)` for
`V x = x ^ 2 / 2`. -/
theorem hasLDP_map_spectralMeasure_gaussianEnsemble_of_hasLaw (hβ : β = 1 ∨ β = 2)
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    HasLDP atTop (fun n : ℕ ↦ ((n + 1 : ℝ≥0) ^ 2)⁻¹)
      (fun n ↦ P.map fun ω ↦ (gaussianEnsemble β (n + 1) (G n ω)).spectralMeasure
        (isHermitian_gaussianEnsemble β (n + 1) (G n ω)))
      (fun μ ↦ ENNReal.ofReal ((β : ℝ) / 2) *
        (logarithmicEnergy (fun x : ℝ ↦ x ^ 2 / 2) μ - ((3 / 4 : ℝ) : EReal)).toENNReal) :=
  (hasLDP_map_spectralMeasure_gaussianEnsemble hβ).congr (.of_forall fun n ↦
    (hasLaw_spectralMeasure_gaussianEnsemble hβ HasLaw.id).map_eq.trans
      (hasLaw_spectralMeasure_gaussianEnsemble hβ (hG n)).map_eq.symm)

/-- **Almost sure semicircle law for the GOE and GUE on one probability space.** If each array
`G n` on one probability space has independent standard Gaussian coordinates, then almost surely
the empirical spectral measures of `TauCeti.Probability.gaussianEnsemble β (n + 1) (G n)` converge
weakly to the standard semicircle law. This holds for every `β`, since `gaussianEnsemble β` is the
GOE for `β = 1` and the GUE `gaussianEnsemble 2` otherwise. No relation between the arrays for
different `n` is assumed: the large deviation bounds `exp (-c (n + 1)²)` are summable, so the
Borel–Cantelli lemma applies whatever the coupling. -/
theorem ae_tendsto_spectralMeasure_gaussianEnsemble_of_hasLaw
    {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (gaussianEnsemble β (n + 1) (G n ω)).spectralMeasure
        (isHermitian_gaussianEnsemble β (n + 1) (G n ω))) atTop
      (𝓝 (semicircleReal 0 1).toProbabilityMeasure) := by
  -- For `β ≠ 1` the matrix `gaussianEnsemble β` is the GUE matrix `gaussianEnsemble 2`.
  wlog hβ : β = 1 ∨ β = 2 generalizing β
  · simpa only [gaussianEnsemble_eq_gaussianEnsemble_two_of_ne_one (not_or.1 hβ).1]
      using this (.inr rfl)
  exact ae_tendsto_of_hasLaw_map_empiricalMeasureOfFintype (by fun_prop)
    tendsto_logarithmicConfinement_sq_div_two
    (fun _ h ↦ isMinOn_logarithmicEnergy_sq_div_two_iff.1 h) fun n ↦
      hasLaw_spectralMeasure_gaussianEnsemble hβ (hG n)

end TauCeti.Probability
