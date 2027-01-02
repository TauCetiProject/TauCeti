/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.SineKernel.PainleveV
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.BulkLimit
import TauCeti.Probability.Determinantal.SineKernel.GapProbability

/-!
# The bulk gap probability of the GUE and the fifth Painlevé equation

The GUE of size `N = n + 1` is normalized so that its empirical spectral distribution converges to
the semicircle law on `[-2, 2]`. At a point `E` of the bulk `|E| < 2`, the eigenvalues are rescaled
about `E` by `N ρ_sc(E) = N √(4 - E²) / (2π)`, so that their mean spacing tends to `1`. We prove the
theorem of Jimbo, Miwa, Môri and Sato on the limit of the probability that an interval contains no
rescaled eigenvalue: for `a ≤ b`,

`P(no rescaled eigenvalue in (a, b)) → exp(∫₀^{π(b - a)} σ(x) / x dx)`,

where `σ` is the function `TauCeti.sineKernelSigma`, which solves the `σ`-form of the fifth Painlevé
equation, `(x σ'')² + 4 (x σ' - σ) (x σ' - σ + σ'²) = 0`
(`TauCeti.sineKernelSigma_jimboMiwaMoriSato`), and satisfies
`σ(x) = -x/π - x²/π² - x³/π³ + O(x⁴)` at `0` (`TauCeti.isBigO_sineKernelSigma_add`).

The limit combines the convergence of the gap probability to the Fredholm determinant of the sine
kernel (`TauCeti.Probability.tendsto_measureReal_gueMeasure_particleCount_bulk_eq_zero`) with the
evaluation of this determinant
(`TauCeti.fredholmDet_sineKernel_Ioo_eq_exp_integral_sineKernelSigma_div`).

## Main results

* `TauCeti.Probability.tendsto_measureReal_gueMeasure_particleCount_bulk_Ioo_eq_zero`: the limit for
  the GUE measure.
* `TauCeti.Probability.tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_bulk_notMem_Ioo`: the
  limit for the GUE matrices built from independent standard Gaussian coordinates.

## References

* M. Jimbo, T. Miwa, Y. Môri and M. Sato, *Density matrix of an impenetrable Bose gas and the fifth
  Painlevé transcendent*, Physica D 1 (1980), 80–158.
* G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Theorem 3.1.2 and Exercise 3.7.5.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set Real Matrix selfAdjoint

namespace TauCeti.Probability

variable {E a b : ℝ}

/-- **The theorem of Jimbo, Miwa, Môri and Sato on the bulk gap probability of the GUE**
(Anderson–Guionnet–Zeitouni, Theorem 3.1.2, there for `E = 0` and `(a, b)` symmetric about `0`). For
`|E| < 2` and `a ≤ b`, the probability that no eigenvalue of the GUE of size `N = n + 1`, rescaled
about `E` by `N ρ_sc(E) = N √(4 - E²) / (2π)`, lies in `(a, b)` tends to
`exp(∫₀^{π(b - a)} σ(x) / x dx)`, where `σ` is the solution `TauCeti.sineKernelSigma` of the
`σ`-form of the fifth Painlevé equation (`TauCeti.sineKernelSigma_jimboMiwaMoriSato`). -/
theorem tendsto_measureReal_gueMeasure_particleCount_bulk_Ioo_eq_zero (hE : |E| < 2)
    (hab : a ≤ b) :
    Tendsto (fun n : ℕ ↦ (gueMeasure (n + 1)).real {H | particleCount
      (fun i ↦ (n + 1) * √(4 - E ^ 2) / (2 * π) * (orderedEigenvalues H i - E)) (Ioo a b) = 0})
      atTop (𝓝 (exp (∫ x in 0..π * (b - a), sineKernelSigma x / x))) := by
  rw [← fredholmDet_sineKernel_Ioo_eq_exp_integral_sineKernelSigma_div hab]
  exact tendsto_measureReal_gueMeasure_particleCount_bulk_eq_zero hE measurableSet_Ioo
    (Metric.isBounded_Ioo a b)

/-- **The theorem of Jimbo, Miwa, Môri and Sato, in Gaussian coordinates**
(Anderson–Guionnet–Zeitouni, Theorem 3.1.2, there for `E = 0` and `(a, b)` symmetric about `0`). Let
`G n`, on a probability space `Ω n` that may depend on `n`, have independent standard Gaussian
coordinates, so that `gaussianEnsemble 2 (n + 1) (G n)` is a GUE matrix of size `N = n + 1`. For
`|E| < 2` and `a ≤ b`, the probability that none of its eigenvalues, rescaled about `E` by
`N ρ_sc(E) = N √(4 - E²) / (2π)`, lies in `(a, b)` tends to `exp(∫₀^{π(b - a)} σ(x) / x dx)`, with
`σ` the function `TauCeti.sineKernelSigma`. -/
theorem tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_bulk_notMem_Ioo {Ω : ℕ → Type*}
    [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {G : ∀ n : ℕ, Ω n → Fin (n + 1) × Fin (n + 1) → ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) (P n)) (hE : |E| < 2)
    (hab : a ≤ b) :
    Tendsto (fun n : ℕ ↦ (P n).real {ω | ∀ i, (n + 1) * √(4 - E ^ 2) / (2 * π) *
        ((isHermitian_gaussianEnsemble 2 (n + 1) (G n ω)).eigenvalues i - E) ∉ Ioo a b})
      atTop (𝓝 (exp (∫ x in 0..π * (b - a), sineKernelSigma x / x))) := by
  rw [← fredholmDet_sineKernel_Ioo_eq_exp_integral_sineKernelSigma_div hab]
  exact tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_bulk_notMem hG hE
    measurableSet_Ioo (Metric.isBounded_Ioo a b)

end TauCeti.Probability
