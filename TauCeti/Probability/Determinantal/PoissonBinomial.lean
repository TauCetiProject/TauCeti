/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.PosSemidef
public import TauCeti.Probability.Determinantal.Count.Basic
public import TauCeti.Probability.Distributions.PoissonBinomial.CentralLimit
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.PoissonBinomial.Moments
import TauCeti.Probability.GeneratingFunction

/-!
# Counts of finite determinantal ensembles are Poisson-binomial

Let `φ : ι → E → 𝕜` be a finite orthonormal family in `L²(μ)` and let `B` be a window. The
*window Gram matrix* `G_B = [∫_B φᵢ conj φⱼ dμ]` is positive semidefinite, and so is
`1 - G_B`, which is the window Gram matrix of the complement of `B`. Its eigenvalues `λₖ`
therefore lie in `[0, 1]` (`TauCeti.eigenvalues_setIntegral_mul_star_mem_unitInterval`). The
probability-generating function of the number `N(B)` of particles of the determinantal ensemble
of `φ` in `B` is `det (1 + (z - 1) G_B)`
(`TauCeti.integral_pow_particleCount_determinantalEnsemble`), and diagonalizing `G_B` turns it
into `∏ₖ (1 - λₖ + λₖ z)`, the generating function of a sum of independent Bernoulli variables
of parameters `λₖ`. Hence `N(B)` has the Poisson-binomial law of the eigenvalues of `G_B`. In
particular, its mean is `∑ₖ λₖ` and its variance is `∑ₖ λₖ (1 - λₖ)`.

The central limit theorem for Poisson-binomial laws then gives the central limit theorem for
counts of determinantal ensembles: along any sequence of finite determinantal ensembles and
windows for which the variance of the count tends to infinity, the standardized counts converge
in distribution to the standard Gaussian law. Each window must be null-measurable, each family
square-integrable and orthonormal, and each reference measure σ-finite; beyond these, nothing is
asked of how the windows, the reference measures or the families vary along the sequence. These
are the finite-ensemble instances of Corollary 4.2.24 and Theorem 4.2.25 of
Anderson–Guionnet–Zeitouni, where `G_B` has the same nonzero eigenvalues as the restriction of
the kernel to `L²(B)`.

## Main results

* `TauCeti.hasLaw_particleCount_determinantalEnsemble`: the count of a window has the
  Poisson-binomial law of the eigenvalues of the window Gram matrix.
* `TauCeti.hasLaw_cast_particleCount_determinantalEnsemble`: the real-valued count has the real
  cast of that law.
* `TauCeti.integral_particleCount_determinantalEnsemble`,
  `TauCeti.variance_particleCount_determinantalEnsemble`: its mean and variance.
* `TauCeti.tendstoInDistribution_particleCount_determinantalEnsemble`: the central limit theorem
  for counts with diverging variance.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Corollary 4.2.24 and Theorem 4.2.25.
* J. B. Hough, M. Krishnapur, Y. Peres and B. Virág, *Determinantal processes and independence*,
  Probability Surveys 3 (2006), 206–229, Theorem 7.
* A. Soshnikov, *Gaussian fluctuation for the number of particles in Airy, Bessel, sine, and
  other determinantal random point fields*, J. Statist. Phys. 100 (2000), 491–522.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Filter TauCeti.Probability
open scoped ENNReal unitInterval

namespace TauCeti

section Window

variable {ι E 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace E] {μ : Measure E}
  {φ : ι → E → 𝕜} [DecidableEq ι] [Fintype ι] [SigmaFinite μ]

/-- **Counts of determinantal ensembles are sums of independent Bernoulli variables.** For an
orthonormal family `φ` and a window `B`, the number of particles of the determinantal ensemble
of `φ` in `B` has the Poisson-binomial law whose success probabilities are the eigenvalues of
the window Gram matrix `[∫_B φᵢ conj φⱼ dμ]`. -/
theorem hasLaw_particleCount_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {B : Set E} (hB : NullMeasurableSet B μ) :
    HasLaw (fun x : ι → E ↦ particleCount x B)
      (poissonBinomialMeasure fun k ↦
        ⟨_, eigenvalues_setIntegral_mul_star_mem_unitInterval hφ horth hB k⟩)
      (determinantalEnsemble μ φ) := by
  have := isProbabilityMeasure_determinantalEnsemble hφ horth
  have hm := aemeasurable_particleCount_determinantalEnsemble (φ := φ) hB
  refine ⟨hm, measure_eq_of_pgf_eqOn fun z _ ↦ ?_⟩
  set hG := isHermitian_integral_mul_star (μ.restrict B) φ
  rw [pgf_map hm, pgf_poissonBinomialMeasure, pgf_def]
  apply RCLike.ofReal_injective (K := 𝕜)
  have h := integral_pow_particleCount_determinantalEnsemble hφ horth hB (z : 𝕜)
  have hdet := hG.det_one_sub_smul (1 - (z : 𝕜))
  rw [← neg_sub (z : 𝕜) 1, neg_smul, sub_neg_eq_add] at hdet
  rw [← integral_ofReal]
  push_cast
  rw [h, hdet]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  ring

/-- The real-valued number of particles of a determinantal ensemble in a window has the real cast
of the Poisson-binomial law of the eigenvalues of the window Gram matrix. -/
theorem hasLaw_cast_particleCount_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {B : Set E} (hB : NullMeasurableSet B μ) :
    HasLaw (fun x : ι → E ↦ (particleCount x B : ℝ))
      ((poissonBinomialMeasure fun k ↦
        ⟨_, eigenvalues_setIntegral_mul_star_mem_unitInterval hφ horth hB k⟩).map
          (Nat.cast : ℕ → ℝ))
      (determinantalEnsemble μ φ) :=
  (hasLaw_map measurable_from_nat.aemeasurable).fun_comp
    (hasLaw_particleCount_determinantalEnsemble hφ horth hB)

/-- The mean number of particles of a determinantal ensemble in a window is the sum of the
eigenvalues of the window Gram matrix. -/
theorem integral_particleCount_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {B : Set E} (hB : NullMeasurableSet B μ) :
    ∫ x, (particleCount x B : ℝ) ∂determinantalEnsemble μ φ =
      ∑ k, (isHermitian_integral_mul_star (μ.restrict B) φ).eigenvalues k :=
  (hasLaw_cast_particleCount_determinantalEnsemble hφ horth hB).integral_eq.trans
    (integral_id_map_cast_poissonBinomialMeasure _)

/-- The variance of the number of particles of a determinantal ensemble in a window is
`∑ₖ λₖ (1 - λₖ)` over the eigenvalues `λₖ` of the window Gram matrix. -/
theorem variance_particleCount_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {B : Set E} (hB : NullMeasurableSet B μ) :
    Var[fun x ↦ (particleCount x B : ℝ); determinantalEnsemble μ φ] =
      ∑ k, (isHermitian_integral_mul_star (μ.restrict B) φ).eigenvalues k *
        (1 - (isHermitian_integral_mul_star (μ.restrict B) φ).eigenvalues k) :=
  (hasLaw_cast_particleCount_determinantalEnsemble hφ horth hB).variance_eq.trans
    (variance_id_map_cast_poissonBinomialMeasure _)

end Window

/-- **The central limit theorem for counts of determinantal ensembles.** Let `φ n` be finite
orthonormal families, the `n`th in `L²(μ n)` on its own space `E n`, and let `B n` be windows.
If the variance of the number of particles of the determinantal ensemble of `φ n` in `B n`
tends to infinity, then the standardized counts converge in distribution to any random variable
`Y` with the standard Gaussian law. The probability-measure instances on the ensembles are
needed only to state convergence in distribution; they follow from orthonormality
(`TauCeti.isProbabilityMeasure_determinantalEnsemble`). -/
theorem tendstoInDistribution_particleCount_determinantalEnsemble {𝕜 : Type*} [RCLike 𝕜]
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, DecidableEq (ι n)] {E : ℕ → Type*}
    [∀ n, MeasurableSpace (E n)] {μ : (n : ℕ) → Measure (E n)} [∀ n, SigmaFinite (μ n)]
    {φ : (n : ℕ) → ι n → E n → 𝕜} [∀ n, IsProbabilityMeasure (determinantalEnsemble (μ n) (φ n))]
    (hφ : ∀ n i, MemLp (φ n i) 2 (μ n))
    (horth : ∀ n i j, ∫ x, φ n i x * star (φ n j x) ∂μ n = if i = j then 1 else 0)
    {B : (n : ℕ) → Set (E n)} (hB : ∀ n, NullMeasurableSet (B n) (μ n))
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → ℝ} (hY : HasLaw Y (gaussianReal 0 1) P')
    (hvar : Tendsto (fun n ↦ Var[fun x ↦ (particleCount x (B n) : ℝ);
      determinantalEnsemble (μ n) (φ n)]) atTop atTop) :
    TendstoInDistribution
      (fun n x ↦ ((particleCount x (B n) : ℝ) -
          ∫ y, (particleCount y (B n) : ℝ) ∂determinantalEnsemble (μ n) (φ n)) /
        √(Var[fun y ↦ (particleCount y (B n) : ℝ); determinantalEnsemble (μ n) (φ n)]))
      atTop Y (fun n ↦ determinantalEnsemble (μ n) (φ n)) P' := by
  simp_rw [variance_particleCount_determinantalEnsemble (hφ _) (horth _) (hB _)] at hvar ⊢
  simp_rw [integral_particleCount_determinantalEnsemble (hφ _) (horth _) (hB _)]
  exact hY.tendstoInDistribution_poissonBinomialMeasure
    (fun n ↦ hasLaw_particleCount_determinantalEnsemble (hφ n) (horth n) (hB n)) hvar

end TauCeti
