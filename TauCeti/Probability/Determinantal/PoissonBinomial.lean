/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Probability.Determinantal.Count
public import TauCeti.Probability.Distributions.PoissonBinomial.CentralLimit
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Integral.PosSemidef
import TauCeti.Probability.Distributions.PoissonBinomial.Moments
import TauCeti.Probability.GeneratingFunction

/-!
# Counts of finite determinantal ensembles are Poisson-binomial

Let `φ : ι → E → 𝕜` be a finite orthonormal family in `L²(μ)` and let `B` be a window. The
*window Gram matrix* `G_B = [∫_B φᵢ conj φⱼ dμ]` is positive semidefinite, and so is
`1 - G_B`, which is the window Gram matrix of the complement of `B`. Its eigenvalues `λₖ`
therefore lie in `[0, 1]`. The probability-generating function of the number `N(B)` of
particles of the determinantal ensemble of `φ` in `B` is `det (1 + (z - 1) G_B)`
(`TauCeti.integral_pow_particleCount_determinantalEnsemble`), and diagonalizing `G_B` turns it
into `∏ₖ (1 - λₖ + λₖ z)`, the generating function of a sum of independent Bernoulli variables
of parameters `λₖ`. Hence `N(B)` has the Poisson-binomial law of the eigenvalues of `G_B`. In
particular, its mean is `∑ₖ λₖ` and its variance is `∑ₖ λₖ (1 - λₖ)`.

The central limit theorem for Poisson-binomial laws then gives the central limit theorem for
counts of determinantal ensembles: along any sequence of finite determinantal ensembles and
windows for which the variance of the count tends to infinity, the standardized counts converge
in distribution to the standard Gaussian law. No condition on the window, the reference
measure or the generators beyond orthonormality is needed. These are the finite-ensemble
instances of Corollary 4.2.24 and Theorem 4.2.25 of Anderson–Guionnet–Zeitouni, where `G_B` has
the same nonzero eigenvalues as the restriction of the kernel to `L²(B)`.

## Main results

* `TauCeti.isHermitian_integral_mul_star`, `TauCeti.posSemidef_integral_mul_star`: the matrix of
  pairwise integrals `∫ φᵢ conj φⱼ` is Hermitian, and positive semidefinite for
  square-integrable functions.
* `TauCeti.eigenvalues_setIntegral_mul_star_mem_unitInterval`: for an orthonormal family, the
  eigenvalues of a window Gram matrix lie in `[0, 1]`.
* `TauCeti.hasLaw_particleCount_determinantalEnsemble`: the count of a window has the
  Poisson-binomial law of the eigenvalues of the window Gram matrix.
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
open scoped ENNReal unitInterval ComplexOrder

namespace TauCeti

section Window

variable {ι E 𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace E] {μ : Measure E}
  {φ : ι → E → 𝕜}

/-- The matrix of pairwise integrals `∫ φᵢ conj φⱼ dμ` is Hermitian. No integrability is
needed, since the integral commutes with conjugation also when it vanishes by convention. -/
theorem isHermitian_integral_mul_star (μ : Measure E) (φ : ι → E → 𝕜) :
    (of fun i j ↦ ∫ x, φ i x * star (φ j x) ∂μ).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, of_apply]
  rw [RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  simp [mul_comm]

/-- The matrix of pairwise integrals `∫ φᵢ conj φⱼ dμ` of square-integrable functions is positive
semidefinite, as the entrywise integral of the rank-one matrices `φ(x) φ(x)*`. -/
theorem posSemidef_integral_mul_star (hφ : ∀ i, MemLp (φ i) 2 μ) :
    (of fun i j ↦ ∫ x, φ i x * star (φ j x) ∂μ).PosSemidef :=
  posSemidef_integral (M := fun x ↦ vecMulVec (fun i ↦ φ i x) (star fun i ↦ φ i x))
    (Eventually.of_forall fun _ ↦ posSemidef_vecMulVec_self_star _)
    fun i j ↦ (hφ i).integrable_mul (hφ j).star

variable [DecidableEq ι]

/-- For an orthonormal family, the window Gram matrices of a set and of its complement add up to
the identity. -/
theorem one_sub_setIntegral_mul_star (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {B : Set E} (hB : NullMeasurableSet B μ) :
    1 - (of fun i j ↦ ∫ x in B, φ i x * star (φ j x) ∂μ) =
      of fun i j ↦ ∫ x in Bᶜ, φ i x * star (φ j x) ∂μ := by
  ext i j
  have hint : Integrable (fun x ↦ φ i x * star (φ j x)) μ := (hφ i).integrable_mul (hφ j).star
  rw [Matrix.sub_apply, Matrix.one_apply, of_apply, of_apply, ← horth,
    ← integral_add_compl₀ hB hint, add_sub_cancel_left]

variable [Fintype ι]

/-- For an orthonormal family, the eigenvalues of a window Gram matrix lie in `[0, 1]`. -/
theorem eigenvalues_setIntegral_mul_star_mem_unitInterval (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {B : Set E} (hB : NullMeasurableSet B μ) (k : ι) :
    (isHermitian_integral_mul_star (μ.restrict B) φ).eigenvalues k ∈ I := by
  set hG := isHermitian_integral_mul_star (μ.restrict B) φ
  refine ⟨(posSemidef_integral_mul_star fun i ↦ (hφ i).restrict B).eigenvalues_nonneg k, ?_⟩
  -- `1 - G_B` is positive semidefinite, and its quadratic form at a unit eigenvector of `G_B`
  -- with eigenvalue `λ` is `1 - λ`
  have hpsd := posSemidef_integral_mul_star (μ := μ.restrict Bᶜ) fun i ↦ (hφ i).restrict Bᶜ
  rw [← one_sub_setIntegral_mul_star hφ horth hB] at hpsd
  set v := hG.eigenvectorBasis k
  have hv : star ⇑v ⬝ᵥ ⇑v = 1 := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      hG.eigenvectorBasis.orthonormal.1 k]
    simp
  have h := hpsd.dotProduct_mulVec_nonneg v
  rw [sub_mulVec, one_mulVec, dotProduct_sub, hv] at h
  have h' := RCLike.nonneg_iff.1 h
  rw [map_sub, RCLike.one_re, ← hG.eigenvalues_eq k] at h'
  linarith [h'.1]

variable [SigmaFinite μ]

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

/-- The mean number of particles of a determinantal ensemble in a window is the sum of the
eigenvalues of the window Gram matrix. -/
theorem integral_particleCount_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {B : Set E} (hB : NullMeasurableSet B μ) :
    ∫ x, (particleCount x B : ℝ) ∂determinantalEnsemble μ φ =
      ∑ k, (isHermitian_integral_mul_star (μ.restrict B) φ).eigenvalues k := by
  have h := (⟨measurable_from_nat.aemeasurable, rfl⟩ : HasLaw (Nat.cast : ℕ → ℝ) _ _).comp
    (hasLaw_particleCount_determinantalEnsemble hφ horth hB)
  exact h.integral_eq.trans (integral_id_map_cast_poissonBinomialMeasure _)

/-- The variance of the number of particles of a determinantal ensemble in a window is
`∑ₖ λₖ (1 - λₖ)` over the eigenvalues `λₖ` of the window Gram matrix. -/
theorem variance_particleCount_determinantalEnsemble (hφ : ∀ i, MemLp (φ i) 2 μ)
    (horth : ∀ i j, ∫ x, φ i x * star (φ j x) ∂μ = if i = j then 1 else 0)
    {B : Set E} (hB : NullMeasurableSet B μ) :
    Var[fun x ↦ (particleCount x B : ℝ); determinantalEnsemble μ φ] =
      ∑ k, (isHermitian_integral_mul_star (μ.restrict B) φ).eigenvalues k *
        (1 - (isHermitian_integral_mul_star (μ.restrict B) φ).eigenvalues k) := by
  have h := (⟨measurable_from_nat.aemeasurable, rfl⟩ : HasLaw (Nat.cast : ℕ → ℝ) _ _).comp
    (hasLaw_particleCount_determinantalEnsemble hφ horth hB)
  exact h.variance_eq.trans (variance_id_map_cast_poissonBinomialMeasure _)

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
