/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
public import TauCeti.Analysis.Matrix.SpectralMeasure.TraceMoments
public import TauCeti.Probability.FreeProbability.Law.Pastur
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.AlmostSure
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Deformed.MeanResolvent

/-!
# The limiting spectral law of deformed Gaussian ensembles

For `N = n + 1` let `D n` be deterministic Hermitian `N × N` matrices whose spectral measures tend
weakly to a probability measure `ν`, and let `H n = gaussianEnsemble β N (G n)` be GOE or GUE
matrices. The coupling of the matrices across `n` is arbitrary. This file proves that almost surely
the spectral measures of `D n + √t H n` converge weakly. The limit is the probability measure `μ`
whose resolvent transform solves the Pastur equation `m = ∫ (x - z - t m)⁻¹ dν(x)` in the upper
half-plane (`TauCeti.Probability.existsUnique_forall_isPasturSolution_resolventTransform`). If the
operator norms of the `D n` are eventually bounded, then `ν` has compact support and the limit is
its free convolution `ν ⊞ semicircleReal 0 t` with the semicircle law of variance `t`.

The normalized resolvent trace of `D n + √t H n` at a point of the upper half-plane is a
Lipschitz function of the Gaussian coordinates with constant `O(1 / N)`. By concentration it is
almost surely asymptotic to its mean, which tends to the solution of the Pastur equation
(`TauCeti.Probability.tendsto_integral_normalizedResolventTrace_add_smul_gaussianEnsemble`). The
convergence of the resolvent transforms at the points of the upper half-plane gives the weak
convergence.

## Main results

* `TauCeti.Probability.ae_tendsto_normalizedResolventTrace_add_smul_gaussianEnsemble`: almost sure
  convergence of the normalized resolvent trace to the solution of the Pastur equation.
* `TauCeti.Probability.ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble`: almost sure weak
  convergence of the spectral measures, for every limiting law `ν`.
* `TauCeti.Probability.ae_forall_tendsto_normalizedResolventTrace_add_smul_gaussianEnsemble` and
  `TauCeti.Probability.tendsto_integral_normalizedResolventTrace_add_smul_gaussianEnsemble_of_im_ne_zero`:
  almost sure convergence of the resolvent traces at all non-real points at once, and convergence of
  their means at each non-real point.
* `TauCeti.Probability.ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble_freeConv`: for
  matrices `D n` of bounded norm the limit is `ν ⊞ semicircleReal 0 t`.

## References

* L. A. Pastur, *On the spectrum of random matrices*, Theoret. and Math. Phys. 10 (1972), 67–74.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press, 2010, Theorem 5.4.5.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Topology Matrix.Norms.L2Operator

namespace TauCeti.Probability

variable {β : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
  {D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {ν : ProbabilityMeasure ℝ} {t : ℝ≥0}
  {z m : ℂ}

/-- **Almost sure convergence of the resolvent trace of a deformed Gaussian ensemble.** Let `D n` be
Hermitian matrices of size `N = n + 1` whose spectral measures tend weakly to `ν`, and let each
array `G n` have independent standard Gaussian coordinates, with any coupling across `n`. For
`Im z > 0`, almost surely the normalized resolvent trace of `D n + √t gaussianEnsemble β N (G n)`
at `z` tends to the solution `m` of the Pastur equation `m = ∫ (x - z - t m)⁻¹ dν(x)`. -/
theorem ae_tendsto_normalizedResolventTrace_add_smul_gaussianEnsemble
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν)) (hz : 0 < z.im)
    (hm : IsPasturSolution (ν : Measure ℝ) t z m) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦
      (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω)).normalizedResolventTrace z)
      atTop (𝓝 m) := by
  have hfluct := ae_tendsto_sub_integral_of_lipschitzWith_complex hG
    (c := ‖z.im‖₊⁻¹ ^ 2 * ‖√(t : ℝ)‖₊ * NNReal.sqrt 2)
    (F := fun n x ↦ (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) x.ofLp).normalizedResolventTrace z)
    fun n ↦ (lipschitzWith_normalizedResolventTrace_add_smul_gaussianEnsemble β (hD n)
      √(t : ℝ) hz.ne').weaken ?_
  · filter_upwards [hfluct] with ω hω
    simpa using hω.add
      (tendsto_integral_normalizedResolventTrace_add_smul_gaussianEnsemble (β := β) hG hD hν hz hm)
  · rw [mul_div_assoc]
    gcongr
    rw [Nat.cast_add_one, NNReal.sqrt_le_iff_le_sq]
    exact le_self_pow₀ le_add_self two_ne_zero

/-- **The limiting spectral law of a deformed Gaussian ensemble** (Pastur 1972). Let `D n` be
Hermitian matrices of size `N = n + 1` whose spectral measures tend weakly to `ν`, and let each
array `G n` have independent standard Gaussian coordinates, with any coupling across `n`. Almost
surely the spectral measures of `D n + √t gaussianEnsemble β N (G n)` tend weakly to the probability
measure `μ` whose resolvent transform solves the Pastur equation of `ν` and `t` in the upper
half-plane. By `TauCeti.Probability.existsUnique_forall_isPasturSolution_resolventTransform` there
is exactly one such `μ`. No bound on the norms of the `D n` is needed. -/
theorem ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble {μ : ProbabilityMeasure ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν))
    (hμ : ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ : Measure ℝ) z)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω)).spectralMeasure
      (isHermitian_add_smul_gaussianEnsemble (hD n) β _ _)) atTop (𝓝 μ) := by
  refine ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform fun z hz ↦ ?_
  filter_upwards [ae_tendsto_normalizedResolventTrace_add_smul_gaussianEnsemble (β := β) hG hD hν hz
    (hμ z hz)] with ω hω
  refine hω.congr fun n ↦ (resolventTransform_spectralMeasure _ _ ?_).symm
  exact (isHermitian_add_smul_gaussianEnsemble (hD n) β _ _).notMem_spectrum_of_im_ne_zero hz.ne'

/-- **Almost sure convergence of the resolvent trace at every non-real point.** Under the hypotheses
of `TauCeti.Probability.ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble`, almost surely the
normalized resolvent traces of `D n + √t gaussianEnsemble β N (G n)` tend to the resolvent transform
of `μ` at every non-real `z`, in either half-plane. If the operator norms of the `D n` are
eventually bounded, then `μ` can be taken to be `ν ⊞ semicircleReal 0 t`, by
`TauCeti.Probability.isPasturSolution_resolventTransform_freeConv_semicircleReal`. -/
theorem ae_forall_tendsto_normalizedResolventTrace_add_smul_gaussianEnsemble
    {μ : ProbabilityMeasure ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν))
    (hμ : ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ : Measure ℝ) z)) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, z.im ≠ 0 → Tendsto (fun n ↦
      (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω)).normalizedResolventTrace z)
      atTop (𝓝 (resolventTransform (μ : Measure ℝ) z)) := by
  filter_upwards [ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble (β := β) hG hD hν hμ]
    with ω hω z hz
  refine (ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hω hz).congr fun n ↦
    resolventTransform_spectralMeasure _ _ ?_
  exact (isHermitian_add_smul_gaussianEnsemble (hD n) β _ _).notMem_spectrum_of_im_ne_zero hz

/-- **Convergence of the mean resolvent trace at every non-real point.** Under the hypotheses of
`TauCeti.Probability.ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble`, the mean normalized
resolvent trace of `D n + √t gaussianEnsemble β N (G n)` at a non-real `z`, in either half-plane,
tends to the resolvent transform of `μ` at `z`. -/
theorem tendsto_integral_normalizedResolventTrace_add_smul_gaussianEnsemble_of_im_ne_zero
    {μ : ProbabilityMeasure ℝ}
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν))
    (hμ : ∀ z : ℂ, 0 < z.im →
      IsPasturSolution (ν : Measure ℝ) t z (resolventTransform (μ : Measure ℝ) z))
    (hz : z.im ≠ 0) :
    Tendsto (fun n ↦
      ∫ ω, (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω)).normalizedResolventTrace z ∂P)
      atTop (𝓝 (resolventTransform (μ : Measure ℝ) z)) := by
  have := (hG 0).isProbabilityMeasure
  have hlim := ae_forall_tendsto_normalizedResolventTrace_add_smul_gaussianEnsemble (β := β)
    hG hD hν hμ
  have h := tendsto_integral_of_dominated_convergence (fun _ ↦ |z.im|⁻¹)
    (fun n ↦ (Continuous.matrix_normalizedResolventTrace_of_isHermitian
      (A := fun x ↦ D n + √(t : ℝ) • gaussianEnsemble β (n + 1) x) (by fun_prop)
      (isHermitian_add_smul_gaussianEnsemble (hD n) β _)
      hz).aestronglyMeasurable.comp_aemeasurable (hG n).aemeasurable)
    (integrable_const _)
    (fun n ↦ .of_forall fun ω ↦ by
      rw [Function.comp_apply, normalizedResolventTrace_eq_normalizedTraceCLM]
      exact (norm_normalizedTraceCLM_apply_le _).trans
        ((isHermitian_add_smul_gaussianEnsemble (hD n) β _ _).l2_opNorm_inv_sub_smul_one_le hz))
    (hlim.mono fun ω hω ↦ hω z hz)
  simpa only [Function.comp_apply, integral_const, probReal_univ, one_smul] using h

/-- **The limiting spectral law of a deformed Gaussian ensemble is a free convolution**
(Anderson–Guionnet–Zeitouni, Theorem 5.4.5). Let `D n` be Hermitian matrices of size `N = n + 1`,
eventually of operator norm at most `C`, whose spectral measures tend weakly to `ν`, and let each
array `G n` have independent standard Gaussian coordinates, with any coupling across `n`. Almost
surely the spectral measures of `D n + √t gaussianEnsemble β N (G n)` tend weakly to the free
convolution of `ν` with the semicircle law of variance `t`. -/
theorem ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble_freeConv
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian) {C : ℝ} (hC : ∀ᶠ n in atTop, ‖D n‖ ≤ C)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω)).spectralMeasure
        (isHermitian_add_smul_gaussianEnsemble (hD n) β _ _)) atTop
      (𝓝 ⟨(ν : Measure ℝ).freeConv (semicircleReal 0 t), Measure.isProbabilityMeasure_freeConv
        (isCompact_support_of_tendsto_spectralMeasure hC hν)
        (isCompact_support_semicircleReal 0 t)⟩) :=
  ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble hG hD hν fun _ hz ↦
    isPasturSolution_resolventTransform_freeConv_semicircleReal
      (isCompact_support_of_tendsto_spectralMeasure hC hν) t hz

end TauCeti.Probability
