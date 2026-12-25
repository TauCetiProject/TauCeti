/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
public import TauCeti.Analysis.Matrix.SpectralMeasure.TraceMoments
public import TauCeti.Probability.Distributions.Semicircle.LocationScale
public import TauCeti.Probability.FreeProbability.Law.AdditiveConvolution
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Matrix.Resolvent.Stability
import TauCeti.Analysis.Matrix.SpectralMeasure.Scaling
import TauCeti.Analysis.Matrix.Trace.Normalized
import TauCeti.MeasureTheory.Measure.ResolventTransform.WeakConvergence
import TauCeti.Probability.Concentration.Poincare.Gaussian.LogSobolev.AlmostSure
import TauCeti.Probability.ProductMeasure
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.EdgeLimit
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargeDeviation
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Measure
import TauCeti.Probability.RandomMatrices.HaarConjugation.FreeConvolution
import TauCeti.RepresentationTheory.Compact.Haar

/-!
# The spectral limit of deformed GUE matrices

Let `D n` be deterministic Hermitian matrices of size `N = n + 1` and uniformly bounded operator
norm whose empirical spectral measures converge weakly to a law `ν`, and let
`H_N = gaussianEnsemble β N (G n)` with `β ≠ 1` be GUE matrices, built from arrays `G n` of
independent standard Gaussian coordinates with any coupling across `n`. For `t ≥ 0`, almost surely
the empirical spectral measure of the deformed matrix `D n + √t • H_N` converges weakly to the free
additive convolution `ν ⊞ σ_t` of `ν` with the semicircle law `σ_t = semicircleReal 0 t`
(Pastur; Anderson–Guionnet–Zeitouni, Theorem 5.4.5). The resolvent transform of the limit is the
solution of Pastur's equation `m(z) = m_ν(z + t m(z))`
(`TauCeti.Probability.isPasturSolution_resolventTransform_freeConv_semicircleReal`).

Weak limits of probability measures on `ℝ` are detected by resolvent transforms, so the proof works
with the normalized resolvent traces `m_n(z) = N⁻¹ tr (D n + √t H_N - z)⁻¹` at non-real `z`.

* *Fluctuations.* `m_n(z)` is a `|Im z|⁻² √(2t) / √N`-Lipschitz function of the Gaussian array,
  so by Gaussian concentration and the Borel–Cantelli lemma it is almost surely asymptotic to its
  mean, whatever the coupling
  (`TauCeti.Probability.ae_tendsto_sub_integral_of_lipschitzWith_complex`).
* *Mean.* The mean of `m_n(z)` depends only on the law of `H_N`, and this law is invariant under
  conjugation by a fixed unitary
  (`TauCeti.Probability.map_mul_mul_conjTranspose_gaussianEnsembleLaw_two`). The mean is therefore
  that of the resolvent trace of `D n + U_N (√t H_N) U_N*`, where `H_N` is built from the corners
  of one Gaussian array and the `U_N` are independent Haar unitaries. For almost every array the
  matrices `√t H_N` have bounded operator norms and spectral measures tending to `σ_t`, so by the
  asymptotic freeness of Haar conjugates (`TauCeti.ae_tendsto_spectralMeasure_add_haar_conj`) the
  spectral measures of `D n + U_N (√t H_N) U_N*` tend to `ν ⊞ σ_t` almost surely. Dominated
  convergence then gives the limit of the mean.

## Main results

* `TauCeti.Probability.lipschitzWith_normalizedResolventTrace_add_smul_gaussianEnsemble`: the
  resolvent trace of `D + s • gaussianEnsemble β N g` is `|Im z|⁻² |s| √2 / √N`-Lipschitz in `g`.
* `TauCeti.Probability.tendsto_integral_normalizedResolventTrace_add_smul_gaussianEnsemble`: the
  mean resolvent trace of the deformed GUE tends to the resolvent transform of `ν ⊞ σ_t`.
* `TauCeti.Probability.ae_tendsto_normalizedResolventTrace_add_smul_gaussianEnsemble`: so does the
  resolvent trace itself, almost surely.
* `TauCeti.Probability.ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble`: almost surely the
  empirical spectral measures of `D n + √t • H_N` converge weakly to `ν ⊞ σ_t`.

## References

* L. A. Pastur, *On the spectrum of random matrices*, Theoret. and Math. Phys. 10 (1972), 67–74.
* D. V. Voiculescu, *Limit laws for random matrices and free products*, Invent. Math. 104 (1991),
  201–220.
* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*, Cambridge
  University Press (2010), §2.3, Theorem 5.4.5 and Corollary 5.4.11.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Topology
open scoped NNReal Matrix.Norms.L2Operator

namespace TauCeti.Probability

variable {β n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- At a non-real `z`, the normalized resolvent trace of the deformed matrix
`D + s • gaussianEnsemble β n g` is a `|Im z|⁻² |s| √2 / √n`-Lipschitz function of the Euclidean
coordinates `g`. -/
theorem lipschitzWith_normalizedResolventTrace_add_smul_gaussianEnsemble (β n : ℕ)
    {D : Matrix (Fin n) (Fin n) ℂ} (hD : D.IsHermitian) (s : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    LipschitzWith (‖z.im‖₊⁻¹ ^ 2 * ‖s‖₊ * (NNReal.sqrt 2 / NNReal.sqrt n))
      (fun x : EuclideanSpace ℝ (Fin n × Fin n) ↦
        (D + s • gaussianEnsemble β n x.ofLp).normalizedResolventTrace z) := by
  refine lipschitzWith_iff_norm_sub_le.2 fun x y ↦ ?_
  have hH (x : EuclideanSpace ℝ (Fin n × Fin n)) :
      (D + s • gaussianEnsemble β n x.ofLp).IsHermitian :=
    hD.add ((isHermitian_gaussianEnsemble β n x.ofLp).smul (IsSelfAdjoint.all _))
  -- `lipschitzWith_gaussianEnsemble` is stated for the Frobenius norm, which dominates the
  -- operator norm.
  have hFrob : (open scoped Matrix.Norms.Frobenius in
      ‖gaussianEnsemble β n y.ofLp - gaussianEnsemble β n x.ofLp‖) ≤
        (NNReal.sqrt 2 / NNReal.sqrt n : ℝ≥0) * ‖y - x‖ := by
    open scoped Matrix.Norms.Frobenius in
    exact lipschitzWith_iff_norm_sub_le.mp (lipschitzWith_gaussianEnsemble β n) y x
  rw [normalizedResolventTrace_eq_normalizedTraceCLM,
    normalizedResolventTrace_eq_normalizedTraceCLM, ← map_sub]
  refine (norm_normalizedTraceCLM_apply_le _).trans
    (((hH x).norm_inv_sub_smul_one_sub_inv_sub_smul_one_le_matrix (hH y) hz).trans ?_)
  rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
  calc |z.im|⁻¹ * (‖s‖ * ‖gaussianEnsemble β n y.ofLp - gaussianEnsemble β n x.ofLp‖) * |z.im|⁻¹
      ≤ |z.im|⁻¹ * (‖s‖ * ((NNReal.sqrt 2 / NNReal.sqrt n : ℝ≥0) * ‖x - y‖)) * |z.im|⁻¹ := by
        gcongr
        rw [norm_sub_rev x y]
        exact (l2_opNorm_le_frobenius_norm _).trans hFrob
    _ = _ := by
        push_cast
        simp only [Real.norm_eq_abs]
        ring

/-! ### The mean resolvent, through a coupling with Haar unitaries -/

/-- The resolvent trace of `D` plus a unitary conjugate of the scaled matrix
`s • gaussianEnsemble β n x` is continuous in the unitary and the coordinates. -/
private theorem continuous_normalizedResolventTrace_add_mul_smul_gaussianEnsemble_mul_star
    (β : ℕ) {D : Matrix (Fin n) (Fin n) ℂ} (hD : D.IsHermitian) (s : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    Continuous fun p : unitaryGroup (Fin n) ℂ × (Fin n × Fin n → ℝ) ↦
      (D + (p.1 : Matrix (Fin n) (Fin n) ℂ) * (s • gaussianEnsemble β n p.2) *
        star (p.1 : Matrix (Fin n) (Fin n) ℂ)).normalizedResolventTrace z := by
  have hc : Continuous fun p : unitaryGroup (Fin n) ℂ × (Fin n × Fin n → ℝ) ↦
      D + (p.1 : Matrix (Fin n) (Fin n) ℂ) * (s • gaussianEnsemble β n p.2) *
        star (p.1 : Matrix (Fin n) (Fin n) ℂ) := by
    have := continuous_gaussianEnsemble (β := β) (n := n)
    fun_prop
  exact hc.matrix_normalizedResolventTrace_of_isHermitian (fun p ↦ hD.add
    (isHermitian_mul_mul_conjTranspose _
      ((isHermitian_gaussianEnsemble β n p.2).smul (IsSelfAdjoint.all _)))) hz

/-- The resolvent trace of `D` plus a Haar conjugate of the scaled `n + 1` corner of a Gaussian
array is measurable on the product of the array space and the space of unitary sequences. -/
private theorem measurable_normalizedResolventTrace_add_mul_smul_gaussianEnsemble_corner_mul_star
    (β n : ℕ) {D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} (hD : D.IsHermitian) (s : ℝ) {z : ℂ}
    (hz : z.im ≠ 0) :
    Measurable fun q : (ℕ × ℕ → ℝ) × (∀ N : ℕ, unitaryGroup (Fin (N + 1)) ℂ) ↦
      (D + (q.2 n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
        (s • gaussianEnsemble β (n + 1) fun p ↦ q.1 (p.1.val, p.2.val)) *
          star (q.2 n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).normalizedResolventTrace z := by
  have hf : Measurable fun q : (ℕ × ℕ → ℝ) × (∀ N : ℕ, unitaryGroup (Fin (N + 1)) ℂ) ↦
      (q.2 n, fun p : Fin (n + 1) × Fin (n + 1) ↦ q.1 (p.1.val, p.2.val)) := by fun_prop
  -- Naming the composite first keeps the elaborator from unfolding the matrix expression.
  have h := (continuous_normalizedResolventTrace_add_mul_smul_gaussianEnsemble_mul_star β hD s
    hz).measurable.comp hf
  exact h

/-- By unitary invariance of the GUE, conjugating `s • gaussianEnsemble β n x` by a fixed unitary
`V` does not change the mean resolvent trace of `D + s • gaussianEnsemble β n x`. -/
private theorem integral_normalizedResolventTrace_add_mul_smul_gaussianEnsemble_mul_star
    (hβ : β ≠ 1) (D : Matrix (Fin n) (Fin n) ℂ) (s : ℝ) (z : ℂ) (V : unitaryGroup (Fin n) ℂ) :
    ∫ x, (D + (V : Matrix (Fin n) (Fin n) ℂ) * (s • gaussianEnsemble β n x) *
        star (V : Matrix (Fin n) (Fin n) ℂ)).normalizedResolventTrace z
          ∂Measure.pi (fun _ ↦ gaussianReal 0 1) =
      ∫ x, (D + s • gaussianEnsemble β n x).normalizedResolventTrace z
        ∂Measure.pi (fun _ ↦ gaussianReal 0 1) := by
  set F : Matrix (Fin n) (Fin n) ℂ → ℂ := fun M ↦ (D + s • M).normalizedResolventTrace z
  have hF : Measurable F := by
    simp only [F, normalizedResolventTrace_def]
    fun_prop
  have hconj : Measurable fun M : Matrix (Fin n) (Fin n) ℂ ↦
      (V : Matrix (Fin n) (Fin n) ℂ) * M * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by fun_prop
  have hlaw (G : Matrix (Fin n) (Fin n) ℂ → ℂ) (hG : Measurable G) :
      ∫ x, G (gaussianEnsemble β n x) ∂Measure.pi (fun _ ↦ gaussianReal 0 1) =
        ∫ M, G M ∂gaussianEnsembleLaw 2 n := by
    rw [gaussianEnsembleLaw_def, integral_map continuous_gaussianEnsemble.aemeasurable
      hG.aestronglyMeasurable]
    simp only [gaussianEnsemble_eq_gaussianEnsemble_two_of_ne_one hβ]
  calc ∫ x, (D + (V : Matrix (Fin n) (Fin n) ℂ) * (s • gaussianEnsemble β n x) *
        star (V : Matrix (Fin n) (Fin n) ℂ)).normalizedResolventTrace z
          ∂Measure.pi (fun _ ↦ gaussianReal 0 1)
      = ∫ x, (F ∘ fun M ↦ (V : Matrix (Fin n) (Fin n) ℂ) * M *
          (V : Matrix (Fin n) (Fin n) ℂ)ᴴ) (gaussianEnsemble β n x)
            ∂Measure.pi (fun _ ↦ gaussianReal 0 1) := by
        simp only [F, Function.comp_apply, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
          star_eq_conjTranspose]
    _ = ∫ M, F M ∂(gaussianEnsembleLaw 2 n).map fun M ↦
          (V : Matrix (Fin n) (Fin n) ℂ) * M * (V : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
        rw [hlaw _ (hF.comp hconj), integral_map hconj.aemeasurable hF.aestronglyMeasurable,
          Function.comp_def]
    _ = ∫ x, F (gaussianEnsemble β n x) ∂Measure.pi (fun _ ↦ gaussianReal 0 1) := by
        rw [map_mul_mul_conjTranspose_gaussianEnsembleLaw_two, hlaw F hF]

/-- The `(n + 1) × (n + 1)` corner of an array of independent standard Gaussians indexed by
`ℕ × ℕ` has independent standard Gaussian coordinates. -/
private theorem hasLaw_corner_infinitePi_gaussianReal (n : ℕ) :
    HasLaw (fun (ω : ℕ × ℕ → ℝ) (p : Fin (n + 1) × Fin (n + 1)) ↦ ω (p.1.val, p.2.val))
      (Measure.pi fun _ ↦ gaussianReal 0 1)
      (Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1) := by
  have h := measurePreserving_infinitePi_comp_of_injective (fun _ : ℕ × ℕ ↦ gaussianReal 0 1)
    (Fin.val_injective.prodMap Fin.val_injective : Function.Injective
      fun p : Fin (n + 1) × Fin (n + 1) ↦ ((p.1 : ℕ), (p.2 : ℕ)))
  exact ⟨h.measurable.aemeasurable, h.map_eq.trans (Measure.infinitePi_eq_pi _)⟩

variable {G : ∀ n : ℕ, Ω → Fin (n + 1) × Fin (n + 1) → ℝ}
  {D : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ} {C : ℝ} {ν : ProbabilityMeasure ℝ}

/-- **Deformed matrices with Haar conjugated GUE noise.** Take the corners
`x ↦ ω (i, j)` of one array `ω` of independent standard Gaussians and independent Haar unitaries
`U N` of each size. For a non-real `z`, almost surely the normalized resolvent trace of
`D n + U n * (√t • gaussianEnsemble β N (corner)) * star (U n)`, `N = n + 1`, tends to the
resolvent transform of `ν ⊞ semicircleReal 0 t` at `z`. This is the asymptotic freeness of Haar
conjugates, applied for almost every array to the matrices `√t • gaussianEnsemble β N (corner)`,
whose spectral measures tend to `semicircleReal 0 t` and whose operator norms stay bounded. -/
private theorem ae_tendsto_normalizedResolventTrace_add_haar_conj_smul_gaussianEnsemble
    (hD : ∀ n, (D n).IsHermitian) (hDC : ∀ n, ‖D n‖ ≤ C)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν)) (t : ℝ≥0) {z : ℂ}
    (hz : z.im ≠ 0) :
    ∀ᵐ q ∂(Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1).prod
        (Measure.infinitePi fun N : ℕ ↦ haarProb (unitaryGroup (Fin (N + 1)) ℂ)),
      Tendsto (fun n ↦ (D n + (q.2 n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
        (√(t : ℝ) • gaussianEnsemble β (n + 1) fun p ↦ q.1 (p.1.val, p.2.val)) *
          star (q.2 n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).normalizedResolventTrace z) atTop
        (𝓝 (resolventTransform ((ν : Measure ℝ).freeConv (semicircleReal 0 t)) z)) := by
  rw [Measure.ae_prod_iff_ae_ae (measurableSet_tendsto _ fun n ↦
    measurable_normalizedResolventTrace_add_mul_smul_gaussianEnsemble_corner_mul_star β n (hD n)
      √(t : ℝ) hz)]
  filter_upwards [ae_tendsto_spectralMeasure_gaussianEnsemble_of_hasLaw (β := β)
    hasLaw_corner_infinitePi_gaussianReal,
    ae_tendsto_l2_opNorm_gaussianEnsemble_infinitePi β] with ω hsc hnorm
  -- The scaled matrices `B N` have bounded norms and limiting spectral law `semicircleReal 0 t`.
  set B : ∀ N : ℕ, Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
    fun N ↦ √(t : ℝ) • gaussianEnsemble β (N + 1) fun p ↦ ω (p.1.val, p.2.val)
  have hB (N : ℕ) : (B N).IsHermitian :=
    (isHermitian_gaussianEnsemble β (N + 1) _).smul (IsSelfAdjoint.all _)
  obtain ⟨K, hK⟩ := hnorm.bddAbove_range
  have hBD (N : ℕ) : ‖B N‖ ≤ max C (√(t : ℝ) * K) := by
    refine le_max_of_le_right ?_
    simp only [B, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hK ⟨N, rfl⟩) (Real.sqrt_nonneg _)
  have hsemi : (semicircleReal 0 1).toProbabilityMeasure.map (fun x ↦ √(t : ℝ) * x) =
      (semicircleReal 0 t).toProbabilityMeasure := by
    apply ProbabilityMeasure.toMeasure_injective
    have h := map_affine_semicircleReal 0 0 √(t : ℝ) 1
    simp only [zero_add, mul_zero, mul_one, Real.sq_sqrt t.coe_nonneg, Real.toNNReal_coe] at h
    simpa using h
  have hBlim : Tendsto (fun N ↦ (B N).spectralMeasure (hB N)) atTop
      (𝓝 (semicircleReal 0 t).toProbabilityMeasure) := by
    rw [← hsemi]
    refine (((ProbabilityMeasure.continuous_map (continuous_const_mul √(t : ℝ))).tendsto _).comp
      hsc).congr fun N ↦ ?_
    exact map_spectralMeasure_mul _ (isHermitian_gaussianEnsemble β (N + 1) _) _
  -- Haar conjugation makes `D N` and `B N` asymptotically free.
  have hdim : Summable fun N : ℕ ↦ ((Fintype.card (Fin (N + 1)) : ℝ) ^ 2)⁻¹ := by
    simp only [Fintype.card_fin]
    exact (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
  have hU (N : ℕ) : HasLaw (fun u : ∀ N : ℕ, unitaryGroup (Fin (N + 1)) ℂ ↦ u N)
      (haarProb (unitaryGroup (Fin (N + 1)) ℂ))
        (Measure.infinitePi fun N : ℕ ↦ haarProb (unitaryGroup (Fin (N + 1)) ℂ)) :=
    (measurePreserving_eval_infinitePi
      (fun N : ℕ ↦ haarProb (unitaryGroup (Fin (N + 1)) ℂ)) N).hasLaw
  filter_upwards [ae_tendsto_spectralMeasure_add_haar_conj hdim hU hD hB
    (fun N ↦ le_max_of_le_left (hDC N)) hBD hν hBlim] with u hu
  have h := ProbabilityMeasure.tendsto_resolventTransform_of_tendsto hu hz
  simp only [ProbabilityMeasure.coe_mk, Measure.coe_toProbabilityMeasure] at h
  refine h.congr fun N ↦ resolventTransform_spectralMeasure _ _ ?_
  exact ((hD N).add (isHermitian_mul_mul_conjTranspose _ (hB N))).notMem_spectrum_of_im_ne_zero hz

/-- **The mean resolvent of deformed GUE matrices.** Let `D n` be deterministic Hermitian matrices
of uniformly bounded operator norm whose empirical spectral measures converge weakly to `ν`, and
let each array `G n` have independent standard Gaussian coordinates. For `β ≠ 1` and every non-real
`z`, the mean normalized resolvent trace of `D n + √t • gaussianEnsemble β N (G n)`, `N = n + 1`,
tends to the resolvent transform of `ν ⊞ semicircleReal 0 t` at `z`. -/
theorem tendsto_integral_normalizedResolventTrace_add_smul_gaussianEnsemble (hβ : β ≠ 1)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian) (hDC : ∀ n, ‖D n‖ ≤ C)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν)) (t : ℝ≥0) {z : ℂ}
    (hz : z.im ≠ 0) :
    Tendsto (fun n ↦ ∫ ω, (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω)
        ).normalizedResolventTrace z ∂P) atTop
      (𝓝 (resolventTransform ((ν : Measure ℝ).freeConv (semicircleReal 0 t)) z)) := by
  -- The mean only depends on the law of `G n`.
  have hlaw (n : ℕ) : ∫ ω, (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω)
      ).normalizedResolventTrace z ∂P = ∫ x, (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) x
        ).normalizedResolventTrace z ∂Measure.pi (fun _ ↦ gaussianReal 0 1) :=
    (hG n).integral_comp (Continuous.matrix_normalizedResolventTrace_of_isHermitian
      (A := fun x ↦ D n + √(t : ℝ) • gaussianEnsemble β (n + 1) x)
      (by have := continuous_gaussianEnsemble (β := β) (n := n + 1); fun_prop)
      (fun x ↦
        (hD n).add ((isHermitian_gaussianEnsemble β (n + 1) x).smul (IsSelfAdjoint.all _)))
      hz).aestronglyMeasurable
  -- So it may be computed for the corners of one Gaussian array, conjugated by independent Haar
  -- unitaries, which does not change the law of the GUE.
  set P₀ := Measure.infinitePi fun _ : ℕ × ℕ ↦ gaussianReal 0 1
  set P₁ := Measure.infinitePi fun N : ℕ ↦ haarProb (unitaryGroup (Fin (N + 1)) ℂ)
  set g : ℕ → (ℕ × ℕ → ℝ) × (∀ N : ℕ, unitaryGroup (Fin (N + 1)) ℂ) → ℂ :=
    fun n q ↦ (D n + (q.2 n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
      (√(t : ℝ) • gaussianEnsemble β (n + 1) fun p ↦ q.1 (p.1.val, p.2.val)) *
        star (q.2 n : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)).normalizedResolventTrace z
  have hgm (n : ℕ) : Measurable (g n) :=
    measurable_normalizedResolventTrace_add_mul_smul_gaussianEnsemble_corner_mul_star β n (hD n)
      √(t : ℝ) hz
  have hgb (n : ℕ) (q) : ‖g n q‖ ≤ |z.im|⁻¹ := by
    simp only [g, normalizedResolventTrace_eq_normalizedTraceCLM]
    exact (norm_normalizedTraceCLM_apply_le _).trans (((hD n).add
      (isHermitian_mul_mul_conjTranspose _ ((isHermitian_gaussianEnsemble β (n + 1) _).smul
        (IsSelfAdjoint.all _)))).l2_opNorm_inv_sub_smul_one_le hz)
  have hmean (n : ℕ) : ∫ q, g n q ∂(P₀.prod P₁) = ∫ x, (D n + √(t : ℝ) •
      gaussianEnsemble β (n + 1) x).normalizedResolventTrace z
        ∂Measure.pi (fun _ ↦ gaussianReal 0 1) := by
    -- For each fixed sequence of unitaries, the inner mean is the mean of the deformed GUE.
    have hinner (u : ∀ N : ℕ, unitaryGroup (Fin (N + 1)) ℂ) : ∫ ω, g n (ω, u) ∂P₀ =
        ∫ x, (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) x).normalizedResolventTrace z
          ∂Measure.pi (fun _ ↦ gaussianReal 0 1) :=
      ((hasLaw_corner_infinitePi_gaussianReal n).integral_comp
        ((continuous_normalizedResolventTrace_add_mul_smul_gaussianEnsemble_mul_star β (hD n)
          √(t : ℝ) hz).comp (Continuous.prodMk_right (u n))).aestronglyMeasurable).trans
        (integral_normalizedResolventTrace_add_mul_smul_gaussianEnsemble_mul_star hβ (D n)
          √(t : ℝ) z (u n))
    rw [integral_prod_symm _ (.of_bound (hgm n).aestronglyMeasurable _ (.of_forall (hgb n)))]
    simp_rw [hinner, integral_const, probReal_univ, one_smul]
  have h := tendsto_integral_of_dominated_convergence (fun _ ↦ |z.im|⁻¹)
    (fun n ↦ (hgm n).aestronglyMeasurable) (integrable_const _) (fun n ↦ .of_forall (hgb n))
    (ae_tendsto_normalizedResolventTrace_add_haar_conj_smul_gaussianEnsemble hD hDC hν t hz)
  simp only [integral_const, probReal_univ, one_smul] at h
  exact h.congr fun n ↦ (hmean n).trans (hlaw n).symm

/-- **The resolvent of deformed GUE matrices converges almost surely.** Let `D n` be deterministic
Hermitian matrices of uniformly bounded operator norm whose empirical spectral measures converge
weakly to `ν`, and let each array `G n` have independent standard Gaussian coordinates, with any
coupling across `n`. For `β ≠ 1` and every non-real `z`, almost surely the normalized resolvent
trace of `D n + √t • gaussianEnsemble β N (G n)`, `N = n + 1`, tends to the resolvent transform of
`ν ⊞ semicircleReal 0 t` at `z`. -/
theorem ae_tendsto_normalizedResolventTrace_add_smul_gaussianEnsemble (hβ : β ≠ 1)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian) (hDC : ∀ n, ‖D n‖ ≤ C)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν)) (t : ℝ≥0) {z : ℂ}
    (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω)
        ).normalizedResolventTrace z) atTop
      (𝓝 (resolventTransform ((ν : Measure ℝ).freeConv (semicircleReal 0 t)) z)) := by
  -- The fluctuations about the mean vanish almost surely, by Gaussian concentration.
  have hfluct := ae_tendsto_sub_integral_of_lipschitzWith_complex hG
    (c := ‖z.im‖₊⁻¹ ^ 2 * ‖√(t : ℝ)‖₊ * NNReal.sqrt 2)
    (F := fun n x ↦ (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) x.ofLp).normalizedResolventTrace z)
    fun n ↦ by
      convert lipschitzWith_normalizedResolventTrace_add_smul_gaussianEnsemble β (n + 1) (hD n)
        √(t : ℝ) hz using 1
      rw [Nat.cast_add_one, mul_div_assoc]
  filter_upwards [hfluct] with ω hω
  simpa using hω.add
    (tendsto_integral_normalizedResolventTrace_add_smul_gaussianEnsemble hβ hG hD hDC hν t hz)

/-- **The almost sure spectral limit of deformed GUE matrices** (Anderson–Guionnet–Zeitouni,
Theorem 5.4.5; Pastur). Let `D n` be deterministic Hermitian matrices of uniformly bounded operator
norm whose empirical spectral measures converge weakly to `ν`, and let each array `G n` have
independent standard Gaussian coordinates, with any coupling across `n`, so that for `β ≠ 1` the
matrices `gaussianEnsemble β N (G n)`, `N = n + 1`, are GUE matrices. Then almost surely the
empirical spectral measure of `D n + √t • gaussianEnsemble β N (G n)` converges weakly to the free
convolution `ν ⊞ semicircleReal 0 t`. -/
theorem ae_tendsto_spectralMeasure_add_smul_gaussianEnsemble (hβ : β ≠ 1)
    (hG : ∀ n, HasLaw (G n) (Measure.pi fun _ ↦ gaussianReal 0 1) P)
    (hD : ∀ n, (D n).IsHermitian) (hDC : ∀ n, ‖D n‖ ≤ C)
    (hν : Tendsto (fun n ↦ (D n).spectralMeasure (hD n)) atTop (𝓝 ν)) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (D n + √(t : ℝ) • gaussianEnsemble β (n + 1) (G n ω)).spectralMeasure
        ((hD n).add ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).smul (IsSelfAdjoint.all _))))
      atTop (𝓝 ⟨(ν : Measure ℝ).freeConv (semicircleReal 0 t), Measure.isProbabilityMeasure_freeConv
        (isCompact_support_of_tendsto_spectralMeasure (.of_forall hDC) hν)
        (isCompact_support_semicircleReal 0 t)⟩) := by
  refine ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform fun z hz ↦ ?_
  filter_upwards [ae_tendsto_normalizedResolventTrace_add_smul_gaussianEnsemble hβ hG hD hDC hν t
    hz.ne'] with ω hω
  refine hω.congr fun n ↦ ?_
  exact (resolventTransform_spectralMeasure _ _
    (((hD n).add ((isHermitian_gaussianEnsemble β (n + 1) (G n ω)).smul
      (IsSelfAdjoint.all _))).notMem_spectrum_of_im_ne_zero hz.ne')).symm

end TauCeti.Probability
