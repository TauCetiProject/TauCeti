/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.SpectralMeasure.Weighted
public import TauCeti.Analysis.Matrix.Sqrt
public import TauCeti.Probability.Distributions.MarchenkoPastur.Silverstein.Shrinkage
public import Mathlib.Probability.HasLaw
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Resolvent.PopulationCovariance
import TauCeti.Analysis.Matrix.SpectralMeasure.TraceMoments
import TauCeti.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.MeasureTheory.Integral.Bochner.ToComplex
import TauCeti.MeasureTheory.Integral.OneAddOfRealMul.Basic
import TauCeti.MeasureTheory.Integral.OneAddOfRealMul.WeakConvergence
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.Probability.Moments.WeakConvergence
import TauCeti.Probability.RandomMatrix.SampleCovariance.PopulationCovariance.DeterministicEquivalent

/-!
# Nonlinear shrinkage for sample covariance matrices

Let `Xₙ` be the `p(n) × n` corners of an array of independent real or complex entries with common
law of mean zero and unit second absolute moment, with `p(n) / n → y > 0`, and let `Tₙ` be
deterministic positive semidefinite matrices of bounded norm whose empirical spectral measures tend
weakly to `ν`. Let `λᵢ` and `uᵢ` be the eigenvalues and orthonormal eigenvectors of the sample
covariance matrix `Sₙ = Tₙ^{1/2} (Xₙ Xₙᴴ / n) Tₙ^{1/2}`. This file proves that almost surely, for
every `t ≠ 0`,

`p(n)⁻¹ ∑_{λᵢ ≤ t} uᵢ* Tₙ uᵢ → ∫_{(-∞, t]} δ dμ`,

where `μ` is the generalized Marchenko–Pastur law of `ν` and `y`, and `δ` is the Ledoit–Péché weight
`TauCeti.Probability.ledoitPecheWeight y ν`. Among the matrices with the eigenvectors `uᵢ`, the one
with the eigenvalues `uᵢ* Tₙ uᵢ` is closest to `Tₙ` in the Frobenius norm. So on average the sample
eigenvalue `λ` should be replaced by `δ(λ)`; convergence of the individual weights `uᵢ* Tₙ uᵢ` is
not asserted.

The measures `p(n)⁻¹ ∑ᵢ (uᵢ* Tₙ uᵢ) δ_{λᵢ}` have resolvent transforms `p(n)⁻¹ tr (Tₙ (Sₙ - z)⁻¹)`.
In the limit `(Sₙ - z)⁻¹` can be replaced by its deterministic equivalent `(-z • (1 + s • Tₙ))⁻¹`,
where `s` solves Silverstein's equation at `z`, which gives the limit `-z⁻¹ ∫ t / (1 + t s) dν`. As
the masses `p(n)⁻¹ tr Tₙ` tend to the mean of `ν`, the measures converge weakly to `δ μ`.

## Main results

* `TauCeti.Probability.ae_tendsto_integral_weightedSpectralMeasure_sampleCovariance_mul`: weak
  convergence of the weighted spectral measures, for the sample covariance matrix of `Aₙ Xₙ` with
  `Aₙ Aₙᴴ = Tₙ`.
* `TauCeti.Probability.ae_tendsto_weightedSpectralMeasure_real_Iic_sampleCovariance_mul`:
  convergence of their distribution functions away from `0`.
* `TauCeti.Probability.ae_tendsto_inv_mul_sum_eigenvectorBasis_sqrt_mul_sampleCovariance_mul_sqrt`:
  the statement above for `Tₙ^{1/2} (Xₙ Xₙᴴ / n) Tₙ^{1/2}`.

## References

* O. Ledoit, S. Péché, *Eigenvectors of some large sample covariance matrix ensembles*, Probab.
  Theory Related Fields 151 (2011), 233–264, [arXiv:0911.3010](https://arxiv.org/abs/0911.3010),
  Theorems 1.2 and 1.4.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped BoundedContinuousFunction ComplexOrder Matrix.Norms.L2Operator NNReal Topology

namespace TauCeti.Probability

variable {p : ℕ → ℕ} [∀ n, NeZero (p n)] {y : ℝ≥0} {ν : ProbabilityMeasure ℝ}

section Deterministic

variable {T : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℂ} {z s : ℂ}

/-- If the spectral measures of positive semidefinite matrices `Tₙ` tend to `ν`, then the normalized
traces of the products of `Tₙ` with the deterministic equivalents `(-z • (1 + s • Tₙ))⁻¹` tend to
`-z⁻¹ ∫ t / (1 + t s) dν`. -/
private lemma tendsto_inv_mul_trace_mul_resolventDeterministicEquivalent
    (hT : ∀ n, (T n).PosSemidef)
    (hν : Tendsto (fun n ↦ (T n).spectralMeasure (hT n).isHermitian) atTop (𝓝 ν)) (hz : 0 < z.im)
    (hs : s.im ≠ 0) (hsz : 0 ≤ (z * s).im) :
    Tendsto (fun n ↦ (p n : ℂ)⁻¹ * (T n * resolventDeterministicEquivalent (T n) s z).trace) atTop
      (𝓝 (-z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * s) ∂(ν : Measure ℝ))) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hs Complex.zero_im
  have hz0 := Complex.ne_zero_of_im_pos hz
  have hI := integral_inv_one_add_ofReal_mul (ν := (ν : Measure ℝ)) hs
  rw [probReal_univ, Complex.ofReal_one] at hI
  have hlim := ((tendsto_integral_inv_one_add_ofReal_mul_const hν hz hsz
    (.of_forall fun n ↦ (hT n).ae_mem_Ici_spectralMeasure)).const_sub 1).const_mul (-(s * z)⁻¹)
  have hval : -(s * z)⁻¹ * (1 - ∫ t : ℝ, (1 + (t : ℂ) * s)⁻¹ ∂(ν : Measure ℝ)) =
      -z⁻¹ * ∫ t : ℝ, (t : ℂ) / (1 + t * s) ∂(ν : Measure ℝ) := by
    rw [hI]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr fun n ↦ ?_
  have hpn : (p n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne (p n)
  -- `s T Q = -z⁻¹ - Q` for the deterministic equivalent `Q`.
  have hQ : s • (T n * resolventDeterministicEquivalent (T n) s z) =
      -z⁻¹ • (1 : Matrix (Fin (p n)) (Fin (p n)) ℂ) -
        resolventDeterministicEquivalent (T n) s z := by
    have h := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1
      ((hT n).isUnit_neg_smul_one_add_smul hz hsz))
    rw [← resolventDeterministicEquivalent_def, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul] at h
    rw [← h, smul_smul, neg_mul_neg, inv_mul_cancel₀ hz0, one_smul, add_sub_cancel_left]
  have htr := congrArg Matrix.trace hQ
  rw [trace_smul, trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul,
    smul_eq_mul] at htr
  have h := (hT n).inv_mul_trace_resolventDeterministicEquivalent hz hsz
  rw [Fintype.card_fin] at h
  have h' : ∫ t : ℝ, (1 + (t : ℂ) * s)⁻¹ ∂((T n).spectralMeasure (hT n).isHermitian : Measure ℝ) =
      -z * ((p n : ℂ)⁻¹ * (resolventDeterministicEquivalent (T n) s z).trace) := by
    rw [h, ← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hz0, one_mul]
  rw [h']
  refine mul_left_cancel₀ hs0 ?_
  have h₂ := congrArg ((p n : ℂ)⁻¹ * ·) htr
  rw [mul_left_comm s (p n : ℂ)⁻¹, h₂]
  field_simp
  ring

end Deterministic

section Transform

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The means of the spectral measures of positive semidefinite matrices of bounded norm converge if
the spectral measures do. -/
private lemma tendsto_inv_mul_re_trace {T : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) 𝕜} {b : ℝ}
    (hT : ∀ n, (T n).IsHermitian) (hb : ∀ᶠ n in atTop, ‖T n‖ ≤ b)
    (hν : Tendsto (fun n ↦ (T n).spectralMeasure (hT n)) atTop (𝓝 ν)) :
    Integrable (fun t ↦ t) (ν : Measure ℝ) ∧
      Tendsto (fun n ↦ (p n : ℝ)⁻¹ * RCLike.re (T n).trace) atTop
        (𝓝 (∫ t, t ∂(ν : Measure ℝ))) := by
  have hK : ∀ᶠ n in atTop,
      ((T n).spectralMeasure (hT n) : Measure ℝ) (Metric.closedBall 0 b)ᶜ = 0 := by
    filter_upwards [hb] with n hn
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(hT n).ae_norm_le_l2_opNorm_spectralMeasure] with t ht
    simpa using ht.trans hn
  constructor
  · have hνK := ProbabilityMeasure.measure_compl_eq_zero_of_tendsto Metric.isClosed_closedBall hK hν
    refine Integrable.of_bound measurable_id.aestronglyMeasurable b ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hνK] with t ht
    simpa using ht
  · have h := ProbabilityMeasure.tendsto_integral_pow_of_tendsto hν (isCompact_closedBall 0 b) hK 1
    simp only [integral_pow_spectralMeasure, Fintype.card_fin] at h
    simpa only [pow_one] using h

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {x : ℕ × ℕ → Ω → 𝕜} {μ : Measure 𝕜} {A : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) 𝕜} {a : ℝ}

/-- The resolvent transforms of the weighted spectral measures converge almost surely. -/
private lemma ae_tendsto_resolventTransform_weightedSpectralMeasure
    (hx : ∀ ij, HasLaw (x ij) μ P) (hindep : iIndepFun x P) (hmean : ∫ w, w ∂μ = 0)
    (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1) (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ a)
    (hν : Tendsto (fun n ↦ (A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) {z : ℂ} (hz : 0 < z.im) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ resolventTransform ((isHermitian_sampleCovariance (A n *
      Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)).weightedSpectralMeasure
        (A n * (A n)ᴴ)) z) atTop (𝓝 (-z⁻¹ * ∫ t : ℝ, (t : ℂ) /
          (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂(ν : Measure ℝ))) := by
  have hT n : (A n * (A n)ᴴ).PosSemidef := posSemidef_self_mul_conjTranspose _
  have hν₀ : ∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t :=
    ae_nonneg_of_tendsto_spectralMeasure (.of_forall hT) hν
  have hs := isSilversteinSolution_generalizedMarchenkoPasturCompanion hν₀ hy hz
  let f := toComplexStarAlgHom 𝕜
  have hf : Measurable f := (continuous_toComplexStarAlgHom 𝕜).measurable
  have hTf (n : ℕ) : (A n).map f * ((A n).map f)ᴴ = (A n * (A n)ᴴ).map f := by
    rw [Matrix.map_mul, conjTranspose_map _ (map_star f)]
  have hT' n : ((A n * (A n)ᴴ).map f).PosSemidef := hTf n ▸ posSemidef_self_mul_conjTranspose _
  have hν' : Tendsto (fun n ↦ ((A n * (A n)ᴴ).map f).spectralMeasure (hT' n).isHermitian) atTop
      (𝓝 ν) := by
    simpa only [spectralMeasure_map] using hν
  have hA' : ∀ᶠ n in atTop, ‖(A n).map f‖ ≤ a := by
    simpa only [l2_opNorm_map_starAlgHom] using hA
  have hB' : ∀ᶠ n in atTop, ‖(A n * (A n)ᴴ).map f‖ ≤ a * a := hA'.mono fun n hn ↦ by
    rw [← hTf, l2_opNorm_mul_conjTranspose_self]
    exact mul_self_le_mul_self (norm_nonneg _) hn
  filter_upwards [ae_tendsto_inv_mul_trace_mul_sub_resolventDeterministicEquivalent
    (A := fun n ↦ (A n).map f) (B := fun n ↦ (A n * (A n)ᴴ).map f)
    (fun ij ↦ (hasLaw_map hf.aemeasurable).fun_comp (hx ij))
    (hindep.comp (fun _ ↦ f) (fun _ ↦ hf))
    (by rw [integral_id_map_toComplexStarAlgHom, hmean, map_zero])
    ((integral_comp_norm_map_toComplexStarAlgHom μ (· ^ 2)).trans hvar) hA' hB'
    (by simpa only [hTf] using hν') hp hy hz hs] with ω hω
  have h := hω.add (tendsto_inv_mul_trace_mul_resolventDeterministicEquivalent hT' hν' hz
    hs.im_pos.ne' (hs.im_mul_nonneg hν₀))
  rw [zero_add] at h
  refine h.congr fun n ↦ ?_
  have hX : (A n).map f * Matrix.of (fun (i : Fin (p n)) (j : Fin n) ↦ f (x (i, j) ω)) =
      (A n * Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω).map f := by
    rw [Matrix.map_mul]
    refine congrArg _ ?_
    ext i j
    simp only [Matrix.map_apply, Matrix.of_apply]
  rw [IsHermitian.resolventTransform_weightedSpectralMeasure _ (hT n) hz.ne', Fintype.card_fin,
    ← sampleCovariance_map]
  simp only [hTf, hX, Matrix.mul_sub, trace_sub, f]
  ring

/-- The masses of the weighted spectral measures converge, and almost surely their resolvent
transforms converge on a dense set. -/
private lemma ae_exists_dense_tendsto_resolventTransform_weightedSpectralMeasure
    (hx : ∀ ij, HasLaw (x ij) μ P) (hindep : iIndepFun x P) (hmean : ∫ w, w ∂μ = 0)
    (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1) (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ a)
    (hν : Tendsto (fun n ↦ (A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) :
    ∀ᵐ ω ∂P, ∃ D : Set ℂ, {z : ℂ | 0 < z.im} ⊆ closure D ∧ ∀ z ∈ D, 0 < z.im →
      Tendsto (fun n ↦ resolventTransform ((isHermitian_sampleCovariance (A n *
        Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)).weightedSpectralMeasure
          (A n * (A n)ᴴ)) z) atTop (𝓝 (-z⁻¹ * ∫ t : ℝ, (t : ℂ) /
            (1 + t * generalizedMarchenkoPasturCompanion y ν z) ∂(ν : Measure ℝ))) := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℂ
  filter_upwards [(ae_ball_iff hDc).2 fun z _ ↦ eventually_imp_distrib_left.2 fun hz ↦
    ae_tendsto_resolventTransform_weightedSpectralMeasure hx hindep hmean hvar hA hν hp hy hz]
    with ω hω
  exact ⟨D, hD.closure_eq ▸ Set.subset_univ _, hω⟩

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The normalized traces of `Aₙ Aₙᴴ` tend to the mean of the limiting population law. -/
private lemma tendsto_mass_weightedSpectralMeasure (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ a)
    (hν : Tendsto (fun n ↦ (A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν))
    {S : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) 𝕜} (hS : ∀ n, (S n).IsHermitian) :
    Integrable (fun t ↦ t) (ν : Measure ℝ) ∧
      Tendsto (fun n ↦ ((hS n).weightedSpectralMeasure (A n * (A n)ᴴ)).real Set.univ) atTop
        (𝓝 (∫ t, t ∂(ν : Measure ℝ))) := by
  have h := tendsto_inv_mul_re_trace (fun n ↦ isHermitian_mul_conjTranspose_self (A n))
    (hA.mono fun n hn ↦ by
      rw [l2_opNorm_mul_conjTranspose_self]
      exact mul_self_le_mul_self (norm_nonneg _) hn) hν
  refine ⟨h.1, h.2.congr fun n ↦ ?_⟩
  rw [(hS n).weightedSpectralMeasure_real_univ (posSemidef_self_mul_conjTranspose _),
    Fintype.card_fin]

/-- **Nonlinear shrinkage for sample covariance matrices.** Let `x` be an array of independent real
or complex entries with common law of mean zero and unit second absolute moment, let `Xₙ` be its
top-left `p(n) × n` corner, with `p(n) / n → y > 0`, and let `Aₙ` be deterministic matrices of
bounded norm such that the empirical spectral measures of `Tₙ = Aₙ Aₙᴴ` tend weakly to `ν`. Then
almost surely the spectral measures of the sample covariances of `Aₙ Xₙ` weighted by `Tₙ` tend
weakly to the measure with density `ledoitPecheWeight y ν` with respect to the generalized
Marchenko–Pastur law. -/
theorem ae_tendsto_integral_weightedSpectralMeasure_sampleCovariance_mul
    (hx : ∀ ij, HasLaw (x ij) μ P) (hindep : iIndepFun x P) (hmean : ∫ w, w ∂μ = 0)
    (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1) (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ a)
    (hν : Tendsto (fun n ↦ (A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) :
    ∀ᵐ ω ∂P, ∀ f : ℝ →ᵇ ℝ, Tendsto (fun n ↦ ∫ t, f t ∂(isHermitian_sampleCovariance (A n *
      Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)).weightedSpectralMeasure
        (A n * (A n)ᴴ)) atTop (𝓝 (∫ t, ledoitPecheWeight y ν t * f t
          ∂(generalizedMarchenkoPastur y ν : Measure ℝ))) := by
  have hν₀ : ∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t := ae_nonneg_of_tendsto_spectralMeasure
    (.of_forall fun n ↦ posSemidef_self_mul_conjTranspose (A n)) hν
  filter_upwards [ae_exists_dense_tendsto_resolventTransform_weightedSpectralMeasure hx hindep hmean
    hvar hA hν hp hy] with ω ⟨D, hD, hω⟩ f
  obtain ⟨hint, hmass⟩ := tendsto_mass_weightedSpectralMeasure hA hν fun n ↦
    isHermitian_sampleCovariance (A n * Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)
  exact tendsto_integral_ledoitPecheWeight_mul (ρs := fun n ↦ ⟨_, inferInstance⟩) hν₀ hy hint hD
    hmass hω f

/-- **Nonlinear shrinkage, distribution functions.** Under the hypotheses of
`ae_tendsto_integral_weightedSpectralMeasure_sampleCovariance_mul`, almost surely the distribution
functions of the spectral measures of the sample covariances of `Aₙ Xₙ` weighted by `Aₙ Aₙᴴ`
converge, at every `t ≠ 0`, to the integral of `ledoitPecheWeight y ν` over `(-∞, t]`. -/
theorem ae_tendsto_weightedSpectralMeasure_real_Iic_sampleCovariance_mul
    (hx : ∀ ij, HasLaw (x ij) μ P) (hindep : iIndepFun x P) (hmean : ∫ w, w ∂μ = 0)
    (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1) (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ a)
    (hν : Tendsto (fun n ↦ (A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, t ≠ 0 → Tendsto (fun n ↦ ((isHermitian_sampleCovariance (A n *
      Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)).weightedSpectralMeasure
        (A n * (A n)ᴴ)).real (Set.Iic t)) atTop (𝓝 (∫ u in Set.Iic t, ledoitPecheWeight y ν u
          ∂(generalizedMarchenkoPastur y ν : Measure ℝ))) := by
  have hν₀ : ∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t := ae_nonneg_of_tendsto_spectralMeasure
    (.of_forall fun n ↦ posSemidef_self_mul_conjTranspose (A n)) hν
  filter_upwards [ae_exists_dense_tendsto_resolventTransform_weightedSpectralMeasure hx hindep hmean
    hvar hA hν hp hy] with ω ⟨D, hD, hω⟩ t ht
  obtain ⟨hint, hmass⟩ := tendsto_mass_weightedSpectralMeasure hA hν fun n ↦
    isHermitian_sampleCovariance (A n * Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)
  exact tendsto_measureReal_Iic_ledoitPecheWeight (ρs := fun n ↦ ⟨_, inferInstance⟩) hν₀ hy hint hD
    hmass hω ht

open scoped MatrixOrder in
/-- **The Ledoit–Péché theorem.** Let `Xₙ` be the `p(n) × n` corners of an array of independent real
or complex entries with common law of mean zero and unit second absolute moment, with
`p(n) / n → y > 0`, and let `Tₙ` be deterministic positive semidefinite matrices of bounded norm
whose empirical spectral measures tend weakly to `ν`. Let `λᵢ` and `uᵢ` be the eigenvalues and
orthonormal eigenvectors of `Tₙ^{1/2} (Xₙ Xₙᴴ / n) Tₙ^{1/2}`. Then almost surely, for every `t ≠ 0`,
the averages `p(n)⁻¹ ∑_{λᵢ ≤ t} uᵢ* Tₙ uᵢ` tend to the integral of `ledoitPecheWeight y ν` over
`(-∞, t]` with respect to the generalized Marchenko–Pastur law. -/
theorem ae_tendsto_inv_mul_sum_eigenvectorBasis_sqrt_mul_sampleCovariance_mul_sqrt
    {T : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) 𝕜} {b : ℝ} (hT : ∀ n, (T n).PosSemidef)
    (hx : ∀ ij, HasLaw (x ij) μ P) (hindep : iIndepFun x P) (hmean : ∫ w, w ∂μ = 0)
    (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1) (hTb : ∀ᶠ n in atTop, ‖T n‖ ≤ b)
    (hν : Tendsto (fun n ↦ (T n).spectralMeasure (hT n).isHermitian) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, t ≠ 0 →
      let hS n := isHermitian_sqrt_mul_mul_sqrt (T n) (isHermitian_sampleCovariance
        (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω))
      Tendsto (fun n ↦ (p n : ℝ)⁻¹ * ∑ i with (hS n).eigenvalues i ≤ t,
        RCLike.re (star ⇑((hS n).eigenvectorBasis i) ⬝ᵥ T n *ᵥ ⇑((hS n).eigenvectorBasis i))) atTop
          (𝓝 (∫ u in Set.Iic t, ledoitPecheWeight y ν u
            ∂(generalizedMarchenkoPastur y ν : Measure ℝ))) := by
  have hsqrt (n : ℕ) : (CFC.sqrt (T n))ᴴ = CFC.sqrt (T n) :=
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg (T n))).isHermitian
  have hsq (n : ℕ) : CFC.sqrt (T n) * (CFC.sqrt (T n))ᴴ = T n := by
    rw [hsqrt, CFC.sqrt_mul_sqrt_self _ (hT n).nonneg]
  have hsandwich (n : ℕ) (M : Matrix (Fin (p n)) (Fin n) 𝕜) :
      sampleCovariance (CFC.sqrt (T n) * M) =
        CFC.sqrt (T n) * sampleCovariance M * CFC.sqrt (T n) := by
    rw [sampleCovariance_def, sampleCovariance_def, conjTranspose_mul, hsqrt, Matrix.mul_smul,
      Matrix.smul_mul]
    simp only [Matrix.mul_assoc]
  have hnorm : ∀ᶠ n in atTop, ‖CFC.sqrt (T n)‖ ≤ √b := hTb.mono fun n hn ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rwa [sq, ← l2_opNorm_mul_conjTranspose_self, hsq]
  have h := ae_tendsto_weightedSpectralMeasure_real_Iic_sampleCovariance_mul
    (A := fun n ↦ CFC.sqrt (T n)) (ν := ν) hx hindep hmean hvar hnorm
      (by simpa only [hsq] using hν) hp hy
  simp only [hsandwich, hsq] at h
  filter_upwards [h] with ω hω t ht
  refine (hω t ht).congr fun n ↦ ?_
  rw [IsHermitian.weightedSpectralMeasure_real_Iic _ (hT n), Fintype.card_fin]

end Transform

end TauCeti.Probability
