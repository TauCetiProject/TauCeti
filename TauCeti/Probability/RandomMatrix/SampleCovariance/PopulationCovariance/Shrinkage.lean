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
import TauCeti.MeasureTheory.Integral.Bochner.ToComplex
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

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} {x : ℕ × ℕ → Ω → 𝕜} {μ : Measure 𝕜}
  {A : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) 𝕜} {a : ℝ}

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
  have hT' n : ((A n * (A n)ᴴ).map f).PosSemidef :=
    map_mul_conjTranspose_map (A n) f ▸ posSemidef_self_mul_conjTranspose _
  have hν' : Tendsto (fun n ↦ ((A n * (A n)ᴴ).map f).spectralMeasure (hT' n).isHermitian) atTop
      (𝓝 ν) := by
    simpa only [spectralMeasure_map] using hν
  have hA' : ∀ᶠ n in atTop, ‖(A n).map f‖ ≤ a := by
    simpa only [l2_opNorm_map_starAlgHom] using hA
  have hB' : ∀ᶠ n in atTop, ‖(A n * (A n)ᴴ).map f‖ ≤ a * a := hA'.mono fun n hn ↦ by
    rw [← map_mul_conjTranspose_map, l2_opNorm_mul_conjTranspose_self]
    exact mul_self_le_mul_self (norm_nonneg _) hn
  filter_upwards [ae_tendsto_inv_mul_trace_mul_sub_resolventDeterministicEquivalent
    (A := fun n ↦ (A n).map f) (B := fun n ↦ (A n * (A n)ᴴ).map f)
    (fun ij ↦ (hasLaw_map hf.aemeasurable).fun_comp (hx ij))
    (hindep.comp (fun _ ↦ f) (fun _ ↦ hf))
    (by rw [integral_id_map_toComplexStarAlgHom, hmean, map_zero])
    ((integral_comp_norm_map_toComplexStarAlgHom μ (· ^ 2)).trans hvar) hA' hB'
    (by simpa only [map_mul_conjTranspose_map] using hν') hp hy hz hs] with ω hω
  have hQ := tendsto_inv_mul_trace_mul_resolventDeterministicEquivalent hT' hν' hz hs.ne_zero
    (hs.im_mul_nonneg hν₀)
  simp only [Fintype.card_fin] at hQ
  have h := hω.add hQ
  rw [zero_add] at h
  refine h.congr fun n ↦ ?_
  have hS := isHermitian_sampleCovariance (A n * Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦
    x (i, j) ω)
  rw [hS.resolventTransform_weightedSpectralMeasure (hT n)
    ((hS.map f (map_star f)).notMem_spectrum_of_im_ne_zero hz.ne'), Fintype.card_fin,
    ← sampleCovariance_map_mul_of]
  simp only [map_mul_conjTranspose_map, Matrix.mul_sub, trace_sub, f]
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
  have hb : ∀ᶠ n in atTop, ‖A n * (A n)ᴴ‖ ≤ a * a := hA.mono fun n hn ↦ by
    rw [l2_opNorm_mul_conjTranspose_self]
    exact mul_self_le_mul_self (norm_nonneg _) hn
  refine ⟨.of_bound measurable_id.aestronglyMeasurable (a * a)
    (ae_norm_le_of_tendsto_spectralMeasure hb hν), ?_⟩
  have h := (RCLike.continuous_re.tendsto _).comp
    (tendsto_normalized_trace_pow_of_tendsto_spectralMeasure hb hν 1)
  simp only [pow_one, RCLike.ofReal_re] at h
  refine h.congr fun n ↦ ?_
  rw [(hS n).weightedSpectralMeasure_real_univ (posSemidef_self_mul_conjTranspose _),
    Function.comp_apply, ← RCLike.ofReal_natCast, ← RCLike.ofReal_inv, RCLike.re_ofReal_mul]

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
  have hnorm : ∀ᶠ n in atTop, ‖CFC.sqrt (T n)‖ ≤ √b := hTb.mono fun n hn ↦ by
    refine Real.le_sqrt_of_sq_le ?_
    rwa [sq, ← l2_opNorm_mul_conjTranspose_self, (hT n).sqrt_mul_conjTranspose_sqrt]
  have h := ae_tendsto_weightedSpectralMeasure_real_Iic_sampleCovariance_mul
    (A := fun n ↦ CFC.sqrt (T n)) (ν := ν) hx hindep hmean hvar hnorm
      (by simpa only [(hT _).sqrt_mul_conjTranspose_sqrt] using hν) hp hy
  simp only [(hT _).sqrt_mul_conjTranspose_sqrt, sampleCovariance_mul] at h
  simp only [conjTranspose_sqrt] at h
  filter_upwards [h] with ω hω t ht
  refine (hω t ht).congr fun n ↦ ?_
  rw [IsHermitian.weightedSpectralMeasure_real_Iic _ (hT n), Fintype.card_fin]

end TauCeti.Probability
