/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.MarchenkoPastur.Generalized
public import TauCeti.Probability.RandomMatrix.SampleCovariance.MarchenkoPastur
public import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Matrix.SpectralMeasure.TraceMoments
import TauCeti.Analysis.Matrix.SpectralMeasure.Truncation
import TauCeti.Probability.RandomMatrix.PopulationCovariance.DeterministicEquivalent
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# The limiting law of sample covariance matrices with a general population covariance

Let `Xₙ` be the `p(n) × n` corners of an array of independent real or complex entries with common
law of mean zero and unit second absolute moment, with `p(n) / n → y > 0`, and let `Aₙ` be
deterministic matrices such that the spectral measures of the population covariances `Tₙ = Aₙ Aₙᴴ`
tend weakly to a probability measure `ν`. This file proves that the spectral measures of the sample
covariances of `Aₙ Xₙ` tend weakly, almost surely, to the generalized Marchenko–Pastur law
`TauCeti.Probability.generalizedMarchenkoPastur y ν`. The norms of the `Aₙ` need not be bounded, `ν`
need not have moments, and no moment of the entries beyond the second is assumed. With
`Aₙ = Tₙ^{1/2}` this is the limiting law of `Tₙ^{1/2} (Xₙ Xₙᴴ / n) Tₙ^{1/2}`.

If the `Aₙ` have bounded norm, the normalized trace of the deterministic equivalent
`(-z • (1 + s • Tₙ))⁻¹` tends to the resolvent transform of the limiting law, by the integral form
of Silverstein's equation. In general, truncate the singular values of `Aₙ` at `√(j + 1)`: by the
rank inequality the resolvent transforms change by at most a constant times the mass of the spectral
measure of `Tₙ` above `j + 1`, and the limiting laws of the truncated matrices tend to
`generalizedMarchenkoPastur y ν` as `j → ∞` by its weak continuity in `ν`.

For `ν = δ₁` the limit is `MP_y` (`TauCeti.Probability.generalizedMarchenkoPastur_dirac_one`), and
for compactly supported `ν` of nonzero mean it is the free multiplicative convolution `MP_y ⊠ ν`
(`TauCeti.Probability.generalizedMarchenkoPastur_eq_freeMulConv`).

## Main results

* `TauCeti.Probability.ae_tendsto_spectralMeasure_sampleCovariance_mul`: the limiting law of the
  sample covariances of `Aₙ Xₙ`.
* `TauCeti.Probability.ae_tendsto_spectralMeasure_sqrt_mul_sampleCovariance_mul_sqrt`: the limiting
  law of `Tₙ^{1/2} (Xₙ Xₙᴴ / n) Tₙ^{1/2}` for positive semidefinite `Tₙ`.

## References

* J. W. Silverstein, *Strong convergence of the empirical distribution of eigenvalues of large
  dimensional random matrices*, J. Multivariate Anal. 55 (1995), 331–339.
* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), 611–677, Theorem 3.4 and Remark 3.2.
* Z. D. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed.,
  Springer, 2010, Chapter 4.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix.Norms.L2Operator NNReal Topology

namespace TauCeti.Probability

variable {p : ℕ → ℕ} [∀ n, NeZero (p n)] {y : ℝ≥0} {ν : ProbabilityMeasure ℝ}

/-- The laws `ν` truncated at `j + 1` tend to `ν`. -/
private lemma tendsto_map_min (ν : ProbabilityMeasure ℝ) :
    Tendsto (fun j : ℕ ↦ ν.map (fun t ↦ min t (j + 1 : ℝ))) atTop (𝓝 ν) := by
  have hid : (Measure.map id (ν : Measure ℝ)).toProbabilityMeasure = ν :=
    ProbabilityMeasure.toMeasure_injective (by simp)
  have h := (tendstoInDistribution_of_ae_tendsto (μ' := (ν : Measure ℝ)) (l := atTop) (Z := id)
    (X := fun (j : ℕ) t ↦ min t (j + 1 : ℝ)) (fun j ↦ by fun_prop) aemeasurable_id
    (.of_forall fun t ↦ tendsto_const_nhds.congr' <| (eventually_ge_atTop ⌈t⌉₊).mono fun j hj ↦
      (min_eq_left ((Nat.ceil_le.1 hj).trans (by linarith))).symm)).tendsto
  rwa [hid] at h

/-- The mass of `ν` above `j + 1` tends to zero. -/
private lemma tendsto_measure_Ici (ν : ProbabilityMeasure ℝ) :
    Tendsto (fun j : ℕ ↦ (ν : Measure ℝ) (Set.Ici (j + 1 : ℝ))) atTop (𝓝 0) := by
  have h := tendsto_measure_iInter_atTop (μ := (ν : Measure ℝ))
    (s := fun j : ℕ ↦ Set.Ici (j + 1 : ℝ)) (fun _ ↦ measurableSet_Ici.nullMeasurableSet)
    (fun i j hij ↦ Set.Ici_subset_Ici.2 (by gcongr)) ⟨0, measure_ne_top _ _⟩
  have he : ⋂ j : ℕ, Set.Ici (j + 1 : ℝ) = ∅ :=
    Set.eq_empty_of_forall_notMem fun t ht ↦ by
      have := Set.mem_iInter.1 ht ⌈t⌉₊
      linarith [Set.mem_Ici.1 this, Nat.le_ceil t]
  rwa [he, measure_empty] at h

/-- Changing the factor `A` of the data `A X` into `A'` changes the resolvent transform of the
spectral measure of the sample covariance by at most `2 rank (A - A') / (m |Im z|)`. -/
private lemma norm_resolventTransform_sampleCovariance_mul_sub_le {m n : ℕ} [NeZero m]
    (A A' : Matrix (Fin m) (Fin m) ℂ) (X : Matrix (Fin m) (Fin n) ℂ) {z : ℂ} (hz : z.im ≠ 0) :
    ‖resolventTransform ((sampleCovariance (A * X)).spectralMeasure
      (isHermitian_sampleCovariance _) : Measure ℝ) z - resolventTransform
        ((sampleCovariance (A' * X)).spectralMeasure (isHermitian_sampleCovariance _) :
          Measure ℝ) z‖ ≤ 2 * (A - A').rank / (m * |z.im|) := by
  refine (IsHermitian.norm_resolventTransform_spectralMeasure_sub_le_rank _ _ hz).trans ?_
  have hle : (sampleCovariance (A * X) - sampleCovariance (A' * X)).rank ≤ 2 * (A - A').rank := by
    refine (rank_sampleCovariance_sub_le _ _).trans (Nat.mul_le_mul_left 2 ?_)
    rw [← Matrix.sub_mul]
    exact rank_mul_le_left _ _
  rw [Fintype.card_fin]
  gcongr
  exact_mod_cast hle

section Truncation

variable {A : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℂ}
  {A' : ℕ → (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℂ}
  {X : (n : ℕ) → Matrix (Fin (p n)) (Fin n) ℂ}

/-- If `Aₙ` is approximated by `A'ⱼₙ`, up to a perturbation whose relative rank is at most the mass
above `j + 1` of the spectral measure of `Aₙ Aₙᴴ`, and if for each `j` the spectral measures of the
sample covariances of `A'ⱼₙ Xₙ` tend to the generalized Marchenko–Pastur law of the truncation of
`ν` at `j + 1`, then the spectral measures of the sample covariances of `Aₙ Xₙ` tend to the
generalized Marchenko–Pastur law of `ν`. -/
private lemma tendsto_spectralMeasure_sampleCovariance_mul_of_truncation
    (hν : Tendsto (fun n ↦ (A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν)) (hy : y ≠ 0)
    (hrank : ∀ j n, ((A n - A' j n).rank : ℝ) ≤ p n * ((A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _) : Measure ℝ).real (Set.Ioi (j + 1 : ℝ)))
    (h : ∀ j : ℕ, Tendsto (fun n ↦ (sampleCovariance (A' j n * X n)).spectralMeasure
      (isHermitian_sampleCovariance _)) atTop
        (𝓝 (generalizedMarchenkoPastur y (ν.map (fun t ↦ min t (j + 1 : ℝ)) : Measure ℝ)))) :
    Tendsto (fun n ↦ (sampleCovariance (A n * X n)).spectralMeasure
      (isHermitian_sampleCovariance _)) atTop (𝓝 (generalizedMarchenkoPastur y ν)) := by
  have hν₀ : ∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t := ae_nonneg_of_tendsto_spectralMeasure
    (.of_forall fun n ↦ posSemidef_self_mul_conjTranspose (A n)) hν
  refine ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform.2 fun z hz ↦ ?_
  -- The limits for the truncated populations tend to the limit for `ν`.
  have hlaw := ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform.1
    (tendsto_generalizedMarchenkoPastur (tendsto_map_min ν) tendsto_const_nhds hy
      (.of_forall fun j ↦ by
        rw [ProbabilityMeasure.toMeasure_map, ae_map_iff (by fun_prop) measurableSet_Ici]
        exact hν₀.mono fun t ht ↦ le_min ht (by positivity))) z hz
  -- The perturbation of the transforms by the truncation at `j + 1`.
  have hpert (j n : ℕ) : ‖resolventTransform ((sampleCovariance (A n * X n)).spectralMeasure
      (isHermitian_sampleCovariance _) : Measure ℝ) z - resolventTransform
        ((sampleCovariance (A' j n * X n)).spectralMeasure (isHermitian_sampleCovariance _) :
          Measure ℝ) z‖ ≤ 2 / z.im * ((A n * (A n)ᴴ).spectralMeasure
            (isHermitian_mul_conjTranspose_self _) : Measure ℝ).real (Set.Ioi (j + 1 : ℝ)) := by
    have hpn : (0 : ℝ) < p n := by exact_mod_cast (NeZero.pos (p n))
    refine (norm_resolventTransform_sampleCovariance_mul_sub_le _ _ _ hz.ne').trans ?_
    rw [abs_of_pos hz, div_le_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (hrank j n) zero_le_two).trans_eq ?_
    field_simp
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hmass : ∀ᶠ j : ℕ in atTop,
      (ν : Measure ℝ) (Set.Ici (j + 1 : ℝ)) < ENNReal.ofReal (z.im * ε / 6) :=
    (tendsto_measure_Ici ν).eventually_lt_const (by positivity)
  obtain ⟨j, hj, hjlaw⟩ :=
    (hmass.and (Metric.tendsto_nhds.1 hlaw (ε / 3) (by positivity))).exists
  have hjn := eventually_lt_of_limsup_lt
    ((ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν isClosed_Ici).trans_lt hj)
  filter_upwards [hjn, Metric.tendsto_nhds.1
    (ProbabilityMeasure.tendsto_iff_tendsto_resolventTransform.1 (h j) z hz) (ε / 3)
      (by positivity)] with n h₁ h₂
  have h₃ : ((A n * (A n)ᴴ).spectralMeasure (isHermitian_mul_conjTranspose_self _) :
      Measure ℝ).real (Set.Ioi (j + 1 : ℝ)) < z.im * ε / 6 :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).1
      ((measure_mono Set.Ioi_subset_Ici_self).trans_lt h₁)
  have h₄ : 2 / z.im * (z.im * ε / 6) = ε / 3 := by
    field_simp
    norm_num
  have h₅ := (hpert j n).trans_lt ((mul_lt_mul_of_pos_left h₃ (by positivity)).trans_eq h₄)
  rw [← dist_eq_norm] at h₅
  linarith [dist_triangle4 (resolventTransform ((sampleCovariance (A n * X n)).spectralMeasure
      (isHermitian_sampleCovariance _) : Measure ℝ) z) (resolventTransform
        ((sampleCovariance (A' j n * X n)).spectralMeasure (isHermitian_sampleCovariance _) :
          Measure ℝ) z) (resolventTransform (generalizedMarchenkoPastur y
            (ν.map (fun t ↦ min t (j + 1 : ℝ)) : Measure ℝ) : Measure ℝ) z)
      (resolventTransform (generalizedMarchenkoPastur y ν : Measure ℝ) z)]

end Truncation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

section Complex

variable {A : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℂ} {x : ℕ × ℕ → Ω → ℂ} {μ : Measure ℂ}

/-- The limiting law for complex entries and populations of bounded norm. -/
private lemma ae_tendsto_spectralMeasure_sampleCovariance_mul_of_norm_le {a : ℝ}
    (hx : ∀ ij, HasLaw (x ij) μ P) (hindep : iIndepFun x P) (hmean : ∫ w, w ∂μ = 0)
    (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1) (hA : ∀ n, ‖A n‖ ≤ a)
    (hν : Tendsto (fun n ↦ (A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (sampleCovariance (A n *
      Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)).spectralMeasure
        (isHermitian_sampleCovariance _)) atTop (𝓝 (generalizedMarchenkoPastur y ν)) := by
  have hT n : (A n * (A n)ᴴ).PosSemidef := posSemidef_self_mul_conjTranspose _
  have hν₀ : ∀ᵐ t ∂(ν : Measure ℝ), 0 ≤ t :=
    ae_nonneg_of_tendsto_spectralMeasure (.of_forall hT) hν
  refine ProbabilityMeasure.ae_tendsto_of_ae_tendsto_resolventTransform fun z hz ↦ ?_
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  set m := resolventTransform (generalizedMarchenkoPastur y ν : Measure ℝ) z with hm
  have hs := isSilversteinSolution_generalizedMarchenkoPastur hν₀ hy hz
  have hsz := hs.im_mul_nonneg hν₀
  have hsI := (isSilversteinSolution_iff_mul_integral_inv_one_add hz hs.im_pos.le).1 hs
  rw [← hm] at hs hsz hsI
  set s := (y : ℂ) * m - (1 - (y : ℝ)) * z⁻¹ with hsdef
  -- The normalized traces of the deterministic equivalents tend to `m`.
  have hQ : Tendsto (fun n ↦ (p n : ℂ)⁻¹ * (covarianceEquivalent (A n * (A n)ᴴ) s z).trace) atTop
      (𝓝 m) := by
    have hy' : ((y : ℝ) : ℂ) ≠ 0 := by simpa using hy
    have hI : -z⁻¹ * ∫ t, (1 + (t : ℂ) * s)⁻¹ ∂(ν : Measure ℝ) = m := by
      refine mul_left_cancel₀ hy' ?_
      rw [mul_left_comm, hsI, hsdef]
      field_simp
      ring
    rw [← hI]
    refine ((tendsto_integral_inv_one_add_ofReal_mul_const hν hz hsz
      (.of_forall fun n ↦ (hT n).ae_mem_Ici_spectralMeasure)).const_mul (-z⁻¹)).congr
        fun n ↦ ?_
    rw [← normalizedTrace_covarianceEquivalent (hT n) hz hsz, Fintype.card_fin]
  filter_upwards [ae_tendsto_normalizedTrace_mul_sub_covarianceEquivalent (B := fun _ ↦ 1) hx hindep
    hmean hvar (.of_forall hA) (.of_forall fun n ↦ l2_opNorm_one_le) hν hp hy hz hs] with ω hω
  refine (zero_add m ▸ hω.add hQ).congr fun n ↦ ?_
  rw [resolventTransform_spectralMeasure _ _
    ((isHermitian_sampleCovariance _).notMem_spectrum_of_im_ne_zero hz.ne'),
    normalizedResolventTrace_def, Fintype.card_fin, one_mul, trace_sub]
  ring

/-- The limiting law for complex entries. -/
private lemma ae_tendsto_spectralMeasure_sampleCovariance_mul_complex
    (hx : ∀ ij, HasLaw (x ij) μ P) (hindep : iIndepFun x P) (hmean : ∫ w, w ∂μ = 0)
    (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1) (hν : Tendsto (fun n ↦ (A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (sampleCovariance (A n *
      Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)).spectralMeasure
        (isHermitian_sampleCovariance _)) atTop (𝓝 (generalizedMarchenkoPastur y ν)) := by
  choose A' hnorm hmap hrank using fun j n : ℕ ↦
    exists_norm_sq_le_and_spectralMeasure_eq_map_min (A n) (by positivity : (0 : ℝ) ≤ j + 1)
  have h (j : ℕ) := ae_tendsto_spectralMeasure_sampleCovariance_mul_of_norm_le (A := A' j)
    (ν := ν.map (fun t ↦ min t (j + 1 : ℝ))) hx hindep hmean hvar
    (fun n ↦ Real.le_sqrt_of_sq_le (hnorm j n))
    (((ProbabilityMeasure.continuous_map (by fun_prop)).tendsto ν |>.comp hν).congr
      fun n ↦ (hmap j n).symm) hp hy
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact tendsto_spectralMeasure_sampleCovariance_mul_of_truncation hν hy
    (fun j n ↦ by simpa only [Fintype.card_fin] using hrank j n) hω

end Complex

variable {𝕜 : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] {x : ℕ × ℕ → Ω → 𝕜}
  {μ : Measure 𝕜}

/-- **The limiting law of sample covariance matrices with a general population covariance.** Let `x`
be an array, indexed by `ℕ × ℕ`, of independent real or complex entries with common law of mean zero
and unit second absolute moment, let `p(n) ≥ 1` with `p(n) / n → y > 0`, and let `Xₙ` be the
top-left `p(n) × n` corner of the array. Let `Aₙ` be deterministic `p(n) × p(n)` matrices such that
the empirical spectral measures of the population covariances `Aₙ Aₙᴴ` tend weakly to `ν`. Then
almost surely the empirical spectral measures of `(Aₙ Xₙ) (Aₙ Xₙ)ᴴ / n` tend weakly to the
generalized Marchenko–Pastur law with population law `ν` and ratio `y`. -/
theorem ae_tendsto_spectralMeasure_sampleCovariance_mul
    {A : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) 𝕜}
    (hx : ∀ ij, HasLaw (x ij) μ P) (hindep : iIndepFun x P) (hmean : ∫ w, w ∂μ = 0)
    (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1) (hν : Tendsto (fun n ↦ (A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (sampleCovariance (A n *
      Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)).spectralMeasure
        (isHermitian_sampleCovariance _)) atTop (𝓝 (generalizedMarchenkoPastur y ν)) := by
  let f := toComplexStarAlgHom 𝕜
  have hiso : Isometry f := isometry_toComplexStarAlgHom 𝕜
  have hf : Measurable f := hiso.continuous.measurable
  let e := f.toAlgHom.toLinearMap.toLinearIsometry hiso
  have he (z : 𝕜) : e z = f z := rfl
  have hmean' : ∫ z, z ∂μ.map f = 0 := by
    rw [integral_map hf.aemeasurable (f := fun z : ℂ ↦ z) aestronglyMeasurable_id]
    simp_rw [← he]
    rw [e.integral_comp_comm (fun z ↦ z), hmean, map_zero]
  have hvar' : ∫ z, ‖z‖ ^ 2 ∂μ.map f = 1 := by
    rw [integral_map hf.aemeasurable (by fun_prop)]
    simpa only [← he, e.norm_map] using hvar
  have hTf (n : ℕ) : (A n).map f * ((A n).map f)ᴴ = (A n * (A n)ᴴ).map f := by
    rw [Matrix.map_mul, conjTranspose_map _ (map_star f)]
  have hν' : Tendsto (fun n ↦ ((A n).map f * ((A n).map f)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν) := by
    simpa only [hTf, spectralMeasure_map] using hν
  filter_upwards [ae_tendsto_spectralMeasure_sampleCovariance_mul_complex
    (fun ij ↦ (hasLaw_map hf.aemeasurable).fun_comp (hx ij))
    (hindep.comp (fun _ ↦ f) (fun _ ↦ hf)) hmean' hvar' hν' hp hy] with ω hω
  refine hω.congr fun n ↦ ?_
  have hX : (A n).map f * Matrix.of (fun (i : Fin (p n)) (j : Fin n) ↦ f (x (i, j) ω)) =
      (A n * Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω).map f := by
    rw [Matrix.map_mul]
    rfl
  simp only [hX, sampleCovariance_map, spectralMeasure_map]

open scoped MatrixOrder in
/-- **The limiting law of `Tₙ^{1/2} (Xₙ Xₙᴴ / n) Tₙ^{1/2}`.** Let `Xₙ` be the `p(n) × n` corners of
an array of independent real or complex entries with common law of mean zero and unit second
absolute moment, with `p(n) / n → y > 0`, and let `Tₙ` be deterministic positive semidefinite
matrices whose empirical spectral measures tend weakly to `ν`. Then almost surely the empirical
spectral measures of `Tₙ^{1/2} (Xₙ Xₙᴴ / n) Tₙ^{1/2}` tend weakly to the generalized
Marchenko–Pastur law with population law `ν` and ratio `y`. -/
theorem ae_tendsto_spectralMeasure_sqrt_mul_sampleCovariance_mul_sqrt
    {T : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) 𝕜} (hT : ∀ n, (T n).PosSemidef)
    (hx : ∀ ij, HasLaw (x ij) μ P) (hindep : iIndepFun x P) (hmean : ∫ w, w ∂μ = 0)
    (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1)
    (hν : Tendsto (fun n ↦ (T n).spectralMeasure (hT n).isHermitian) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (CFC.sqrt (T n) * sampleCovariance
      (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω) * CFC.sqrt (T n)).spectralMeasure
        (isHermitian_sqrt_mul_mul_sqrt _ (isHermitian_sampleCovariance _))) atTop
          (𝓝 (generalizedMarchenkoPastur y ν)) := by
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
  have h := ae_tendsto_spectralMeasure_sampleCovariance_mul (A := fun n ↦ CFC.sqrt (T n)) (ν := ν)
    hx hindep hmean hvar (by simpa only [hsq] using hν) hp hy
  simpa only [hsandwich] using h

end TauCeti.Probability
