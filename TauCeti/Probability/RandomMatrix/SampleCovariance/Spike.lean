/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Analysis.Matrix.SampleCovariance.Spike
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Moments.SubGaussian.Gaussian.ProperComplex
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real
import TauCeti.Probability.RandomMatrix.SampleCovariance.FinitelyManySpikes

/-!
# The spiked sample covariance matrix

Let `Xₙ` be the top-left `p(n) × n` corner of an array of independent real or complex entries with a
common sub-Gaussian law of unit second absolute moment, where `p(n) ≥ 1` and `p(n) / n → y > 0`, and
let `T = diag(ℓ, 1, …, 1)` with `ℓ ≥ 0`. The sample covariance `Sₙ = T^{1/2} Xₙ Xₙᴴ T^{1/2} / n` of
a population with the spike `ℓ` undergoes a phase transition at `ℓ = 1 + √y`. Almost surely:

* if `ℓ > 1 + √y`, then the largest eigenvalue of `Sₙ` tends to the outlier `ℓ (1 + y / (ℓ - 1))`,
  and the squared overlap of its unit eigenvectors with the eigenvector of `T` for `ℓ` tends to
  `(1 - y / (ℓ - 1)²) / (1 + y / (ℓ - 1))`;
* if `ℓ ≤ 1 + √y`, then the largest eigenvalue tends to the edge `(1 + √y)²` of the
  Marchenko–Pastur law `MP_y`, and the squared overlap tends to `0`.

The two cases agree at the threshold, by `Real.mul_one_add_div_sub_one_one_add_sqrt` and
`Real.one_sub_div_sub_one_sq_one_add_sqrt`.

## Proof

The limit of the largest eigenvalue, and that of the overlap for `ℓ > 1 + √y`, are the case of one
spike of `TauCeti.Probability.RandomMatrix.SampleCovariance.FinitelyManySpikes`. For `ℓ ≤ 1 + √y`,
let `λ` and `λ'` be the largest eigenvalues for `ℓ` and for a spike `ℓ' > 1 + √y`. The overlap is at
most `ℓ' (λ' - λ) / ((ℓ' - ℓ) λ')`, by
`Matrix.mul_re_star_dotProduct_sampleCovariance_spikedData_mulVec_le`. The limit of this bound tends
to `0` as `ℓ'` decreases to `1 + √y`, since the outlier of `ℓ'` exceeds the edge by
`(ℓ' - 1 - √y)² / (ℓ' - 1)` only.

## Main results

* `TauCeti.Probability.ae_tendsto_iSup_eigenvalues_sampleCovariance_spikedData`: the almost-sure
  limit of the largest eigenvalue.
* `TauCeti.Probability.ae_tendsto_norm_sq_apply_zero_sampleCovariance_spikedData`: the almost-sure
  limit of the squared overlap of the top eigenvectors with the spike.

Both theorems have a version for real Gaussian entries, with the suffix `_gaussianReal`, and one for
proper complex Gaussian entries, with the suffix `_properComplexGaussianScalar`.

## References

* J. Baik, J. W. Silverstein, *Eigenvalues of large sample covariance matrices of spiked
  population models*, J. Multivariate Anal. 97 (2006), 1382–1408.
* D. Paul, *Asymptotics of sample eigenstructure for a large dimensional spiked covariance model*,
  Statistica Sinica 17 (2007), 1617–1642.
* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
* J. Yao, S. Zheng, Z. Bai, *Large Sample Covariance Matrices and High-Dimensional Data Analysis*,
  Cambridge University Press, 2015, Theorems 11.3 and 11.5.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped NNReal

namespace TauCeti.Probability

variable {ℓ : ℝ}

section RCLike

variable {𝕜 Ω : Type*} [RCLike 𝕜] {K y : ℝ≥0} {p : ℕ → ℕ} [∀ n, NeZero (p n)]

/-- The spiked data matrix in terms of the population variances `ℓ, 1, 1, …` indexed by `ℕ`. -/
private lemma spikedData_zero_eq_diagonal_mul (ℓ : ℝ) {m n : ℕ} [NeZero m]
    (X : Matrix (Fin m) (Fin n) 𝕜) : spikedData 0 ℓ X =
      diagonal (fun i : Fin m ↦ ((√((Pi.mulSingle 0 ℓ : ℕ → ℝ) i) : ℝ) : 𝕜)) * X := by
  simp only [spikedData_eq_diagonal_mul, Pi.mulSingle_apply, Fin.ext_iff, Fin.val_zero]

/-- Let `μ n` tend to the edge and, for spikes `u k` decreasing to `1 + √y`, let `Λ k n` tend to the
outlier of `u k`. If the numbers `t n ≥ 0` satisfy the comparison inequality of the spikes
`ℓ ≤ 1 + √y` and `u k`, then they tend to `0`. -/
private lemma tendsto_zero_of_forall_mul_le (hy : 0 < y) (hℓ : ℓ ≤ 1 + √(y : ℝ)) {u : ℕ → ℝ}
    (hu : ∀ k, 1 + √(y : ℝ) < u k) (hu' : Tendsto u atTop (𝓝 (1 + √(y : ℝ)))) {t μ : ℕ → ℝ}
    {Λ : ℕ → ℕ → ℝ} (ht : ∀ n, 0 ≤ t n) (hμ : Tendsto μ atTop (𝓝 ((1 + √(y : ℝ)) ^ 2)))
    (hΛ : ∀ k, Tendsto (Λ k) atTop (𝓝 (u k * (1 + y / (u k - 1)))))
    (h : ∀ k n, u k * μ n ≤ Λ k n * (u k - (u k - ℓ) * t n)) : Tendsto t atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h ↦ .of_forall fun n ↦ h.trans_le (ht n), fun ε hε ↦ ?_⟩
  have hs : 0 < √(y : ℝ) := Real.sqrt_pos.2 hy
  obtain ⟨k, hk⟩ := (hu'.eventually (gt_mem_nhds (lt_add_of_pos_right _ (mul_pos hε hs)))).exists
  have hk' := hu k
  have hu0 : 0 < u k := by linarith
  have hu1 : 0 < u k - 1 := by linarith
  have hψ : 1 ≤ 1 + (y : ℝ) / (u k - 1) := le_add_of_nonneg_right (by positivity)
  -- In the limit, the inequality for the spike `u k` bounds `t n` by a number less than `ε`.
  have hlt : u k * (u k * (1 + y / (u k - 1)) - (1 + √(y : ℝ)) ^ 2) <
      ε * (u k - ℓ) * (u k * (1 + y / (u k - 1))) := by
    have h : (u k - 1 - √(y : ℝ)) ^ 2 / (u k - 1) < ε * (u k - ℓ) := by
      rw [div_lt_iff₀ hu1, sq, mul_assoc, mul_left_comm]
      exact mul_lt_mul' (by linarith) (by nlinarith) (by linarith) (by linarith)
    rw [Real.mul_one_add_div_sub_one_sub_one_add_sqrt_sq y.coe_nonneg (by linarith), mul_left_comm]
    exact mul_lt_mul_of_pos_left (h.trans_le (le_mul_of_one_le_right (by nlinarith) hψ)) hu0
  filter_upwards [(((hΛ k).sub hμ).const_mul (u k)).eventually_lt
    ((hΛ k).const_mul (ε * (u k - ℓ))) hlt,
    (hΛ k).eventually (lt_mem_nhds (mul_pos hu0 (one_pos.trans_le hψ)))] with n h₁ h₂
  by_contra! hc
  nlinarith [h k n, mul_le_mul_of_nonneg_left hc (mul_nonneg h₂.le (by linarith : 0 ≤ u k - ℓ))]

/-! ### Almost-sure limits -/

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] [MeasurableSpace Ω] {P : Measure Ω}

/-- **The largest eigenvalue of a spiked sample covariance** (Baik–Silverstein; Benaych-Georges–
Nadakuditi). Let the entries of an array indexed by `ℕ × ℕ` be independent real or complex variables
with a common law `ν` of unit second absolute moment that is sub-Gaussian in every direction, for
instance real or proper complex Gaussian. Let `p(n) ≥ 1` with `p(n) / n → y > 0`, let `Xₙ` be the
top-left `p(n) × n` corner and `T = diag(ℓ, 1, …, 1)`. Then almost surely the largest
eigenvalue of `T^{1/2} Xₙ Xₙᴴ T^{1/2} / n` tends to `ℓ (1 + y / (ℓ - 1))` if `ℓ > 1 + √y` and to the
Marchenko–Pastur edge `(1 + √y)²` if `ℓ ≤ 1 + √y`. The spike `ℓ` is a nonnegative variance; for
`ℓ < 0` the matrix `Matrix.spikedData` is that of the spike `0`, and the statement still holds. -/
theorem ae_tendsto_iSup_eigenvalues_sampleCovariance_spikedData {x : ℕ × ℕ → Ω → 𝕜}
    {ν : Measure 𝕜} (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ i, (isHermitian_sampleCovariance (spikedData 0 ℓ
        (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω))).eigenvalues i) atTop
      (𝓝 (if 1 + √(y : ℝ) < ℓ then ℓ * (1 + y / (ℓ - 1)) else (1 + √(y : ℝ)) ^ 2)) := by
  filter_upwards [ae_tendsto_eigenvalues₀_sampleCovariance_diagonal_sqrt_mul
    (τ := Pi.mulSingle 0 ℓ) (r := 1) hx hindep hvar hsub hy hp
      (fun i hi ↦ Pi.mulSingle_eq_of_ne (M := fun _ ↦ ℝ) (Nat.one_le_iff_ne_zero.1 hi) ℓ)
      (by simp [Set.subsingleton_singleton.antitoneOn])] with ω hω
  have h := hω 0
  rw [Pi.mulSingle_eq_same] at h
  simpa only [spikedData_zero_eq_diagonal_mul, IsHermitian.iSup_eigenvalues_eq_eigenvalues₀,
    Fintype.card_pos, ↓reduceDIte] using h

/-- **The overlap of the top eigenvector of a spiked sample covariance with the spike**
(Benaych-Georges–Nadakuditi). Under the hypotheses of
`TauCeti.Probability.ae_tendsto_iSup_eigenvalues_sampleCovariance_spikedData`, almost surely, for
every choice of unit eigenvectors `e n` of `T^{1/2} Xₙ Xₙᴴ T^{1/2} / n` for its largest eigenvalue,
the squared overlap `‖e n 0‖ ^ 2` with the population eigenvector of `T` for `ℓ` tends to
`(1 - y / (ℓ - 1)²) / (1 + y / (ℓ - 1))` if `ℓ > 1 + √y` and to `0` if `ℓ ≤ 1 + √y`. -/
theorem ae_tendsto_norm_sq_apply_zero_sampleCovariance_spikedData {x : ℕ × ℕ → Ω → 𝕜}
    {ν : Measure 𝕜} (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ e : ∀ n, Fin (p n) → 𝕜,
      (∀ n, sampleCovariance (spikedData 0 ℓ
          (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)) *ᵥ e n =
        ((⨆ i, (isHermitian_sampleCovariance (spikedData 0 ℓ
          (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω))).eigenvalues i : ℝ) : 𝕜) •
            e n) →
      (∀ n, star (e n) ⬝ᵥ e n = 1) → Tendsto (fun n ↦ ‖e n 0‖ ^ 2) atTop
        (𝓝 (if 1 + √(y : ℝ) < ℓ then (1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) else 0)) := by
  rcases lt_or_ge (1 + √(y : ℝ)) ℓ with hℓ | hℓ
  · filter_upwards [ae_tendsto_norm_sq_apply_sampleCovariance_diagonal_sqrt_mul
      (τ := Pi.mulSingle 0 ℓ) (r := 1) hx hindep hvar hsub hy hp
        (fun i hi ↦ Pi.mulSingle_eq_of_ne (M := fun _ ↦ ℝ) (Nat.one_le_iff_ne_zero.1 hi) ℓ)
        (by simp [Set.subsingleton_singleton.antitoneOn])] with ω hω e he he₁
    simp only [spikedData_zero_eq_diagonal_mul, IsHermitian.iSup_eigenvalues_eq_eigenvalues₀] at he
    have h := hω 0 (by rwa [Pi.mulSingle_eq_same]) (fun i hi ↦ by
      by_contra h0
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h0] at hi
      linarith [Real.sqrt_nonneg (y : ℝ)]) e (.of_forall fun n ↦ ⟨_, he n⟩) (.of_forall he₁) 0
    simpa only [Pi.mulSingle_eq_same, hℓ, NeZero.pos, Fin.mk_zero', ↓reduceIte, ↓reduceDIte] using h
  · simp only [hℓ.not_gt, ↓reduceIte]
    -- A negative spike acts as the spike `0`.
    wlog hℓ0 : 0 ≤ ℓ generalizing ℓ
    · simpa only [spikedData_of_nonpos _ (not_le.1 hℓ0).le] using
        this (ℓ := 0) (by positivity) le_rfl
    obtain ⟨u, -, hu, hu'⟩ := exists_seq_strictAnti_tendsto (1 + √(y : ℝ))
    filter_upwards [ae_tendsto_iSup_eigenvalues_sampleCovariance_spikedData (ℓ := ℓ) hx hindep hvar
      hsub hy hp, ae_all_iff.2 fun k ↦ ae_tendsto_iSup_eigenvalues_sampleCovariance_spikedData
        (ℓ := u k) hx hindep hvar hsub hy hp] with ω h h' e he he₁
    simp only [hu, hℓ.not_gt, ↓reduceIte] at h h'
    refine tendsto_zero_of_forall_mul_le hy hℓ hu hu' (fun n ↦ sq_nonneg _) h h' fun k n ↦ ?_
    have h := mul_re_star_dotProduct_sampleCovariance_spikedData_mulVec_le 0 hℓ0
      ((by positivity : 0 ≤ 1 + √(y : ℝ)).trans (hu k).le)
        (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω) (e n)
    rwa [he n, dotProduct_smul, he₁ n, smul_eq_mul, mul_one, RCLike.ofReal_re, RCLike.one_re,
      mul_one] at h

end RCLike

/-! ### Gaussian entries -/

section Gaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {y : ℝ≥0} {p : ℕ → ℕ} [∀ n, NeZero (p n)]

/-- **The largest eigenvalue of the spiked real Wishart ensemble.** Let the entries of an array
indexed by `ℕ × ℕ` be independent standard real Gaussian variables. Let `p(n) ≥ 1` with
`p(n) / n → y > 0`, let `Xₙ` be the top-left `p(n) × n` corner and `T = diag(ℓ, 1, …, 1)`. Then
almost surely the largest eigenvalue of `T^{1/2} Xₙ Xₙᵀ T^{1/2} / n` tends to `ℓ (1 + y / (ℓ - 1))`
if `ℓ > 1 + √y` and to `(1 + √y)²` if `ℓ ≤ 1 + √y`. -/
theorem ae_tendsto_iSup_eigenvalues_sampleCovariance_spikedData_gaussianReal
    {x : ℕ × ℕ → Ω → ℝ} (hx : ∀ ij, HasLaw (x ij) (gaussianReal 0 1) P) (hindep : iIndepFun x P)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ i, (isHermitian_sampleCovariance (spikedData 0 ℓ
        (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω))).eigenvalues i) atTop
      (𝓝 (if 1 + √(y : ℝ) < ℓ then ℓ * (1 + y / (ℓ - 1)) else (1 + √(y : ℝ)) ^ 2)) :=
  ae_tendsto_iSup_eigenvalues_sampleCovariance_spikedData hx hindep
    (by simp [integral_sq_gaussianReal])
    (isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.1
      (isSubgaussianVector_iff_hasSubgaussianMGF.2 HasLaw.id.hasSubgaussianMGF)) hy hp

/-- **The top eigenvector of the spiked real Wishart ensemble.** Under the hypotheses of
`TauCeti.Probability.ae_tendsto_iSup_eigenvalues_sampleCovariance_spikedData_gaussianReal`, almost
surely, for every choice of unit eigenvectors `e n` for the largest eigenvalue, the squared overlap
`‖e n 0‖ ^ 2` with the spike tends to `(1 - y / (ℓ - 1)²) / (1 + y / (ℓ - 1))` if `ℓ > 1 + √y` and
to `0` if `ℓ ≤ 1 + √y`. -/
theorem ae_tendsto_norm_sq_apply_zero_sampleCovariance_spikedData_gaussianReal
    {x : ℕ × ℕ → Ω → ℝ} (hx : ∀ ij, HasLaw (x ij) (gaussianReal 0 1) P) (hindep : iIndepFun x P)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ e : ∀ n, Fin (p n) → ℝ,
      (∀ n, sampleCovariance (spikedData 0 ℓ
          (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)) *ᵥ e n =
        (⨆ i, (isHermitian_sampleCovariance (spikedData 0 ℓ
          (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω))).eigenvalues i) • e n) →
      (∀ n, star (e n) ⬝ᵥ e n = 1) → Tendsto (fun n ↦ ‖e n 0‖ ^ 2) atTop
        (𝓝 (if 1 + √(y : ℝ) < ℓ then (1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) else 0)) :=
  ae_tendsto_norm_sq_apply_zero_sampleCovariance_spikedData hx hindep
    (by simp [integral_sq_gaussianReal])
    (isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.1
      (isSubgaussianVector_iff_hasSubgaussianMGF.2 HasLaw.id.hasSubgaussianMGF)) hy hp

/-- **The largest eigenvalue of the spiked complex Wishart ensemble.** The conclusion of
`TauCeti.Probability.ae_tendsto_iSup_eigenvalues_sampleCovariance_spikedData_gaussianReal` holds
when the entries of the array are independent standard proper complex Gaussian variables. -/
theorem ae_tendsto_iSup_eigenvalues_sampleCovariance_spikedData_properComplexGaussianScalar
    {x : ℕ × ℕ → Ω → ℂ} (hx : ∀ ij, HasLaw (x ij) properComplexGaussianScalar P)
    (hindep : iIndepFun x P) (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ i, (isHermitian_sampleCovariance (spikedData 0 ℓ
        (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω))).eigenvalues i) atTop
      (𝓝 (if 1 + √(y : ℝ) < ℓ then ℓ * (1 + y / (ℓ - 1)) else (1 + √(y : ℝ)) ^ 2)) :=
  ae_tendsto_iSup_eigenvalues_sampleCovariance_spikedData hx hindep
    integral_norm_sq_properComplexGaussianScalar
    (isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.1
      HasLaw.id.isSubgaussianVector_properComplexGaussianScalar) hy hp

/-- **The top eigenvector of the spiked complex Wishart ensemble.** The conclusion of
`TauCeti.Probability.ae_tendsto_norm_sq_apply_zero_sampleCovariance_spikedData_gaussianReal` holds
when the entries of the array are independent standard proper complex Gaussian variables. -/
theorem ae_tendsto_norm_sq_apply_zero_sampleCovariance_spikedData_properComplexGaussianScalar
    {x : ℕ × ℕ → Ω → ℂ} (hx : ∀ ij, HasLaw (x ij) properComplexGaussianScalar P)
    (hindep : iIndepFun x P) (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ e : ∀ n, Fin (p n) → ℂ,
      (∀ n, sampleCovariance (spikedData 0 ℓ
          (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)) *ᵥ e n =
        ((⨆ i, (isHermitian_sampleCovariance (spikedData 0 ℓ
          (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω))).eigenvalues i : ℝ) : ℂ) •
            e n) →
      (∀ n, star (e n) ⬝ᵥ e n = 1) → Tendsto (fun n ↦ ‖e n 0‖ ^ 2) atTop
        (𝓝 (if 1 + √(y : ℝ) < ℓ then (1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) else 0)) :=
  ae_tendsto_norm_sq_apply_zero_sampleCovariance_spikedData hx hindep
    integral_norm_sq_properComplexGaussianScalar
    (isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.1
      HasLaw.id.isSubgaussianVector_properComplexGaussianScalar) hy hp

end Gaussian

end TauCeti.Probability
