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
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.SampleCovariance.OperatorNorm
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.MeasureTheory.Integral.Bochner.ToComplex
import TauCeti.Probability.Distributions.MarchenkoPastur.Spike
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Moments.SubGaussian.Gaussian.ProperComplex
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real
import TauCeti.Probability.Moments.SubGaussian.Vector
import TauCeti.Probability.RandomMatrix.SampleCovariance.Companion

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

The companion `Xₙᴴ T Xₙ / n` has the same largest eigenvalue as `Sₙ`, and it is the rank-one
perturbation `A + ℓ u uᴴ` of the companion `A` of the rows `1, 2, …` of `Xₙ`, where `uᴴ` is the row
`0` divided by `√n`. Since `u` is independent of `A`, the Hanson–Wright inequality and the
Borel–Cantelli lemma replace `uᴴ (A - z)⁻¹ u` by the normalized trace of `(A - z)⁻¹`, whose limit is
the companion transform of `MP_y` by the Marchenko–Pastur law. The largest eigenvalue of `A` tends
to the edge, so the isotropic limit extends to the real axis above the edge, and
`TauCeti.Probability.tendsto_iSup_eigenvalues_add_smul_vecMulVec_marchenkoPastur` and its companions
for the overlaps apply to `A + ℓ u uᴴ`. An eigenvector `e` of `Sₙ` for `μ > 0` corresponds to an
eigenvector `f` of `A + ℓ u uᴴ` with `‖e 0‖² = (ℓ / μ) ‖uᴴ f‖²`.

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

/-! ### The companion of a spiked data matrix -/

/-- The companion `Xᴴ X / n` of the `r × n` array formed by the rows `1, …, r` of `a`. Its size
does not depend on `r`. -/
private abbrev bulkCompanion (a : ℕ × ℕ → ℂ) (r n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / (Fintype.card (Fin n) : ℝ)) •
    ((Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i + 1, j))ᴴ *
      Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i + 1, j))

/-- The conjugate of the first `n` entries of the row `0` of `a`, divided by `√n`. -/
private def spikeVector (a : ℕ × ℕ → ℂ) (n : ℕ) : Fin n → ℂ :=
  fun j ↦ (((√n)⁻¹ : ℝ) : ℂ) * star (a (0, j))

private lemma ofReal_inv_sqrt_mul_self (n : ℕ) :
    (((√n)⁻¹ : ℝ) : ℂ) * (((√n)⁻¹ : ℝ) : ℂ) = ((1 / n : ℝ) : ℂ) := by
  rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt n.cast_nonneg, one_div]

private lemma isHermitian_bulkCompanion (a : ℕ × ℕ → ℂ) (r n : ℕ) :
    (bulkCompanion a r n).IsHermitian :=
  (isHermitian_conjTranspose_mul_self _).smul (by simp [IsSelfAdjoint])

/-- The companion of the rows `1, …, r` plus the rank-one spike `ℓ u uᴴ` of the row `0`. -/
private abbrev spikedCompanion (ℓ : ℝ) (a : ℕ × ℕ → ℂ) (r n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  bulkCompanion a r n + (ℓ : ℂ) • vecMulVec (spikeVector a n) (star (spikeVector a n))

private lemma isHermitian_spikedCompanion (ℓ : ℝ) (a : ℕ × ℕ → ℂ) (r n : ℕ) :
    (spikedCompanion ℓ a r n).IsHermitian :=
  (isHermitian_bulkCompanion a r n).add (isHermitian_ofReal_smul_vecMulVec_self_star ℓ _)

/-- The top-left `r × n` corner of the array `a`, with its row `0` spiked by `ℓ`. -/
private abbrev spikedCorner (ℓ : ℝ) (a : ℕ × ℕ → ℂ) (r n : ℕ) [NeZero r] :
    Matrix (Fin r) (Fin n) ℂ :=
  spikedData 0 ℓ (Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j))

/-- The companion of the spiked data matrix is a rank-one perturbation of the companion of the
other rows. -/
private lemma companion_spikedCorner (hℓ : 0 ≤ ℓ) (a : ℕ × ℕ → ℂ) (r n : ℕ) [NeZero r] :
    (1 / (Fintype.card (Fin n) : ℝ)) • ((spikedCorner ℓ a r n)ᴴ * spikedCorner ℓ a r n) =
      spikedCompanion ℓ a (r - 1) n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne r)
  refine (congrArg _ (conjTranspose_mul_self_spikedData_zero
    (Matrix.of fun (i : Fin (m + 1)) (j : Fin n) ↦ a (i, j)) hℓ)).trans ?_
  rw [smul_add]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, vecMulVec_apply, Pi.star_apply, spikeVector, star_mul',
    Complex.star_def, Complex.conj_ofReal, of_apply, Complex.real_smul, smul_eq_mul,
    Fintype.card_fin, ← ofReal_inv_sqrt_mul_self]
  simp only [Fin.val_zero, Complex.conj_conj, Complex.coe_algebraMap]
  ring

/-- The largest eigenvalue of the spiked sample covariance is that of its companion. -/
private lemma iSup_eigenvalues_spikedCorner (hℓ : 0 ≤ ℓ) (a : ℕ × ℕ → ℂ) {r q n : ℕ} [NeZero r]
    (hq : q = r - 1) :
    ⨆ i, (isHermitian_sampleCovariance (spikedCorner ℓ a r n)).eigenvalues i =
      ⨆ j, (isHermitian_spikedCompanion ℓ a q n).eigenvalues j := by
  subst hq
  have hB' : ((1 / (Fintype.card (Fin n) : ℝ)) •
      ((spikedCorner ℓ a r n)ᴴ * spikedCorner ℓ a r n)).IsHermitian := by
    rw [companion_spikedCorner hℓ]
    exact isHermitian_spikedCompanion ℓ a (r - 1) n
  rw [iSup_eigenvalues_sampleCovariance, ← iSup_eigenvalues_smul_conjTranspose_mul_self _ hB']
  congr! 3
  exact companion_spikedCorner hℓ a r n

/-- A unit eigenvector `e` of the spiked sample covariance for an eigenvalue `μ > 0` gives a unit
eigenvector `f` of its companion, and `‖e 0‖² = (ℓ / μ) ‖uᴴ f‖²`. -/
private lemma exists_eigenvector_spikedCorner (hℓ : 0 ≤ ℓ) (a : ℕ × ℕ → ℂ) {r q n : ℕ} [NeZero r]
    (hq : q = r - 1) {e : Fin r → ℂ} {μ : ℝ} (hμ : 0 < μ)
    (he : sampleCovariance (spikedCorner ℓ a r n) *ᵥ e = (μ : ℂ) • e) (he₁ : star e ⬝ᵥ e = 1) :
    ∃ f : Fin n → ℂ, spikedCompanion ℓ a q n *ᵥ f = (μ : ℂ) • f ∧ star f ⬝ᵥ f = 1 ∧
      ‖e 0‖ ^ 2 = ℓ / μ * ‖star (spikeVector a n) ⬝ᵥ f‖ ^ 2 := by
  subst hq
  obtain ⟨f, hf, hf₁, hXf⟩ :=
    exists_companion_eigenvector_of_sampleCovariance_mulVec_eq_smul _ hμ he he₁
  refine ⟨f, companion_spikedCorner hℓ a r n ▸ hf, hf₁, ?_⟩
  have hn : 0 < (n : ℝ) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [dotProduct] at hf₁
    · exact_mod_cast hn
  -- Compare the coordinates `0` of `Y f = √(n μ) e`.
  have h0 := congrFun hXf 0
  have hrow : (spikedCorner ℓ a r n *ᵥ f) 0 =
      ((√ℓ * √n : ℝ) : ℂ) * (star (spikeVector a n) ⬝ᵥ f) := by
    have hsn : ((√n : ℝ) : ℂ) * (((√n)⁻¹ : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 hn).ne', Complex.ofReal_one]
    have hentry (j : Fin n) : spikedCorner ℓ a r n 0 j = ((√ℓ : ℝ) : ℂ) * a (0, j) := by
      rw [spikedCorner, spikedData_apply_self, of_apply, Fin.val_zero,
        RCLike.ofReal_eq_complex_ofReal]
    simp only [mulVec, dotProduct, hentry, Finset.mul_sum, Pi.star_apply, spikeVector, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by
      linear_combination (-((√ℓ : ℝ) : ℂ) * a (0, j) * f j) * hsn
  rw [hrow] at h0
  have h0' := congrArg (‖·‖ ^ 2) h0
  simp only [norm_mul, Pi.smul_apply, smul_eq_mul, RCLike.norm_ofReal, Complex.norm_real,
    Real.norm_eq_abs, mul_pow, sq_abs, Fintype.card_fin, Real.sq_sqrt hℓ, Real.sq_sqrt hn.le,
    Real.sq_sqrt (mul_nonneg hn.le hμ.le)] at h0'
  field_simp
  exact mul_left_cancel₀ hn.ne' (by linear_combination -h0')

/-! ### Almost-sure limits for the companion of the other rows -/

section Limits

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : ℕ × ℕ → Ω → ℂ} {ν : Measure ℂ}
  {K : ℝ≥0} {y : ℝ≥0} {q : ℕ → ℕ}

/-- Almost surely, the companion of the rows `1, …, q n` has largest eigenvalue tending to
`(1 + √y)²`, and its resolvent satisfies the Marchenko–Pastur isotropic law in the direction of the
row `0`. -/
private lemma ae_tendsto_iSup_eigenvalues_bulkCompanion_and_quadraticForm [∀ n, NeZero (q n)]
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ ij, IsSubgaussianVector (x ij) K P) (hy : 0 < y)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ j,
        (isHermitian_bulkCompanion (fun ij ↦ x ij ω) (q n) n).eigenvalues j) atTop
          (𝓝 ((1 + √y) ^ 2)) ∧
      ∀ t : ℝ, (1 + √(y : ℝ)) ^ 2 < t → Tendsto (fun n ↦
        star (spikeVector (fun ij ↦ x ij ω) n) ⬝ᵥ
          (bulkCompanion (fun ij ↦ x ij ω) (q n) n - (t : ℂ) • 1)⁻¹ *ᵥ
            spikeVector (fun ij ↦ x ij ω) n) atTop
          (𝓝 ((marchenkoPasturCompanion y t : ℝ) : ℂ)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmean : ∫ z, z ∂ν = 0 := (hx (0, 0)).integral_eq.symm.trans (hsub (0, 0)).integral_eq_zero
  have h4 : MemLp id 4 ν := by
    rw [← (hx (0, 0)).map_eq,
      memLp_map_measure_iff aestronglyMeasurable_id (hx (0, 0)).aemeasurable]
    exact (hsub (0, 0)).memLp 4
  have hinj : Function.Injective fun ij : ℕ × ℕ ↦ (ij.1 + 1, ij.2) :=
    (add_left_injective 1).prodMap Function.injective_id
  filter_upwards [ae_tendsto_iSup_eigenvalues_companion (x := fun ij ↦ x (ij.1 + 1, ij.2))
      (fun ij ↦ hx _) (hindep.precomp hinj) hmean hvar h4 hy hq,
    ae_forall_tendsto_conjTranspose_mul_inv_companion_sub_smul_one_mul (r := 1) hx hindep hvar hsub
      hy hq] with ω hedge hiso
  refine ⟨hedge fun n ↦ isHermitian_bulkCompanion (fun ij ↦ x ij ω) (q n) n, fun t ht ↦ ?_⟩
  have h := tendsto_pi_nhds.1 (tendsto_pi_nhds.1 (hiso t ht) 0) 0
  rw [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one] at h
  have hcol (n : ℕ) : (Matrix.of fun (j : Fin n) (i : Fin 1) ↦
      (((√n)⁻¹ : ℝ) : ℂ) * star (x (i, j) ω)).col 0 = spikeVector (fun ij ↦ x ij ω) n :=
    funext fun j ↦ by rw [col_apply, of_apply, spikeVector, Fin.val_zero]
  exact h.congr fun n ↦ by rw [conjTranspose_mul_mul_apply, hcol]

end Limits

/-! ### The spiked sample covariance along a fixed array -/

section Array

variable {y : ℝ≥0} {a : ℕ × ℕ → ℂ} {p q : ℕ → ℕ} [∀ n, NeZero (p n)]

/-- If the companion of the rows `1, 2, …` has largest eigenvalue tending to the edge of `MP_y` and
a Marchenko–Pastur isotropic law in the direction of the row `0`, then the largest eigenvalue of
the spiked sample covariance has the expected limit. -/
private lemma tendsto_iSup_eigenvalues_spikedCorner (hℓ : 0 ≤ ℓ)
    (hqp : ∀ᶠ n in atTop, q n = p n - 1)
    (hedge : Tendsto (fun n ↦ ⨆ j, (isHermitian_bulkCompanion a (q n) n).eigenvalues j) atTop
      (𝓝 ((1 + √(y : ℝ)) ^ 2)))
    (hiso : ∀ t : ℝ, (1 + √(y : ℝ)) ^ 2 < t → Tendsto (fun n ↦ star (spikeVector a n) ⬝ᵥ
      (bulkCompanion a (q n) n - (t : ℂ) • 1)⁻¹ *ᵥ spikeVector a n) atTop
        (𝓝 ((marchenkoPasturCompanion y t : ℝ) : ℂ))) :
    Tendsto (fun n ↦ ⨆ i,
        (isHermitian_sampleCovariance (spikedCorner ℓ a (p n) n)).eigenvalues i) atTop
      (𝓝 (if 1 + √(y : ℝ) < ℓ then ℓ * (1 + y / (ℓ - 1)) else (1 + √(y : ℝ)) ^ 2)) :=
  (tendsto_iSup_eigenvalues_add_smul_vecMulVec_marchenkoPastur
    (fun n ↦ isHermitian_bulkCompanion a (q n) n) hedge hiso hℓ
    fun n ↦ isHermitian_spikedCompanion ℓ a (q n) n).congr'
      (hqp.mono fun _ hn ↦ (iSup_eigenvalues_spikedCorner hℓ a hn).symm)

/-- Top unit eigenvectors `e n` of the spiked sample covariances give top unit eigenvectors `f n` of
their companions, and the overlaps with the spike correspond. -/
private lemma exists_eigenvectors_spikedCompanion (hℓ : 0 ≤ ℓ)
    (hqp : ∀ᶠ n in atTop, q n = p n - 1)
    (hpos : ∀ᶠ n in atTop, 0 < ⨆ i,
      (isHermitian_sampleCovariance (spikedCorner ℓ a (p n) n)).eigenvalues i)
    {e : ∀ n, Fin (p n) → ℂ}
    (he : ∀ n, sampleCovariance (spikedCorner ℓ a (p n) n) *ᵥ e n = ((⨆ i,
      (isHermitian_sampleCovariance (spikedCorner ℓ a (p n) n)).eigenvalues i : ℝ) : ℂ) • e n)
    (he₁ : ∀ n, star (e n) ⬝ᵥ e n = 1) :
    ∃ f : ∀ n, Fin n → ℂ,
      (∀ᶠ n in atTop, spikedCompanion ℓ a (q n) n *ᵥ f n =
        ((⨆ j, (isHermitian_spikedCompanion ℓ a (q n) n).eigenvalues j : ℝ) : ℂ) • f n) ∧
      (∀ᶠ n in atTop, star (f n) ⬝ᵥ f n = 1) ∧
      ∀ᶠ n in atTop, ‖e n 0‖ ^ 2 = ℓ / (⨆ i,
        (isHermitian_sampleCovariance (spikedCorner ℓ a (p n) n)).eigenvalues i) *
          ‖star (spikeVector a n) ⬝ᵥ f n‖ ^ 2 := by
  set lam : ℕ → ℝ := fun n ↦ ⨆ i,
    (isHermitian_sampleCovariance (spikedCorner ℓ a (p n) n)).eigenvalues i
  have hf (n : ℕ) : ∃ f : Fin n → ℂ, q n = p n - 1 → 0 < lam n →
      spikedCompanion ℓ a (q n) n *ᵥ f = (lam n : ℂ) • f ∧ star f ⬝ᵥ f = 1 ∧
        ‖e n 0‖ ^ 2 = ℓ / lam n * ‖star (spikeVector a n) ⬝ᵥ f‖ ^ 2 := by
    by_cases h : q n = p n - 1 ∧ 0 < lam n
    · obtain ⟨f, hf⟩ := exists_eigenvector_spikedCorner hℓ a h.1 h.2 (he n) (he₁ n)
      exact ⟨f, fun _ _ ↦ hf⟩
    · exact ⟨0, fun h₁ h₂ ↦ absurd ⟨h₁, h₂⟩ h⟩
  choose f hf using hf
  have hf' := hqp.and hpos
  refine ⟨f, hf'.mono fun n hn ↦ ?_, hf'.mono fun n hn ↦ (hf n hn.1 hn.2).2.1,
    hf'.mono fun n hn ↦ (hf n hn.1 hn.2).2.2⟩
  rw [← iSup_eigenvalues_spikedCorner hℓ a hn.1]
  exact (hf n hn.1 hn.2).1

/-- Under the hypotheses of `tendsto_iSup_eigenvalues_spikedCorner`, the squared coordinate `0` of
the top unit eigenvectors of the spiked sample covariance has the expected limit. -/
private lemma tendsto_norm_sq_apply_zero_spikedCorner (hy : 0 < y) (hℓ : 0 ≤ ℓ)
    (hqp : ∀ᶠ n in atTop, q n = p n - 1)
    (hedge : Tendsto (fun n ↦ ⨆ j, (isHermitian_bulkCompanion a (q n) n).eigenvalues j) atTop
      (𝓝 ((1 + √(y : ℝ)) ^ 2)))
    (hiso : ∀ t : ℝ, (1 + √(y : ℝ)) ^ 2 < t → Tendsto (fun n ↦ star (spikeVector a n) ⬝ᵥ
      (bulkCompanion a (q n) n - (t : ℂ) • 1)⁻¹ *ᵥ spikeVector a n) atTop
        (𝓝 ((marchenkoPasturCompanion y t : ℝ) : ℂ)))
    {e : ∀ n, Fin (p n) → ℂ}
    (he : ∀ n, sampleCovariance (spikedCorner ℓ a (p n) n) *ᵥ e n = ((⨆ i,
      (isHermitian_sampleCovariance (spikedCorner ℓ a (p n) n)).eigenvalues i : ℝ) : ℂ) • e n)
    (he₁ : ∀ n, star (e n) ⬝ᵥ e n = 1) :
    Tendsto (fun n ↦ ‖e n 0‖ ^ 2) atTop
      (𝓝 (if 1 + √(y : ℝ) < ℓ then (1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) else 0)) := by
  have hr := Real.sqrt_nonneg (y : ℝ)
  have hlam := tendsto_iSup_eigenvalues_spikedCorner hℓ hqp hedge hiso
  have hH (n : ℕ) := isHermitian_bulkCompanion a (q n) n
  have hB (n : ℕ) := isHermitian_spikedCompanion ℓ a (q n) n
  by_cases h : 1 + √(y : ℝ) < ℓ
  · simp only [h, ↓reduceIte] at hlam ⊢
    have hψ := one_add_sqrt_sq_lt_mul_one_add_div_sub_one h
    have hψ0 := (sq_nonneg _).trans_lt hψ
    obtain ⟨f, hf, hf₁, hef⟩ := exists_eigenvectors_spikedCompanion hℓ hqp
      (hlam.eventually (lt_mem_nhds hψ0)) he he₁
    have h := ((tendsto_const_nhds (x := ℓ)).div hlam hψ0.ne').mul
      (tendsto_norm_star_dotProduct_sq_marchenkoPastur_of_lt hH hedge hiso h hB hf hf₁)
    rw [div_mul_eq_mul_div, mul_div_mul_left _ _ (by linarith)] at h
    exact h.congr' (hef.mono fun _ h ↦ h.symm)
  · simp only [h, ↓reduceIte] at hlam ⊢
    have h0 : 0 < (1 + √(y : ℝ)) ^ 2 := by positivity
    obtain ⟨f, hf, hf₁, hef⟩ := exists_eigenvectors_spikedCompanion hℓ hqp
      (hlam.eventually (lt_mem_nhds h0)) he he₁
    rcases hℓ.eq_or_lt with rfl | hℓ0
    · exact tendsto_const_nhds.congr' (hef.mono fun _ h ↦ by simpa using h.symm)
    · have h := ((tendsto_const_nhds (x := ℓ)).div hlam h0.ne').mul
        (tendsto_norm_star_dotProduct_sq_marchenkoPastur_of_le hH hy hedge hiso hℓ0 (not_lt.1 h) hB
          hf hf₁)
      rw [mul_zero] at h
      exact h.congr' (hef.mono fun _ h ↦ h.symm)

end Array

/-! ### Almost-sure limits -/

section Complex

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {K y : ℝ≥0} {p : ℕ → ℕ}
  [∀ n, NeZero (p n)]

/-- The spiked sample covariance theorem for complex entries. -/
private theorem ae_tendsto_spikedCorner {x : ℕ × ℕ → Ω → ℂ} {ν : Measure ℂ}
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ ij, IsSubgaussianVector (x ij) K P) (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hℓ : 0 ≤ ℓ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ i, (isHermitian_sampleCovariance
          (spikedCorner ℓ (fun ij ↦ x ij ω) (p n) n)).eigenvalues i) atTop
        (𝓝 (if 1 + √(y : ℝ) < ℓ then ℓ * (1 + y / (ℓ - 1)) else (1 + √(y : ℝ)) ^ 2)) ∧
      ∀ e : ∀ n, Fin (p n) → ℂ,
        (∀ n, sampleCovariance (spikedCorner ℓ (fun ij ↦ x ij ω) (p n) n) *ᵥ e n = ((⨆ i,
          (isHermitian_sampleCovariance
            (spikedCorner ℓ (fun ij ↦ x ij ω) (p n) n)).eigenvalues i : ℝ) : ℂ) • e n) →
        (∀ n, star (e n) ⬝ᵥ e n = 1) → Tendsto (fun n ↦ ‖e n 0‖ ^ 2) atTop
          (𝓝 (if 1 + √(y : ℝ) < ℓ then (1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) else 0)) := by
  obtain ⟨hqp, hq⟩ := eventually_max_sub_add_eq_and_tendsto_div (y := y) (by exact_mod_cast hy) hp 1
  replace hqp : ∀ᶠ n in atTop, max (p n - 1) 1 = p n - 1 := hqp.mono fun n hn ↦ by omega
  have (n : ℕ) : NeZero (max (p n - 1) 1) := ⟨by omega⟩
  filter_upwards [ae_tendsto_iSup_eigenvalues_bulkCompanion_and_quadraticForm hx hindep hvar hsub
    hy hq] with ω ⟨hedge, hiso⟩
  exact ⟨tendsto_iSup_eigenvalues_spikedCorner hℓ hqp hedge hiso,
    fun e he he₁ ↦ tendsto_norm_sq_apply_zero_spikedCorner hy hℓ hqp hedge hiso he he₁⟩

end Complex

section RCLike

variable {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [MeasurableSpace Ω]
  {P : Measure Ω} {K y : ℝ≥0} {p : ℕ → ℕ} [∀ n, NeZero (p n)]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] [∀ n, NeZero (p n)] in
/-- The spiked sample covariance of the image of an array under the canonical embedding into `ℂ` is
the image of the spiked sample covariance. -/
private lemma sampleCovariance_spikedCorner_toComplexStarAlgHom (ℓ : ℝ) (a : ℕ × ℕ → 𝕜) (r n : ℕ)
    [NeZero r] : sampleCovariance (spikedCorner ℓ (fun ij ↦ toComplexStarAlgHom 𝕜 (a ij)) r n) =
      (sampleCovariance (spikedData 0 ℓ
        (Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j)))).map (toComplexStarAlgHom 𝕜) := by
  have h : (Matrix.of fun (i : Fin r) (j : Fin n) ↦ toComplexStarAlgHom 𝕜 (a (i, j))) =
      (Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j)).map (toComplexStarAlgHom 𝕜) := by
    ext i j
    rw [map_apply, of_apply, of_apply]
  rw [spikedCorner, h, spikedData_map, sampleCovariance_map]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
/-- The largest eigenvalue does not change under the canonical embedding into `ℂ`. -/
private lemma iSup_eigenvalues_eq_of_eq_map {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι 𝕜} {B : Matrix ι ι ℂ} (hB : B.IsHermitian) (hA : A.IsHermitian)
    (h : B = A.map (toComplexStarAlgHom 𝕜)) : ⨆ i, hB.eigenvalues i = ⨆ i, hA.eigenvalues i := by
  subst h
  rw [hA.eigenvalues_map_starAlgHom]

/-- The spiked sample covariance theorem for real or complex entries. -/
private theorem ae_tendsto_iSup_eigenvalues_and_norm_sq_apply_zero_sampleCovariance_spikedData
    {x : ℕ × ℕ → Ω → 𝕜} {ν : Measure 𝕜} (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ u : 𝕜, HasSubgaussianMGF (fun z ↦ RCLike.re (star u * z)) (‖u‖₊ ^ 2 * K) ν)
    (hy : 0 < y) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ i, (isHermitian_sampleCovariance (spikedData 0 ℓ
          (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω))).eigenvalues i) atTop
        (𝓝 (if 1 + √(y : ℝ) < ℓ then ℓ * (1 + y / (ℓ - 1)) else (1 + √(y : ℝ)) ^ 2)) ∧
      ∀ e : ∀ n, Fin (p n) → 𝕜,
        (∀ n, sampleCovariance (spikedData 0 ℓ
            (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω)) *ᵥ e n =
          ((⨆ i, (isHermitian_sampleCovariance (spikedData 0 ℓ
            (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω))).eigenvalues i : ℝ) : 𝕜) •
              e n) →
        (∀ n, star (e n) ⬝ᵥ e n = 1) → Tendsto (fun n ↦ ‖e n 0‖ ^ 2) atTop
          (𝓝 (if 1 + √(y : ℝ) < ℓ then (1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) else 0)) := by
  -- A negative spike acts as the spike `0`, and both are below the threshold.
  wlog hℓ : 0 ≤ ℓ generalizing ℓ
  · have h0 := this (ℓ := 0) le_rfl
    have hr := Real.sqrt_nonneg (y : ℝ)
    have h1 : ¬ 1 + √(y : ℝ) < ℓ := by linarith
    have h2 : ¬ 1 + √(y : ℝ) < 0 := by linarith
    simpa only [spikedData_of_nonpos _ (not_le.1 hℓ).le, h1, h2, ↓reduceIte] using h0
  set f := toComplexStarAlgHom 𝕜
  have hiso : Isometry f := isometry_toComplexStarAlgHom 𝕜
  have hf : Measurable f := hiso.continuous.measurable
  have hfn (z : 𝕜) : ‖f z‖ = ‖z‖ := hiso.norm_map_of_map_zero (map_zero f) z
  have hfr (r : ℝ) : f (r : 𝕜) = r := f.toAlgHom.commutes r
  have hvar' : ∫ z, ‖z‖ ^ 2 ∂ν.map f = 1 :=
    (integral_comp_norm_map_toComplexStarAlgHom ν (· ^ 2)).trans hvar
  have hsub' (ij : ℕ × ℕ) : IsSubgaussianVector (x ij) K P :=
    isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.2 fun u ↦
      HasSubgaussianMGF.of_map (X := fun z ↦ RCLike.re (star u * z)) (hx ij).aemeasurable
        ((hx ij).map_eq.symm ▸ hsub u)
  filter_upwards [ae_tendsto_spikedCorner (x := fun ij ω ↦ f (x ij ω))
    (fun ij ↦ (hasLaw_map hf.aemeasurable).fun_comp (hx ij)) (hindep.comp (fun _ ↦ f) fun _ ↦ hf)
    hvar' (fun ij ↦ (hsub' ij).linearIsometry_comp ⟨f.toAlgHom.toLinearMap, hfn⟩) hy hp hℓ]
    with ω hω
  have hS (n : ℕ) := sampleCovariance_spikedCorner_toComplexStarAlgHom ℓ (fun ij ↦ x ij ω) (p n) n
  have hlam (n : ℕ) := iSup_eigenvalues_eq_of_eq_map (isHermitian_sampleCovariance _)
    (isHermitian_sampleCovariance _) (hS n)
  simp only [hlam] at hω
  refine ⟨hω.1, fun e he he₁ ↦ ?_⟩
  have h := hω.2 (fun n i ↦ f (e n i)) (fun n ↦ ?_) (fun n ↦ ?_)
  · simpa only [hfn] using h
  · funext i
    have h := RingHom.map_mulVec (f : 𝕜 →+* ℂ) (sampleCovariance (spikedData 0 ℓ
      (Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω))) (e n) i
    rw [he n] at h
    rw [hS n]
    simp only [Function.comp_def, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.coe_coe, hfr] at h ⊢
    exact h.symm
  · have h := RingHom.map_dotProduct (f : 𝕜 →+* ℂ) (star (e n)) (e n)
    have hstar : (f : 𝕜 →+* ℂ) ∘ star (e n) = star fun i ↦ f (e n i) :=
      funext fun i ↦ by
        simp only [Function.comp_apply, Pi.star_apply, RingHom.coe_coe, map_star]
    rw [he₁ n, map_one, hstar] at h
    simpa only [Function.comp_def, RingHom.coe_coe] using h.symm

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
      (𝓝 (if 1 + √(y : ℝ) < ℓ then ℓ * (1 + y / (ℓ - 1)) else (1 + √(y : ℝ)) ^ 2)) :=
  (ae_tendsto_iSup_eigenvalues_and_norm_sq_apply_zero_sampleCovariance_spikedData hx hindep
    hvar hsub hy hp).mono fun _ h ↦ h.1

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
        (𝓝 (if 1 + √(y : ℝ) < ℓ then (1 - y / (ℓ - 1) ^ 2) / (1 + y / (ℓ - 1)) else 0)) :=
  (ae_tendsto_iSup_eigenvalues_and_norm_sq_apply_zero_sampleCovariance_spikedData hx hindep
    hvar hsub hy hp).mono fun _ h ↦ h.2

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
