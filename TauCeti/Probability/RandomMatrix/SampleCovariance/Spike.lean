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
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Resolvent.Companion
import TauCeti.Analysis.Matrix.SampleCovariance.OperatorNorm
import TauCeti.MeasureTheory.Integral.Bochner.ToComplex
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Distributions.MarchenkoPastur.Spike
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Independence.Matrix
import TauCeti.Probability.Moments.SubGaussian.Gaussian.ProperComplex
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real
import TauCeti.Probability.Moments.SubGaussian.Vector
import TauCeti.Probability.RandomMatrix.QuadraticForm
import TauCeti.Probability.RandomMatrix.SampleCovariance.Edge
import TauCeti.Probability.RandomMatrix.SampleCovariance.MarchenkoPastur
import TauCeti.Topology.Order.Lattice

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
private def bulkCompanion (a : ℕ × ℕ → ℂ) (r n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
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

/-- Dropping the row `0` of the array is injective on the indices. -/
private lemma injective_succ_fst : Function.Injective fun ij : ℕ × ℕ ↦ (ij.1 + 1, ij.2) :=
  (add_left_injective 1).prodMap Function.injective_id

/-- The companion of the rows `1, …, q n` has largest eigenvalue tending to `(1 + √y)²`. -/
private lemma ae_tendsto_iSup_eigenvalues_bulkCompanion [∀ n, NeZero (q n)]
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (h4 : MemLp id 4 ν) (hy : 0 < y)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ j,
      (isHermitian_bulkCompanion (fun ij ↦ x ij ω) (q n) n).eigenvalues j) atTop
        (𝓝 ((1 + √y) ^ 2)) := by
  filter_upwards [ae_tendsto_eigenvalues₀_zero_sampleCovariance
    (x := fun ij ↦ x (ij.1 + 1, ij.2)) (fun ij ↦ hx _) (hindep.precomp injective_succ_fst)
    hmean hvar h4 hy hq] with ω hω
  refine hω.congr fun n ↦ ?_
  rw [eigenvalues₀_zero_sampleCovariance]
  exact (iSup_eigenvalues_smul_conjTranspose_mul_self _ _).symm

/-- The normalized resolvent traces of the companion of the rows `1, …, q n` tend to the companion
transform of `MP_y` at every non-real point. -/
private lemma ae_tendsto_normalizedResolventTrace_bulkCompanion [∀ n, NeZero (q n)]
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hy : 0 < y)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, z.im ≠ 0 → Tendsto (fun n ↦
      (bulkCompanion (fun ij ↦ x ij ω) (q n) n).normalizedResolventTrace z) atTop
        (𝓝 (marchenkoPasturCompanion y z)) := by
  filter_upwards [marchenkoPastur_ae (x := fun ij ↦ x (ij.1 + 1, ij.2)) (fun ij ↦ hx _)
    (hindep.precomp injective_succ_fst) hmean hvar hy hq] with ω hω z hz
  -- Work with a nonempty column type.
  rw [← tendsto_add_atTop_iff_nat 1, marchenkoPasturCompanion_def]
  refine (tendsto_resolventTransform_sampleCovariance_companion (n := fun n ↦ n + 1) _
    ((tendsto_add_atTop_iff_nat 1).2 hq) ((tendsto_add_atTop_iff_nat 1).2 hω) hz).congr fun n ↦ ?_
  dsimp only
  rw [resolventTransform_spectralMeasure _ _ (IsHermitian.notMem_spectrum_of_im_ne_zero
    ((isHermitian_conjTranspose_mul_self _).smul (by simp [IsSelfAdjoint])) hz),
    bulkCompanion, Fintype.card_fin]

/-- The companion is a measurable function of the array. -/
private lemma measurable_bulkCompanion (r n : ℕ) :
    Measurable fun a : ℕ × ℕ → ℂ ↦ bulkCompanion a r n := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [bulkCompanion, Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply, of_apply]
  fun_prop

/-- The companion of the rows `1, …, r` is independent of the row `0`. -/
private lemma indepFun_bulkCompanion (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P)
    (r n : ℕ) :
    IndepFun (fun ω ↦ bulkCompanion (fun ij ↦ x ij ω) r n)
      (fun ω (j : Fin n) ↦ star (x (0, j) ω)) P := by
  let X (ω : Ω) : Matrix ℕ ℕ ℂ := Matrix.of fun i j ↦ x (i, j) ω
  have hX : AEMeasurable X P := aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦
    (hx (i, j)).aemeasurable
  have hrows : iIndepFun (fun i ω ↦ (X ω).row i) P :=
    iIndepFun.matrix_row (X := X) hindep fun i j ↦ (hx (i, j)).aemeasurable
  -- The companion of the rows `1, …, r` does not change if the row `0` is replaced by `0`.
  have hbulk (ω : Ω) : bulkCompanion (fun ij ↦ (X ω).updateRow 0 0 ij.1 ij.2) r n =
      bulkCompanion (fun ij ↦ x ij ω) r n := by
    simp only [bulkCompanion, updateRow_ne (Nat.succ_ne_zero _), X, of_apply]
  have hentries : Measurable fun (A : Matrix ℕ ℕ ℂ) (ij : ℕ × ℕ) ↦ A ij.1 ij.2 := by fun_prop
  have hstar : Measurable fun (v : ℕ → ℂ) (j : Fin n) ↦ star (v j) := by fun_prop
  have hf := (measurable_bulkCompanion r n).comp hentries
  have h := (hrows.indepFun_updateRow_zero hX 0).comp hf hstar
  exact h.congr (.of_forall hbulk) (.of_forall fun ω ↦ funext fun j ↦ by
    simp only [Function.comp_apply, X, of_apply])

/-- The exponent in the concentration bound for the quadratic form is linear in the sample size. -/
private lemma min_div_eq_natCast_mul (n : ℕ) (t L η : ℝ) :
    min (t ^ 2 / (L ^ 2 * ((1 / n : ℝ) ^ 2 * n * η⁻¹ ^ 2))) (t / (L * (|(1 / n : ℝ)| * η⁻¹))) =
      n * min (t ^ 2 * η ^ 2 / L ^ 2) (t * η / L) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn : (0 : ℝ) < n := by exact_mod_cast hn
  rw [mul_min_of_nonneg _ _ hn.le, abs_of_pos (by positivity)]
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  rcases eq_or_ne η 0 with rfl | hη
  · simp
  congr 1 <;> field_simp

/-- The resolvent quadratic form in the row `0` over `√n`, minus the normalized trace, is `n⁻¹`
times the quadratic form in the row itself minus the trace. -/
private lemma quadraticForm_sub_normalizedResolventTrace_eq (a : ℕ × ℕ → ℂ) (r n : ℕ) (z : ℂ) :
    star (spikeVector a n) ⬝ᵥ (bulkCompanion a r n - z • 1)⁻¹ *ᵥ spikeVector a n -
        (bulkCompanion a r n).normalizedResolventTrace z =
      ((1 / n : ℝ) : ℂ) * (star (fun j : Fin n ↦ star (a (0, j))) ⬝ᵥ
        (bulkCompanion a r n - z • 1)⁻¹ *ᵥ (fun j : Fin n ↦ star (a (0, j))) -
          ((1 : ℝ) : ℂ) * (bulkCompanion a r n - z • 1)⁻¹.trace) := by
  set v : Fin n → ℂ := fun j ↦ star (a (0, j))
  have hu : spikeVector a n = (((√n)⁻¹ : ℝ) : ℂ) • v :=
    funext fun j ↦ by rw [spikeVector, Pi.smul_apply, smul_eq_mul]
  have hq (R : Matrix (Fin n) (Fin n) ℂ) :
      star (spikeVector a n) ⬝ᵥ R *ᵥ spikeVector a n =
        ((1 / n : ℝ) : ℂ) * (star v ⬝ᵥ R *ᵥ v) := by
    simp only [hu, star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, ← ofReal_inv_sqrt_mul_self]
    ring
  rw [hq, normalizedResolventTrace_def, Fintype.card_fin]
  push_cast
  ring

/-- The quadratic form of the resolvent of the companion of the rows `1, …, r` in the row `0`
deviates from the normalized trace with probability exponentially small in the sample size. -/
private lemma measureReal_quadraticForm_sub_normalizedResolventTrace_gt_le
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ ij, IsSubgaussianVector (x ij) K P) (r n : ℕ) (z : ℂ) (t : ℝ) :
    P.real {ω | t < ‖star (spikeVector (fun ij ↦ x ij ω) n) ⬝ᵥ
        (bulkCompanion (fun ij ↦ x ij ω) r n - z • 1)⁻¹ *ᵥ spikeVector (fun ij ↦ x ij ω) n -
      (bulkCompanion (fun ij ↦ x ij ω) r n).normalizedResolventTrace z‖} ≤
      2 * Real.exp (n * -(1 / 150528 *
        min (t ^ 2 * |z.im| ^ 2 / (K : ℝ) ^ 2) (t * |z.im| / K))) := by
  have ha : AEMeasurable (fun ω ij ↦ x ij ω) P :=
    aemeasurable_pi_iff.2 fun ij ↦ (hx ij).aemeasurable
  have hinj : Function.Injective fun j : Fin n ↦ ((0 : ℕ), (j : ℕ)) := fun i j h ↦
    Fin.ext (congrArg Prod.snd h)
  have hZ : iIndepFun (fun (j : Fin n) ω ↦ star (x (0, j) ω)) P :=
    (hindep.precomp hinj).comp (fun _ ↦ star) fun _ ↦ continuous_star.measurable
  have hv (j : Fin n) : ∫ ω, ‖star (x (0, j) ω)‖ ^ 2 ∂P = 1 := by
    simpa only [norm_star, Function.comp_def] using
      ((hx (0, j)).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)).trans hvar
  have hsubZ (j : Fin n) (u : ℂ) :
      HasSubgaussianMGF (fun ω ↦ (star u * star (x (0, j) ω)).re) (‖u‖₊ ^ 2 * K) P := by
    have h := isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.1 (hsub (0, j)) (star u)
    rw [nnNorm_star] at h
    refine h.congr (.of_forall fun ω ↦ ?_)
    simp
  have h := hZ.measureReal_norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_smul_trace_gt_le
    (fun j u ↦ hsubZ j u) hv
    ((measurable_bulkCompanion r n).comp_aemeasurable ha)
    (.of_forall fun ω ↦ isHermitian_bulkCompanion (fun ij ↦ x ij ω) r n)
    (indepFun_bulkCompanion hx hindep r n) z (1 / n : ℝ) (d := n) (by simp) (t := t)
  rw [min_div_eq_natCast_mul] at h
  simp only [quadraticForm_sub_normalizedResolventTrace_eq]
  refine h.trans_eq ?_
  congr 2
  ring

/-- The quadratic form of the resolvent of the companion of the rows `1, …, q n` in the row `0`
concentrates, almost surely, about the normalized trace. -/
private lemma ae_tendsto_quadraticForm_sub_normalizedResolventTrace
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ ij, IsSubgaussianVector (x ij) K P) (q : ℕ → ℕ) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ star (spikeVector (fun ij ↦ x ij ω) n) ⬝ᵥ
        (bulkCompanion (fun ij ↦ x ij ω) (q n) n - z • 1)⁻¹ *ᵥ spikeVector (fun ij ↦ x ij ω) n -
      (bulkCompanion (fun ij ↦ x ij ω) (q n) n).normalizedResolventTrace z) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let L : ℝ≥0 := max K 1
  have : 0 < (L : ℝ) := by exact_mod_cast one_pos.trans_le (le_max_right K 1)
  have : 0 < |z.im| := abs_pos.2 hz
  refine TauCeti.MeasureTheory.ae_tendsto_of_tsum_dist_ge_ne_top fun ε hε ↦ ?_
  -- The exceptional probabilities are at most `2 exp (-c n)` with `c > 0`.
  set c : ℝ := 1 / 150528 * min ((ε / 2) ^ 2 * |z.im| ^ 2 / (L : ℝ) ^ 2) (ε / 2 * |z.im| / L)
  have hc : 0 < c := by positivity
  refine ne_top_of_le_ne_top (Summable.tsum_ofReal_ne_top
    ((Real.summable_exp_nat_mul_iff.2 (neg_neg_of_pos hc)).mul_left 2))
    (tsum_le_tsum fun n ↦ ?_)
  rw [← ofReal_measureReal]
  refine ENNReal.ofReal_le_ofReal ((measureReal_mono fun ω hω ↦ ?_).trans
    (measureReal_quadraticForm_sub_normalizedResolventTrace_gt_le hx hindep hvar
      (fun ij ↦ (hsub ij).mono (le_max_left K 1)) (q n) n z (ε / 2)))
  rw [Set.mem_ofPred_eq, dist_zero_right] at hω
  exact (half_lt_self hε).trans_le hω

/-- The squared norm of the row `0` divided by `√n` is almost surely eventually at most `2`. -/
private lemma ae_eventually_sum_norm_sq_spikeVector_le (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∑ j, ‖spikeVector (fun ij ↦ x ij ω) n j‖ ^ 2 ≤ 2 := by
  have hint : Integrable (fun z : ℂ ↦ ‖z‖ ^ 2) ν := integrable_of_integral_eq_one hvar
  have hY (j : ℕ) : HasLaw (fun ω ↦ ‖x (0, j) ω‖ ^ 2) (ν.map fun z ↦ ‖z‖ ^ 2) P :=
    (hasLaw_map (X := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop)).fun_comp (hx (0, j))
  filter_upwards [strong_law_ae_real (fun j ω ↦ ‖x (0, j) ω‖ ^ 2)
    ((hx (0, 0)).integrable_comp hint)
    (fun i j hij ↦ (hindep.indepFun (i := (0, i)) (j := (0, j)) (by simpa using hij)).comp
      (φ := fun z : ℂ ↦ ‖z‖ ^ 2) (ψ := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop) (by fun_prop))
    fun j ↦ (hY j).identDistrib (hY 0)] with ω hω
  have h1 : ∫ ω, ‖x (0, 0) ω‖ ^ 2 ∂P = 1 :=
    ((hx (0, 0)).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)).trans hvar
  rw [h1] at hω
  filter_upwards [hω.eventually (ge_mem_nhds one_lt_two)] with n hn
  refine le_of_eq_of_le ?_ hn
  rw [Finset.sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [spikeVector, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    inv_pow, Real.sq_sqrt n.cast_nonneg]
  ring

/-- **The isotropic law for the companion in the direction of the independent row `0`.** Almost
surely, `uᴴ (A - t)⁻¹ u` tends to the companion transform of `MP_y` at every real `t` above the
edge, where `A` is the companion of the rows `1, …, q n` and `uᴴ` is the row `0` over `√n`. -/
private lemma ae_tendsto_quadraticForm_bulkCompanion [∀ n, NeZero (q n)]
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hsub : ∀ ij, IsSubgaussianVector (x ij) K P)
    (h4 : MemLp id 4 ν) (hy : 0 < y) (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, (1 + √(y : ℝ)) ^ 2 < t → Tendsto (fun n ↦
      star (spikeVector (fun ij ↦ x ij ω) n) ⬝ᵥ
        (bulkCompanion (fun ij ↦ x ij ω) (q n) n - (t : ℂ) • 1)⁻¹ *ᵥ
          spikeVector (fun ij ↦ x ij ω) n) atTop
        (𝓝 ((marchenkoPasturCompanion y t : ℝ) : ℂ)) := by
  -- The law holds simultaneously at the non-real points of a countable dense set `D`.
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hD : ∀ᵐ ω ∂P, ∀ z ∈ D, z.im ≠ 0 → Tendsto (fun n ↦
      star (spikeVector (fun ij ↦ x ij ω) n) ⬝ᵥ
        (bulkCompanion (fun ij ↦ x ij ω) (q n) n - z • 1)⁻¹ *ᵥ spikeVector (fun ij ↦ x ij ω) n -
      (bulkCompanion (fun ij ↦ x ij ω) (q n) n).normalizedResolventTrace z) atTop (𝓝 0) := by
    refine (ae_ball_iff hDc).2 fun z _ ↦ ?_
    by_cases hz : z.im = 0
    · exact .of_forall fun _ h ↦ absurd hz h
    · filter_upwards [ae_tendsto_quadraticForm_sub_normalizedResolventTrace hx hindep hvar hsub q
        hz] with ω hω _ using hω
  filter_upwards [hD, ae_tendsto_iSup_eigenvalues_bulkCompanion hx hindep hmean hvar h4 hy hq,
    ae_tendsto_normalizedResolventTrace_bulkCompanion hx hindep hmean hvar hy hq,
    ae_eventually_sum_norm_sq_spikeVector_le hx hindep hvar] with ω hωD hedge htrace hnorm t ht
  -- Pass from the upper half-plane to the real axis above the edge.
  let U : Set ℂ := {z | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hne : (𝓝[U ∩ D] (t : ℂ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    refine closure_minimal (hDd.open_subset_closure_inter hU) isClosed_closure ?_
    rw [Complex.closure_setOfPred_lt_im]
    simp
  have hcont : ContinuousAt (marchenkoPasturCompanion y : ℂ → ℂ) (t : ℂ) := by
    refine (hasDerivAt_marchenkoPasturCompanion ?_ ?_).continuousAt
    · rintro ⟨s, hs, hst⟩
      rw [Complex.coe_algebraMap, Complex.ofReal_inj] at hst
      exact notMem_support_marchenkoPastur_of_lt (hst ▸ ht) hs
    · exact Complex.ofReal_ne_zero.2 (pos_of_one_add_sqrt_sq_lt ht).ne'
  rw [← marchenkoPasturCompanion_ofReal]
  refine tendsto_star_dotProduct_inv_sub_smul_one_mulVec_of_le_nhds
    (fun n ↦ isHermitian_bulkCompanion (fun ij ↦ x ij ω) (q n) n) (l' := 𝓝[U ∩ D] (t : ℂ))
    hnorm (fun _ ↦ eventually_forall_lt_of_tendsto_ciSup hedge) ht nhdsWithin_le_nhds
    (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  simpa using (hωD z hz.2 (ne_of_gt hz.1)).add (htrace z (ne_of_gt hz.1))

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

/-- The row counts `max (p n - 1) 1` are eventually `p n - 1` and have the aspect ratio of `p`. -/
private lemma eventually_max_pred_eq_and_tendsto (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) :
    (∀ᶠ n in atTop, max (p n - 1) 1 = p n - 1) ∧
      Tendsto (fun n ↦ ((max (p n - 1) 1 : ℕ) : ℝ) / n) atTop (𝓝 y) := by
  have hptop : Tendsto (fun n ↦ (p n : ℝ)) atTop atTop := by
    refine (hp.pos_mul_atTop (by exact_mod_cast hy) tendsto_natCast_atTop_atTop).congr'
      ((eventually_ne_atTop 0).mono fun n hn ↦ ?_)
    exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)
  have hev : ∀ᶠ n in atTop, max (p n - 1) 1 = p n - 1 := by
    filter_upwards [(tendsto_natCast_atTop_iff.1 hptop).eventually_ge_atTop 2] with n hn
    omega
  refine ⟨hev, ?_⟩
  have h := hp.sub tendsto_one_div_atTop_nhds_zero_nat
  rw [sub_zero] at h
  refine h.congr' (hev.mono fun n hn ↦ ?_)
  dsimp only
  rw [hn, Nat.cast_sub (NeZero.one_le), Nat.cast_one, sub_div]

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
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmean : ∫ z, z ∂ν = 0 := (hx (0, 0)).integral_eq.symm.trans (hsub (0, 0)).integral_eq_zero
  -- The fourth moment is finite, since the real and imaginary parts are sub-Gaussian.
  have h4 : MemLp id 4 ν := by
    have hs := isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.1 (hsub (0, 0))
    have h : MemLp (x (0, 0)) 4 P := memLp_re_im_iff.1
      ⟨(hasSubgaussianMGF_re_of_star_mul hs).memLp 4, (hasSubgaussianMGF_im_of_star_mul hs).memLp 4⟩
    rw [← (hx (0, 0)).map_eq,
      memLp_map_measure_iff aestronglyMeasurable_id (hx (0, 0)).aemeasurable]
    exact h
  obtain ⟨hqp, hq⟩ := eventually_max_pred_eq_and_tendsto hy hp
  have (n : ℕ) : NeZero (max (p n - 1) 1) := ⟨by omega⟩
  filter_upwards [ae_tendsto_iSup_eigenvalues_bulkCompanion hx hindep hmean hvar h4 hy hq,
    ae_tendsto_quadraticForm_bulkCompanion hx hindep hmean hvar hsub h4 hy hq] with ω hedge hiso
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
