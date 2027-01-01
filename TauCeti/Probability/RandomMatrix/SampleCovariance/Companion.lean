/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import TauCeti.Analysis.Matrix.Resolvent.NormalizedTrace
public import TauCeti.Analysis.Matrix.SampleCovariance.Companion
public import TauCeti.Probability.Distributions.MarchenkoPastur.Companion
public import TauCeti.Probability.Moments.SubGaussian.Vector
import TauCeti.Analysis.Matrix.Polarization
import TauCeti.Analysis.Matrix.Resolvent.Companion
import TauCeti.Analysis.Matrix.Resolvent.Outlier
import TauCeti.Analysis.Matrix.SampleCovariance.Measurable
import TauCeti.Analysis.Matrix.SampleCovariance.OperatorNorm
import TauCeti.Analysis.SpecificLimits.NatSub
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Matrix
import TauCeti.Probability.Moments.LinearForms
import TauCeti.Probability.Moments.SubGaussian.LinearForms
import TauCeti.Probability.RandomMatrix.QuadraticForm
import TauCeti.Probability.RandomMatrix.SampleCovariance.Edge
import TauCeti.Probability.RandomMatrix.SampleCovariance.MarchenkoPastur

/-!
# The companion of a sample covariance matrix in an independent direction

Let `Xₙ` be the top-left `q(n) × n` corner of one infinite array, where `q(n) / n → y ≥ 0`. The
entries of the array are independent with a common centred law of unit second absolute moment and
finite fourth moment. The companion `Xₙᴴ Xₙ / n` (`Matrix.sampleCovarianceCompanion`) of the sample
covariance `Xₙ Xₙᴴ / n` has the same largest eigenvalue, which for `y > 0` tends to the edge
`(1 + √y)²` of the Marchenko–Pastur law `MP_y`. For `y = 0` it is almost surely at most `1 + ε` for
large `n`, for every `ε > 0`, by comparison with a corner that has more rows. Let `uₙ` be a vector
of `n` independent sub-Gaussian variables with a common variance proxy and a common second absolute
moment `σₙ → σ`, divided by `√n`, and let `uₙ` be independent of `Xₙᴴ Xₙ / n`. Then almost surely
the quadratic forms `uₙᴴ (Xₙᴴ Xₙ / n - t)⁻¹ uₙ` tend to `σ m(t)` at every real `t > (1 + √y)²`,
where `m` is the companion transform of `MP_y`. In spiked models the directions are the conjugates
of finitely many further rows of the data array, divided by `√n`, and these rows are excluded from
the corner `Xₙ`. The limit of the corresponding matrix of sesquilinear forms is `m(t) • 1`.

## Main results

* `TauCeti.Probability.ae_tendsto_iSup_eigenvalues_sampleCovarianceCompanion`: the largest
  eigenvalue of the companion tends to `(1 + √y)²`.
* `TauCeti.Probability.ae_forall_eventually_eigenvalues_sampleCovarianceCompanion_lt`: almost surely
  the companion has no eigenvalues above any `t > (1 + √y)²` for large `n`, also for `y = 0`.
* `TauCeti.Probability.ae_tendsto_normalizedResolventTrace_sampleCovarianceCompanion`: the
  normalized resolvent traces of the companion tend to the companion transform of `MP_y`.
* `ae_forall_tendsto_star_dotProduct_inv_sampleCovarianceCompanion_sub_smul_one_mulVec`, in the
  namespace `TauCeti.Probability`: the isotropic law in an independent direction, above the edge.
* `ae_forall_tendsto_conjTranspose_mul_inv_sampleCovarianceCompanion_sub_smul_one_mul`, in the same
  namespace: the isotropic law in the directions of the conjugates of finitely many further rows,
  for sub-Gaussian entries, at every real point above the edge.

## References

* J. Baik, J. W. Silverstein, *Eigenvalues of large sample covariance matrices of spiked
  population models*, J. Multivariate Anal. 97 (2006), 1382–1408.
* F. Benaych-Georges, R. R. Nadakuditi, *The eigenvalues and eigenvectors of finite, low rank
  perturbations of large random matrices*, Adv. Math. 227 (2011), 494–521.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Topology Matrix
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : ℕ × ℕ → Ω → ℂ} {ν : Measure ℂ}
  {K : ℝ≥0} {y : ℝ≥0} {q : ℕ → ℕ}

/-- The companion of a corner of an array is a measurable function of the array. -/
private lemma measurable_sampleCovarianceCompanion_corner (s n : ℕ) : Measurable fun a : ℕ × ℕ → ℂ ↦
      sampleCovarianceCompanion (Matrix.of fun (i : Fin s) (j : Fin n) ↦ a (i, j)) :=
  measurable_sampleCovarianceCompanion.comp (by fun_prop)

/-- **The largest eigenvalue of the companion.** Let the entries of an array indexed by `ℕ × ℕ` be
independent complex variables with a common centred law `ν` of unit second absolute moment and
finite fourth moment. Let `q(n) / n → y > 0`, and let `Xₙ` be the top-left `q(n) × n` corner. Then
almost surely the largest eigenvalue of the companion `Xₙᴴ Xₙ / n` of the sample covariance tends to
the Marchenko–Pastur edge `(1 + √y)²`. -/
theorem ae_tendsto_iSup_eigenvalues_sampleCovarianceCompanion (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (h4 : MemLp id 4 ν) (hy : 0 < y) (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ⨆ j, (isHermitian_sampleCovarianceCompanion
      (Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω)).eigenvalues j) atTop
        (𝓝 ((1 + √y) ^ 2)) := by
  obtain ⟨q', _, hev, hq'⟩ :=
    hq.exists_neZero_and_eventually_eq_of_natCast_div (NNReal.coe_ne_zero.2 hy.ne')
  filter_upwards [ae_tendsto_eigenvalues₀_zero_sampleCovariance hx hindep hmean hvar h4 hy hq']
    with ω hω
  refine hω.congr' (hev.mono fun n hn ↦ ?_)
  rw [eigenvalues₀_zero_sampleCovariance, ← iSup_eigenvalues_sampleCovarianceCompanion, hn]

open scoped Matrix.Norms.L2Operator in
/-- **No eigenvalues of the companion above the edge.** Let the entries of an array indexed by
`ℕ × ℕ` be independent complex variables with a common centred law `ν` of unit second absolute
moment and finite fourth moment. Let `q(n) / n → y`, where `y = 0` is allowed, and let `Xₙ` be the
top-left `q(n) × n` corner. Then almost surely, for every `t > (1 + √y)²`, all eigenvalues of the
companion `Xₙᴴ Xₙ / n` are less than `t` for large `n`. -/
theorem ae_forall_eventually_eigenvalues_sampleCovarianceCompanion_lt
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (h4 : MemLp id 4 ν)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, (1 + √(y : ℝ)) ^ 2 < t → ∀ᶠ n in atTop, ∀ j,
      (isHermitian_sampleCovarianceCompanion
        (Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω)).eigenvalues j < t := by
  -- Compare with slightly more rows, whose proportion tends to `y + 1 / (k + 1) > 0`.
  let y' (k : ℕ) : ℝ≥0 := y + 1 / (k + 1)
  let q' (k n : ℕ) : ℕ := max (q n) ⌈(y' k : ℝ) * n⌉₊
  have hq' (k : ℕ) : Tendsto (fun n ↦ (q' k n : ℝ) / n) atTop (𝓝 (y' k)) := by
    have h := hq.max ((tendsto_nat_ceil_mul_div_atTop (y' k).coe_nonneg).comp
      tendsto_natCast_atTop_atTop)
    rw [max_eq_right (NNReal.coe_le_coe.2 le_self_add)] at h
    exact h.congr fun n ↦ by
      simp only [q', Function.comp_apply, Nat.cast_max, max_div_div_right n.cast_nonneg]
  have hy' : Tendsto (fun k ↦ (1 + √(y' k : ℝ)) ^ 2) atTop (𝓝 ((1 + √(y : ℝ)) ^ 2)) := by
    have h : Tendsto (fun k ↦ (y' k : ℝ)) atTop (𝓝 y) := by
      simpa [y'] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add (y : ℝ)
    exact (h.sqrt.const_add 1).pow 2
  filter_upwards [ae_all_iff.2 fun k ↦ ae_tendsto_iSup_eigenvalues_sampleCovarianceCompanion hx
    hindep hmean hvar h4 (by positivity : 0 < y' k) (hq' k)] with ω hω t ht
  obtain ⟨k, hk⟩ := (hy'.eventually_lt_const ht).exists
  filter_upwards [(hω k).eventually_lt_const hk] with n hn j
  refine ((Finite.le_ciSup _ j).trans ?_).trans_lt hn
  -- The corner with `q n` rows is a submatrix of the corner with `q' k n` rows.
  have hsub : (Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω) =
      (Matrix.of fun (i : Fin (q' k n)) (j : Fin n) ↦ x (i, j) ω).submatrix
        (Fin.castLE (le_max_left _ _)) id := by
    ext i j
    rw [submatrix_apply, of_apply, of_apply, Fin.val_castLE, id_eq]
  rw [iSup_eigenvalues_sampleCovarianceCompanion, iSup_eigenvalues_sampleCovarianceCompanion, hsub]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_submatrix_le _
    (Fin.castLE_injective (le_max_left _ _)) Function.injective_id) 2) (Nat.cast_nonneg _)

/-- **The resolvent trace of the companion.** Let the entries of an array indexed by `ℕ × ℕ` be
independent complex variables with a common centred law `ν` of unit second absolute moment. Let
`q(n) / n → y`, where `y = 0` is allowed, and let `Xₙ` be the top-left `q(n) × n` corner. Then
almost surely, for every non-real `z`, the normalized trace of `(Xₙᴴ Xₙ / n - z)⁻¹` tends to the
companion transform of `MP_y` at `z`. -/
theorem ae_tendsto_normalizedResolventTrace_sampleCovarianceCompanion (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, z.im ≠ 0 → Tendsto (fun n ↦ (sampleCovarianceCompanion
      (Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω)).normalizedResolventTrace z) atTop
        (𝓝 (marchenkoPasturCompanion y z)) := by
  rcases eq_zero_or_pos y with rfl | hy
  · -- The companion has small rank, so its transform tends to that of the zero matrix.
    refine .of_forall fun ω z hz ↦ ?_
    have hlim : marchenkoPasturCompanion 0 z = -z⁻¹ := by simp [marchenkoPasturCompanion_def]
    rw [hlim, tendsto_iff_norm_sub_tendsto_zero]
    have hbound := hq.mul_const (|z.im|⁻¹ + ‖z‖⁻¹)
    rw [NNReal.coe_zero, zero_mul] at hbound
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : NeZero n := ⟨hn⟩
    rw [← companionTransform_eq_normalizedResolventTrace _ hz, sub_neg_eq_add]
    simpa only [Fintype.card_fin] using norm_companionTransform_add_inv_le
      (Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω) hz
  obtain ⟨q', _, hev, hq'⟩ :=
    hq.exists_neZero_and_eventually_eq_of_natCast_div (NNReal.coe_ne_zero.2 hy.ne')
  filter_upwards [marchenkoPastur_ae hx hindep hmean hvar hy hq'] with ω hω z hz
  refine Tendsto.congr' (hev.mono fun n hn ↦ congrArg (fun r ↦ (sampleCovarianceCompanion
    (Matrix.of fun (i : Fin r) (j : Fin n) ↦ x (i, j) ω)).normalizedResolventTrace z) hn) ?_
  -- Work with a nonempty column type.
  rw [← tendsto_add_atTop_iff_nat 1, marchenkoPasturCompanion_def]
  exact (tendsto_resolventTransform_sampleCovarianceCompanion (n := fun n ↦ Fin (n + 1))
    (y := (y : ℝ)) _ (by simpa only [Fintype.card_fin] using (tendsto_add_atTop_iff_nat 1).2 hq')
      ((tendsto_add_atTop_iff_nat 1).2 hω) hz).congr fun n ↦
      resolventTransform_spectralMeasure _ _ ((isHermitian_sampleCovarianceCompanion
        _).notMem_spectrum_of_im_ne_zero (by simpa only [RCLike.im_eq_complex_im] using hz))

/-- **The isotropic law for the companion in an independent direction.** Let the entries of an array
indexed by `ℕ × ℕ` be independent complex variables with a common centred law `ν` of unit second
absolute moment and finite fourth moment. Let `q(n) / n → y`, where `y = 0` is allowed, and let `Xₙ`
be the top-left `q(n) × n` corner. For every `n` let `v n 0, …, v n (n - 1)` be independent complex
variables with second absolute moment `σ n`, where `σ n → σ₀`, sub-Gaussian in every direction with
a variance proxy `K` that does not depend on `n`. The laws of these variables may differ. Let the
vector `v n` be independent of the companion `Xₙᴴ Xₙ / n`, with any coupling across `n`, and let
`uₙ` be `v n` divided by `√n`. Then almost surely `uₙᴴ (Xₙᴴ Xₙ / n - t)⁻¹ uₙ` tends to `σ₀ m(t)` at
every real `t > (1 + √y)²`, where `m` is the companion transform of `MP_y`. -/
theorem ae_forall_tendsto_star_dotProduct_inv_sampleCovarianceCompanion_sub_smul_one_mulVec
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (h4 : MemLp id 4 ν)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) {v : ∀ n, Fin n → Ω → ℂ} {σ : ℕ → ℝ}
    {σ₀ : ℝ} (hσ : Tendsto σ atTop (𝓝 σ₀))
    (hvind : ∀ n, iIndepFun (v n) P) (hvsub : ∀ n j, IsSubgaussianVector (v n j) K P)
    (hvσ : ∀ n j, ∫ ω, ‖v n j ω‖ ^ 2 ∂P = σ n)
    (hxv : ∀ n, IndepFun (fun ω ↦ sampleCovarianceCompanion
      (Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω)) (fun ω j ↦ v n j ω) P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, (1 + √(y : ℝ)) ^ 2 < t → Tendsto (fun n : ℕ ↦
      star (fun j ↦ (((√n)⁻¹ : ℝ) : ℂ) * v n j ω) ⬝ᵥ
        (sampleCovarianceCompanion (Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω) -
          (t : ℂ) • 1)⁻¹ *ᵥ fun j ↦ (((√n)⁻¹ : ℝ) : ℂ) * v n j ω) atTop
        (𝓝 ((σ₀ * marchenkoPasturCompanion y t : ℝ) : ℂ)) := by
  -- The law holds simultaneously at the non-real points of a countable dense set `D`.
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hD : ∀ᵐ ω ∂P, ∀ z ∈ D, z.im ≠ 0 → Tendsto (fun n : ℕ ↦
      star (fun j ↦ (((√n)⁻¹ : ℝ) : ℂ) * v n j ω) ⬝ᵥ (sampleCovarianceCompanion
        (Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω) - z • 1)⁻¹ *ᵥ
          (fun j ↦ (((√n)⁻¹ : ℝ) : ℂ) * v n j ω) - (σ n : ℂ) * (sampleCovarianceCompanion
            (Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω)).normalizedResolventTrace z)
          atTop (𝓝 0) := by
    refine (ae_ball_iff hDc).2 fun z _ ↦ eventually_imp_distrib_left.2 fun hz ↦ ?_
    exact ae_tendsto_star_dotProduct_inv_sub_smul_one_mulVec_sub_mul_normalizedResolventTrace
      hvind hvsub hvσ
      (fun n ↦ (measurable_sampleCovarianceCompanion_corner (q n) n).comp_aemeasurable
        (aemeasurable_pi_iff.2 fun ij ↦ (hx ij).aemeasurable))
      (fun n ↦ .of_forall fun ω ↦ isHermitian_sampleCovarianceCompanion _) hxv hz
  filter_upwards [hD,
    ae_forall_eventually_eigenvalues_sampleCovarianceCompanion_lt hx hindep hmean hvar h4 hq,
    ae_tendsto_normalizedResolventTrace_sampleCovarianceCompanion hx hindep hmean hvar hq,
    ae_tendsto_sum_norm_inv_sqrt_mul_sq_sub hvind hvsub hvσ]
    with ω hωD hedge htrace hnorm t ht
  -- Pass from the upper half-plane to the real axis above the edge.
  let U : Set ℂ := {z | 0 < z.im}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_im
  have hne : (𝓝[U ∩ D] (t : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 <|
    closure_minimal (hDd.open_subset_closure_inter hU) isClosed_closure
      (by simp [U, Complex.closure_setOfPred_lt_im])
  have hcont : ContinuousAt (marchenkoPasturCompanion y : ℂ → ℂ) (t : ℂ) :=
    (hasDerivAt_marchenkoPasturCompanion (by simpa using notMem_support_marchenkoPastur_of_lt ht)
      (Complex.ofReal_ne_zero.2 (pos_of_one_add_sqrt_sq_lt ht).ne')).continuousAt
  rw [Complex.ofReal_mul, ← marchenkoPasturCompanion_ofReal]
  refine tendsto_star_dotProduct_inv_sub_smul_one_mulVec_of_le_nhds
    (fun n ↦ isHermitian_sampleCovarianceCompanion
      (Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω))
    (l' := 𝓝[U ∩ D] (t : ℂ))
    (((hnorm.add hσ).eventually (ge_mem_nhds (zero_add σ₀ ▸ lt_add_one σ₀))).mono fun _ h ↦ by
      rwa [sub_add_cancel] at h)
    hedge ht nhdsWithin_le_nhds
    (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    ((hcont.tendsto.const_mul _).mono_left nhdsWithin_le_nhds)
  have h := (hωD z hz.2 (ne_of_gt hz.1)).add
    (((Complex.continuous_ofReal.tendsto σ₀).comp hσ).mul (htrace z (ne_of_gt hz.1)))
  simpa only [Function.comp_apply, sub_add_cancel, zero_add] using h

/-! ### The isotropic law in the directions of finitely many conjugated rows -/

section Rows

variable {r : ℕ}

/-- The companion of the rows `r, r + 1, …` of the array is independent of the linear combinations
of the conjugates of its first `r` rows. -/
private lemma indepFun_sampleCovarianceCompanion_sum_star_mul (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (a : Fin r → ℂ) (s n : ℕ) :
    IndepFun (fun ω ↦ sampleCovarianceCompanion
        (Matrix.of fun (i : Fin s) (j : Fin n) ↦ x (i + r, j) ω))
      (fun ω (j : Fin n) ↦ ∑ i : Fin r, star (x (i, j) ω) * a i) P := by
  have hrow := iIndepFun.matrix_row (P := P) (X := fun ω ↦ Matrix.of fun i j ↦ x (i, j) ω)
  simp only [row_of, of_apply] at hrow
  have h := ((hrow hindep fun i j ↦ (hx _).aemeasurable).indepFun_prefix_shift
    (fun i ↦ aemeasurable_pi_iff.2 fun j ↦ (hx (i, j)).aemeasurable) r).symm
  simpa only [Function.comp_def, add_comm r] using
    h.comp (φ := fun z ↦ sampleCovarianceCompanion (Matrix.of fun (i : Fin s) (j : Fin n) ↦ z i j))
      (ψ := fun z (j : Fin n) ↦ ∑ i : Fin r, star (z i j) * a i)
      (measurable_sampleCovarianceCompanion.comp (by fun_prop)) (by fun_prop)

/-- **The isotropic law for the companion in the directions of finitely many conjugated rows.** Let
the entries of an array indexed by `ℕ × ℕ` be independent complex variables with a common law `ν` of
unit second absolute moment that is sub-Gaussian in every direction. Let `q(n) / n → y ≥ 0`, let
`Xₙ` be the `q(n) × n` matrix of the first `n` entries of the rows `r, …, r + q(n) - 1`, and let
`Uₙ` be the `n × r` matrix whose columns are the conjugates of the first `n` entries of the rows
`0, …, r - 1`, divided by `√n`.
Then almost surely `Uₙᴴ (Xₙᴴ Xₙ / n - t)⁻¹ Uₙ` tends to `m(t) • 1` at every real `t > (1 + √y)²`,
where `m` is the companion transform of `MP_y`. -/
theorem ae_forall_tendsto_conjTranspose_mul_inv_sampleCovarianceCompanion_sub_smul_one_mul
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hν : IsSubgaussianVector id K ν) (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, (1 + √(y : ℝ)) ^ 2 < t → Tendsto (fun n ↦
      (Matrix.of fun (j : Fin n) (i : Fin r) ↦ (((√n)⁻¹ : ℝ) : ℂ) * star (x (i, j) ω))ᴴ *
        (sampleCovarianceCompanion (Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i + r, j) ω) -
          (t : ℂ) • 1)⁻¹ *
            Matrix.of fun (j : Fin n) (i : Fin r) ↦ (((√n)⁻¹ : ℝ) : ℂ) * star (x (i, j) ω)) atTop
        (𝓝 (((marchenkoPasturCompanion y t : ℝ) : ℂ) • 1)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure ν := (hx (0, 0)).isProbabilityMeasure_iff.1 ‹_›
  have hsub (ij : ℕ × ℕ) : IsSubgaussianVector (x ij) K P :=
    (hx ij).isSubgaussianVector_id_iff.1 hν
  have hinj : Function.Injective fun ij : ℕ × ℕ ↦ (ij.1 + r, ij.2) :=
    (add_left_injective r).prodMap Function.injective_id
  have hcol (k : ℕ) : Function.Injective fun i : Fin r ↦ ((i : ℕ), k) :=
    fun _ _ h ↦ Fin.val_injective (congrArg Prod.fst h)
  have hrows : Function.Injective fun ij : Fin r × ℕ ↦ ((ij.1 : ℕ), ij.2) :=
    Fin.val_injective.prodMap Function.injective_id
  have hentry (ij : ℕ × ℕ) : ∫ ω, ‖x ij ω‖ ^ 2 ∂P = 1 :=
    ((hx ij).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)).trans hvar
  have hsq (a : Fin r → ℂ) (k : ℕ) :
      ∫ ω, ‖∑ i : Fin r, star (x (i, k) ω) * a i‖ ^ 2 ∂P = ∑ i, ‖a i‖ ^ 2 := by
    rw [integral_norm_sum_star_mul_sq_of_pairwise_indepFun (Z := fun i : Fin r ↦ x (i, k))
      (fun i _ ↦ (hsub _).memLp 2) (fun i _ ↦ (hsub _).integral_eq_zero)
      (fun _ _ _ _ h ↦ (hindep.precomp (hcol k)).indepFun h)]
    simp only [hentry, mul_one]
  have hcols := iIndepFun.matrix_col (P := P)
    (X := fun ω ↦ Matrix.of fun (i : Fin r) (j : ℕ) ↦ x (i, j) ω)
  simp only [col_apply', of_apply] at hcols
  have hcomb (a : Fin r → ℂ) : iIndepFun (fun k ω ↦ ∑ i : Fin r, star (x (i, k) ω) * a i) P :=
    (hcols (hindep.precomp hrows) fun i j ↦ (hx _).aemeasurable).comp
      (fun _ z ↦ ∑ i, star (z i) * a i) fun _ ↦ by fun_prop
  let a (i j : Fin r) (c : ℂ) : Fin r → ℂ := Pi.single i 1 + c • Pi.single j 1
  have hdir := ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
    (ae_ball_iff (Set.toFinite ({1, Complex.I} : Set ℂ)).countable).2 fun c _ ↦
      ae_forall_tendsto_star_dotProduct_inv_sampleCovarianceCompanion_sub_smul_one_mulVec
        (fun ij ↦ hx _) (hindep.precomp hinj) hν.integral_eq_zero hvar (hν.memLp 4) hq
        tendsto_const_nhds (fun n ↦ (hcomb (a i j c)).precomp (Fin.val_injective (n := n)))
        (fun _ k ↦ ((hindep.precomp (hcol k)).restrict _).isSubgaussianVector_sum_star_mul
          (fun i _ ↦ hsub (i, k)) _) (fun _ k ↦ hsq (a i j c) k) fun n ↦
            indepFun_sampleCovarianceCompanion_sum_star_mul hx hindep (a i j c) (q n) n
  filter_upwards [hdir] with ω hω t ht
  refine tendsto_of_forall_tendsto_star_dotProduct_mulVec fun i j c hc ↦ ?_
  have h := hω i j c hc t ht
  have hd (n : ℕ) : (fun k : Fin n ↦ (((√n)⁻¹ : ℝ) : ℂ) *
      ∑ l : Fin r, star (x (l, k) ω) * a i j c l) =
      (Matrix.of fun (j : Fin n) (i : Fin r) ↦ (((√n)⁻¹ : ℝ) : ℂ) * star (x (i, j) ω)) *ᵥ
        a i j c := by
    funext k
    simp only [mulVec, dotProduct, of_apply, Finset.mul_sum, mul_assoc]
  rw [Complex.ofReal_mul, ← RCLike.ofReal_eq_complex_ofReal,
    ofReal_sum_norm_sq_eq_dotProduct_star_self, mul_comm] at h
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  exact h.congr fun n ↦ (congrArg (fun u ↦ star u ⬝ᵥ _ *ᵥ u) (hd n)).trans
    (Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec _ _ _ _ _).symm

end Rows

end TauCeti.Probability
