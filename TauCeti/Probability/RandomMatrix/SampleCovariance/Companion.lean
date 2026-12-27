/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Probability.Distributions.MarchenkoPastur.Companion
public import TauCeti.Probability.Moments.SubGaussian.Vector
import Mathlib.Probability.StrongLaw
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Analysis.Matrix.Polarization
import TauCeti.Analysis.Matrix.Resolvent.Companion
import TauCeti.Analysis.Matrix.Resolvent.Outlier
import TauCeti.Analysis.Matrix.SampleCovariance.OperatorNorm
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Independence.Matrix
import TauCeti.Probability.Moments.Sample.Mean
import TauCeti.Probability.RandomMatrix.QuadraticForm
import TauCeti.Probability.RandomMatrix.SampleCovariance.Edge
import TauCeti.Probability.RandomMatrix.SampleCovariance.MarchenkoPastur
import TauCeti.Topology.Order.Lattice

/-!
# The companion of a sample covariance matrix in an independent direction

The companion `Xᴴ X / n` of the sample covariance `X Xᴴ / n` of a `q(n) × n` data matrix with
independent entries, where `q(n) / n → y > 0`, has the largest eigenvalue of the sample covariance,
and its resolvent is close to a multiple of the identity in random directions `u` with independent
sub-Gaussian coordinates that are independent of `X`: the quadratic forms `uᴴ (Xᴴ X / n - t)⁻¹ u`
tend almost surely to `‖u‖² m(t)`, where `m` is the companion transform of the Marchenko–Pastur law
`MP_y`. The directions relevant to spiked models are given by further rows of the data matrix, so
the isotropic law is stated for these.

## Main results

* `TauCeti.Probability.ae_tendsto_iSup_eigenvalues_companion`: the largest eigenvalue of the
  companion tends to `(1 + √y)²`.
* `TauCeti.Probability.ae_forall_tendsto_conjTranspose_mul_inv_companion_sub_smul_one_mul`: the
  isotropic law in the directions of finitely many further rows, at every real point above the edge.
* `TauCeti.Probability.ae_forall_tendsto_sum_norm_sq_row`: the normalized rows have norm tending
  to `1`.
* `TauCeti.Probability.eventually_max_sub_add_eq_and_tendsto_div`: removing finitely many rows does
  not change the aspect ratio.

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

/-! ### Companions and normalized directions -/

/-- The companion `Xᴴ X / n` of the top-left `r × n` corner `X` of the array `a`. -/
private abbrev companion (a : ℕ × ℕ → ℂ) (r n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  (1 / (Fintype.card (Fin n) : ℝ)) • ((Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j))ᴴ *
    Matrix.of fun (i : Fin r) (j : Fin n) ↦ a (i, j))

/-- The first `n` terms of the sequence `v`, divided by `√n`. -/
private abbrev direction (v : ℕ → ℂ) (n : ℕ) : Fin n → ℂ := fun j ↦ (((√n)⁻¹ : ℝ) : ℂ) * v j

private lemma isHermitian_companion (a : ℕ × ℕ → ℂ) (r n : ℕ) : (companion a r n).IsHermitian :=
  (isHermitian_conjTranspose_mul_self _).smul (by simp [IsSelfAdjoint])

/-- The resolvent quadratic form in a direction, minus the multiple `κ` of the normalized trace, is
`n⁻¹` times the quadratic form in the unnormalized vector minus `κ` times the trace. -/
private lemma quadraticForm_sub_mul_normalizedResolventTrace_eq (a : ℕ × ℕ → ℂ) (v : ℕ → ℂ)
    (r n : ℕ) (κ : ℝ) (z : ℂ) :
    star (direction v n) ⬝ᵥ (companion a r n - z • 1)⁻¹ *ᵥ direction v n -
        κ * (companion a r n).normalizedResolventTrace z =
      ((1 / n : ℝ) : ℂ) * (star (fun j : Fin n ↦ v j) ⬝ᵥ
        (companion a r n - z • 1)⁻¹ *ᵥ (fun j : Fin n ↦ v j) -
          (κ : ℂ) * (companion a r n - z • 1)⁻¹.trace) := by
  have hu : direction v n = (((√n)⁻¹ : ℝ) : ℂ) • fun j : Fin n ↦ v j :=
    funext fun j ↦ by rw [Pi.smul_apply, smul_eq_mul]
  have hsq : (((√n)⁻¹ : ℝ) : ℂ) * (((√n)⁻¹ : ℝ) : ℂ) = ((1 / n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt n.cast_nonneg, one_div]
  rw [normalizedResolventTrace_def, Fintype.card_fin, hu]
  simp only [star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal, ← mul_assoc, hsq]
  push_cast
  ring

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

/-- **Removing finitely many rows does not change the aspect ratio.** If `p(n) / n → y > 0`, then
the row counts `max (p(n) - r) 1`, which are at least `1`, are eventually `p(n) - r`, and they have
the same aspect ratio `y`. -/
theorem eventually_max_sub_add_eq_and_tendsto_div {p : ℕ → ℕ} {y : ℝ} (hy : 0 < y)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (r : ℕ) :
    (∀ᶠ n in atTop, max (p n - r) 1 + r = p n) ∧
      Tendsto (fun n ↦ ((max (p n - r) 1 : ℕ) : ℝ) / n) atTop (𝓝 y) := by
  have hptop : Tendsto (fun n ↦ (p n : ℝ)) atTop atTop :=
    (hp.pos_mul_atTop hy tendsto_natCast_atTop_atTop).congr'
      ((eventually_ne_atTop 0).mono fun n hn ↦ div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn))
  have hev : ∀ᶠ n in atTop, max (p n - r) 1 + r = p n := by
    filter_upwards [(tendsto_natCast_atTop_iff.1 hptop).eventually_ge_atTop (r + 1)] with n hn
    omega
  refine ⟨hev, ?_⟩
  have h := hp.sub (tendsto_const_div_atTop_nhds_zero_nat (r : ℝ))
  rw [sub_zero] at h
  refine h.congr' (hev.mono fun n hn ↦ ?_)
  dsimp only
  rw [← sub_div, eq_comm, eq_sub_iff_add_eq.2 (by exact_mod_cast hn :
    ((max (p n - r) 1 : ℕ) : ℝ) + r = p n)]

/-! ### Almost-sure limits -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {x : ℕ × ℕ → Ω → ℂ} {ν : Measure ℂ}
  {K : ℝ≥0} {y : ℝ≥0} {q : ℕ → ℕ}

/-- **The largest eigenvalue of the companion.** Let the entries of an array indexed by `ℕ × ℕ` be
independent complex variables with a common centred law `ν` of unit second absolute moment and
finite fourth moment. Let `q(n) ≥ 1` with `q(n) / n → y > 0`, and let `Xₙ` be the top-left
`q(n) × n` corner. Then almost surely the largest eigenvalue of the companion `Xₙᴴ Xₙ / n` of the
sample covariance tends to the Marchenko–Pastur edge `(1 + √y)²`. -/
theorem ae_tendsto_iSup_eigenvalues_companion [∀ n, NeZero (q n)]
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (h4 : MemLp id 4 ν) (hy : 0 < y)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ hC : ∀ n, ((1 / (Fintype.card (Fin n) : ℝ)) •
        ((Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω)ᴴ *
          Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω)).IsHermitian,
      Tendsto (fun n ↦ ⨆ j, (hC n).eigenvalues j) atTop (𝓝 ((1 + √y) ^ 2)) := by
  filter_upwards [ae_tendsto_eigenvalues₀_zero_sampleCovariance hx hindep hmean hvar h4 hy hq]
    with ω hω hC
  refine hω.congr fun n ↦ ?_
  rw [eigenvalues₀_zero_sampleCovariance]
  exact (iSup_eigenvalues_smul_conjTranspose_mul_self _ _).symm

/-- The normalized resolvent traces of the companion tend to the companion transform of `MP_y` at
every non-real point. -/
private lemma ae_tendsto_normalizedResolventTrace_companion [∀ n, NeZero (q n)]
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (hy : 0 < y)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ z : ℂ, z.im ≠ 0 → Tendsto (fun n ↦
      (companion (fun ij ↦ x ij ω) (q n) n).normalizedResolventTrace z) atTop
        (𝓝 (marchenkoPasturCompanion y z)) := by
  filter_upwards [marchenkoPastur_ae hx hindep hmean hvar hy hq] with ω hω z hz
  -- Work with a nonempty column type.
  rw [← tendsto_add_atTop_iff_nat 1, marchenkoPasturCompanion_def]
  refine (tendsto_resolventTransform_sampleCovariance_companion (n := fun n ↦ n + 1) _
    ((tendsto_add_atTop_iff_nat 1).2 hq) ((tendsto_add_atTop_iff_nat 1).2 hω) hz).congr fun n ↦ ?_
  dsimp only
  rw [resolventTransform_spectralMeasure _ _ (IsHermitian.notMem_spectrum_of_im_ne_zero
    ((isHermitian_conjTranspose_mul_self _).smul (by simp [IsSelfAdjoint])) hz),
    companion, Fintype.card_fin]

/-- The companion is a measurable function of the data matrix. -/
private lemma measurable_smul_conjTranspose_mul_self (r n : ℕ) :
    Measurable fun X : Matrix (Fin r) (Fin n) ℂ ↦ (1 / (Fintype.card (Fin n) : ℝ)) • (Xᴴ * X) := by
  refine Measurable.of_eval_matrix _ fun i j ↦ ?_
  simp only [Matrix.smul_apply, Matrix.mul_apply, conjTranspose_apply]
  fun_prop

variable {v : ℕ → Ω → ℂ} {ν₀ : Measure ℂ}

/-- The quadratic form of the resolvent of the companion in an independent direction deviates from
the multiple `κ` of the normalized trace with probability exponentially small in the sample size,
where `κ` is the variance of the coordinates of the direction. -/
private lemma measureReal_quadraticForm_sub_mul_normalizedResolventTrace_gt_le
    (hx : ∀ ij, AEMeasurable (x ij) P) (hv : ∀ j, HasLaw (v j) ν₀ P) (hvind : iIndepFun v P)
    (hvsub : ∀ j, IsSubgaussianVector (v j) K P) {r n : ℕ}
    (hxv : IndepFun (fun ω ↦ Matrix.of fun (i : Fin r) (j : Fin n) ↦ x (i, j) ω)
      (fun ω (j : Fin n) ↦ v j ω) P) (z : ℂ) (t : ℝ) :
    P.real {ω | t < ‖star (direction (fun j ↦ v j ω) n) ⬝ᵥ
        (companion (fun ij ↦ x ij ω) r n - z • 1)⁻¹ *ᵥ direction (fun j ↦ v j ω) n -
      ((∫ z, ‖z‖ ^ 2 ∂ν₀ : ℝ) : ℂ) *
        (companion (fun ij ↦ x ij ω) r n).normalizedResolventTrace z‖} ≤
      2 * Real.exp (n * -(1 / 150528 *
        min (t ^ 2 * |z.im| ^ 2 / (K : ℝ) ^ 2) (t * |z.im| / K))) := by
  have hX : AEMeasurable (fun ω ↦ Matrix.of fun (i : Fin r) (j : Fin n) ↦ x (i, j) ω) P :=
    aemeasurable_pi_iff.2 fun i ↦ aemeasurable_pi_iff.2 fun j ↦ hx (i, j)
  have hvv (j : Fin n) : ∫ ω, ‖v j ω‖ ^ 2 ∂P = ∫ z, ‖z‖ ^ 2 ∂ν₀ :=
    (hv j).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)
  have hm := measurable_smul_conjTranspose_mul_self r n
  have h := (hvind.precomp Fin.val_injective)
    |>.measureReal_norm_star_dotProduct_inv_sub_smul_one_mulVec_sub_smul_trace_gt_le
      (fun j ↦ isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.1 (hvsub j)) hvv
      (hm.comp_aemeasurable hX) (.of_forall fun ω ↦ isHermitian_companion (fun ij ↦ x ij ω) r n)
      (hxv.comp hm measurable_id) z (1 / n : ℝ) (d := n) (by simp) (t := t)
  rw [min_div_eq_natCast_mul] at h
  simp only [quadraticForm_sub_mul_normalizedResolventTrace_eq]
  refine h.trans_eq ?_
  congr 2
  ring

/-- The quadratic form of the resolvent of the companion in an independent direction concentrates,
almost surely, about a multiple of the normalized trace. -/
private lemma ae_tendsto_quadraticForm_sub_mul_normalizedResolventTrace
    (hx : ∀ ij, AEMeasurable (x ij) P) (hv : ∀ j, HasLaw (v j) ν₀ P) (hvind : iIndepFun v P)
    (hvsub : ∀ j, IsSubgaussianVector (v j) K P)
    (hxv : ∀ n, IndepFun (fun ω ↦ Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω)
      (fun ω (j : Fin n) ↦ v j ω) P) {z : ℂ} (hz : z.im ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ star (direction (fun j ↦ v j ω) n) ⬝ᵥ
        (companion (fun ij ↦ x ij ω) (q n) n - z • 1)⁻¹ *ᵥ direction (fun j ↦ v j ω) n -
      ((∫ z, ‖z‖ ^ 2 ∂ν₀ : ℝ) : ℂ) *
        (companion (fun ij ↦ x ij ω) (q n) n).normalizedResolventTrace z) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hvind.isProbabilityMeasure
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
    (measureReal_quadraticForm_sub_mul_normalizedResolventTrace_gt_le hx hv hvind
      (fun j ↦ (hvsub j).mono (le_max_left K 1)) (hxv n) z (ε / 2)))
  rw [Set.mem_ofPred_eq, dist_zero_right] at hω
  exact (half_lt_self hε).trans_le hω

/-- The squared norms of the normalized directions converge almost surely, by the strong law of
large numbers. -/
private lemma ae_tendsto_sum_norm_sq_direction (hv : ∀ j, HasLaw (v j) ν₀ P)
    (hvind : iIndepFun v P) (hint : Integrable (fun z ↦ ‖z‖ ^ 2) ν₀) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ j, ‖direction (fun j ↦ v j ω) n j‖ ^ 2) atTop
      (𝓝 (∫ z, ‖z‖ ^ 2 ∂ν₀)) := by
  have hY (j : ℕ) : HasLaw (fun ω ↦ ‖v j ω‖ ^ 2) (ν₀.map fun z ↦ ‖z‖ ^ 2) P :=
    (hasLaw_map (X := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop)).fun_comp (hv j)
  filter_upwards [strong_law_ae_real (fun j ω ↦ ‖v j ω‖ ^ 2) ((hv 0).integrable_comp hint)
    (fun i j hij ↦ (hvind.indepFun hij).comp
      (φ := fun z : ℂ ↦ ‖z‖ ^ 2) (ψ := fun z : ℂ ↦ ‖z‖ ^ 2) (by fun_prop) (by fun_prop))
    fun j ↦ (hY j).identDistrib (hY 0)] with ω hω
  have h1 : ∫ ω, ‖v 0 ω‖ ^ 2 ∂P = ∫ z, ‖z‖ ^ 2 ∂ν₀ :=
    (hv 0).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)
  rw [h1] at hω
  refine hω.congr fun n ↦ ?_
  rw [Finset.sum_range, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt n.cast_nonneg]
  ring

/-- **The rows of the data matrix have norm asymptotic to `√n`.** Let the entries of an array
indexed by `ℕ × ℕ` be independent complex variables with a common law of unit second absolute
moment. Then almost surely, for every row, the vector of the conjugates of its first `n` entries
divided by `√n` has squared norm tending to `1`. -/
theorem ae_forall_tendsto_sum_norm_sq_row (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) :
    ∀ᵐ ω ∂P, ∀ i : ℕ, Tendsto (fun n ↦
      ∑ j : Fin n, ‖(((√n)⁻¹ : ℝ) : ℂ) * star (x (i, j) ω)‖ ^ 2) atTop (𝓝 1) := by
  refine ae_all_iff.2 fun i ↦ ?_
  have hinj : Function.Injective fun j : ℕ ↦ (i, j) := fun j k h ↦ congrArg Prod.snd h
  filter_upwards [ae_tendsto_sum_norm_sq_direction (fun j ↦ hx (i, j)) (hindep.precomp hinj)
    (integrable_of_integral_eq_one hvar)] with ω hω
  rw [hvar] at hω
  simpa only [norm_mul, norm_star] using hω

/-- The quadratic form of the resolvent of the companion in an independent direction tends, almost
surely, to a multiple of the companion transform of `MP_y` at every real point above the edge. -/
private lemma ae_forall_tendsto_quadraticForm_companion [∀ n, NeZero (q n)]
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hmean : ∫ z, z ∂ν = 0)
    (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1) (h4 : MemLp id 4 ν) (hy : 0 < y)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y))
    (hv : ∀ j, HasLaw (v j) ν₀ P) (hvind : iIndepFun v P)
    (hvsub : ∀ j, IsSubgaussianVector (v j) K P)
    (hxv : ∀ n, IndepFun (fun ω ↦ Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i, j) ω)
      (fun ω (j : Fin n) ↦ v j ω) P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, (1 + √(y : ℝ)) ^ 2 < t → Tendsto (fun n ↦
      star (direction (fun j ↦ v j ω) n) ⬝ᵥ
        (companion (fun ij ↦ x ij ω) (q n) n - (t : ℂ) • 1)⁻¹ *ᵥ direction (fun j ↦ v j ω) n) atTop
        (𝓝 (((∫ z, ‖z‖ ^ 2 ∂ν₀) * marchenkoPasturCompanion y t : ℝ) : ℂ)) := by
  have hint : Integrable (fun z ↦ ‖z‖ ^ 2) ν₀ := by
    have h := (memLp_two_iff_integrable_sq_norm (hvsub 0).integrable.aestronglyMeasurable).1
      ((hvsub 0).memLp 2)
    rw [← (hv 0).map_eq]
    exact (integrable_map_measure (by fun_prop) (hv 0).aemeasurable).2 h
  -- The law holds simultaneously at the non-real points of a countable dense set `D`.
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℂ
  have hD : ∀ᵐ ω ∂P, ∀ z ∈ D, z.im ≠ 0 → Tendsto (fun n ↦
      star (direction (fun j ↦ v j ω) n) ⬝ᵥ (companion (fun ij ↦ x ij ω) (q n) n - z • 1)⁻¹ *ᵥ
        direction (fun j ↦ v j ω) n - ((∫ z, ‖z‖ ^ 2 ∂ν₀ : ℝ) : ℂ) *
          (companion (fun ij ↦ x ij ω) (q n) n).normalizedResolventTrace z) atTop (𝓝 0) := by
    refine (ae_ball_iff hDc).2 fun z _ ↦ ?_
    by_cases hz : z.im = 0
    · exact .of_forall fun _ h ↦ absurd hz h
    · filter_upwards [ae_tendsto_quadraticForm_sub_mul_normalizedResolventTrace
        (fun ij ↦ (hx ij).aemeasurable) hv hvind hvsub hxv hz] with ω hω _ using hω
  filter_upwards [hD, ae_tendsto_iSup_eigenvalues_companion hx hindep hmean hvar h4 hy hq,
    ae_tendsto_normalizedResolventTrace_companion hx hindep hmean hvar hy hq,
    ae_tendsto_sum_norm_sq_direction hv hvind hint] with ω hωD hedge htrace hnorm t ht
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
  rw [Complex.ofReal_mul, ← marchenkoPasturCompanion_ofReal]
  refine tendsto_star_dotProduct_inv_sub_smul_one_mulVec_of_le_nhds
    (fun n ↦ isHermitian_companion (fun ij ↦ x ij ω) (q n) n) (l' := 𝓝[U ∩ D] (t : ℂ))
    (hnorm.eventually (ge_mem_nhds (lt_add_one _)))
    (fun _ ↦ eventually_forall_lt_of_tendsto_ciSup (hedge _)) ht nhdsWithin_le_nhds
    (eventually_nhdsWithin_of_forall fun z hz ↦ ?_)
    ((hcont.tendsto.const_mul _).mono_left nhdsWithin_le_nhds)
  have h := (hωD z hz.2 (ne_of_gt hz.1)).add
    ((htrace z (ne_of_gt hz.1)).const_mul ((∫ z, ‖z‖ ^ 2 ∂ν₀ : ℝ) : ℂ))
  rw [zero_add] at h
  exact h.congr fun n ↦ sub_add_cancel _ _

/-! ### The isotropic law in the direction of finitely many rows -/

section Rows

variable {r : ℕ}

/-- The `j`-th coordinate of the combination of the conjugates of the rows `0, …, r - 1` of the
array with coefficients `a`. -/
private abbrev rowCombination (x : ℕ × ℕ → Ω → ℂ) (a : Fin r → ℂ) (j : ℕ) (ω : Ω) : ℂ :=
  ∑ i : Fin r, star (x (i, j) ω) * a i

private lemma iIndepFun_rowCombination (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P)
    (a : Fin r → ℂ) : iIndepFun (rowCombination x a) P := by
  have hinj : Function.Injective fun ij : Fin r × ℕ ↦ ((ij.1 : ℕ), ij.2) :=
    Fin.val_injective.prodMap Function.injective_id
  exact (iIndepFun.matrix_col (X := fun ω ↦ Matrix.of fun (i : Fin r) (j : ℕ) ↦ x (i, j) ω)
    (hindep.precomp hinj) fun i j ↦ (hx (i, j)).aemeasurable).comp
      (fun _ (c : Fin r → ℂ) ↦ ∑ i, star (c i) * a i) fun _ ↦ by fun_prop

private lemma hasLaw_rowCombination (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P)
    (a : Fin r → ℂ) (j : ℕ) : HasLaw (rowCombination x a j)
      ((Measure.pi fun _ : Fin r ↦ ν).map fun c ↦ ∑ i, star (c i) * a i) P := by
  have hinj : Function.Injective fun i : Fin r ↦ ((i : ℕ), j) := fun i k h ↦
    Fin.ext (congrArg Prod.fst h)
  exact (hasLaw_map (X := fun c : Fin r → ℂ ↦ ∑ i, star (c i) * a i)
    (Measurable.aemeasurable (by fun_prop))).fun_comp
    ((hindep.precomp hinj).hasLaw_pi fun i ↦ hx (i, j))

private lemma isSubgaussianVector_rowCombination (hindep : iIndepFun x P)
    (hsub : ∀ ij, IsSubgaussianVector (x ij) K P) (a : Fin r → ℂ) (j : ℕ) :
    IsSubgaussianVector (rowCombination x a j) (∑ i, ‖a i‖₊ ^ 2 * K) P := by
  have hinj : Function.Injective fun i : Fin r ↦ ((i : ℕ), j) := fun i k h ↦
    Fin.ext (congrArg Prod.fst h)
  refine isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.2 fun u ↦ ?_
  have h := HasSubgaussianMGF.sum_of_iIndepFun (s := Finset.univ)
    ((hindep.precomp hinj).comp (fun i z ↦ RCLike.re (star (star u * a i) * z))
      fun i ↦ by fun_prop)
    fun i _ ↦ isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.1 (hsub (i, j)) (star u * a i)
  convert h using 1
  · funext ω
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← RCLike.conj_re]
    congr 1
    simp only [map_mul, star_mul, RCLike.star_def, RCLike.conj_conj]
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [nnNorm_mul, nnNorm_star]
    ring

private lemma integral_norm_sq_rowCombination (hx : ∀ ij, HasLaw (x ij) ν P)
    (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ ij, IsSubgaussianVector (x ij) K P) (a : Fin r → ℂ) :
    ∫ z, ‖z‖ ^ 2 ∂((Measure.pi fun _ : Fin r ↦ ν).map fun c ↦ ∑ i, star (c i) * a i) =
      ∑ i, ‖a i‖ ^ 2 := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hinj : Function.Injective fun i : Fin r ↦ ((i : ℕ), 0) := fun i k h ↦
    Fin.ext (congrArg Prod.fst h)
  have hv (i : Fin r) : ∫ ω, ‖x (i, 0) ω‖ ^ 2 ∂P = 1 :=
    ((hx (i, 0)).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)).trans hvar
  rw [← (hasLaw_rowCombination hx hindep a 0).integral_comp (f := fun z ↦ ‖z‖ ^ 2) (by fun_prop)]
  simp only [Function.comp_def]
  rw [integral_norm_sum_sq_of_pairwise_indepFun (s := Finset.univ)
    (X := fun (i : Fin r) ω ↦ star (x (i, 0) ω) * a i)]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [norm_mul, norm_star, mul_pow]
    rw [integral_mul_const, hv, one_mul]
  · exact fun i _ ↦ ((hsub (i, 0)).memLp 2).star.mul_const (a i)
  · intro i _
    rw [integral_mul_const]
    simp only [Complex.star_def, integral_conj, (hsub (i, 0)).integral_eq_zero, map_zero, zero_mul]
  · exact fun i _ k _ hik ↦ ((hindep.precomp hinj).indepFun hik).comp
      (φ := fun z ↦ star z * a i) (ψ := fun z ↦ star z * a k) (by fun_prop) (by fun_prop)

/-- The rows `r, r + 1, …` of the array are independent of the combinations of its first `r`
rows. -/
private lemma indepFun_rowCombination (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P)
    (a : Fin r → ℂ) (s n : ℕ) :
    IndepFun (fun ω ↦ Matrix.of fun (i : Fin s) (j : Fin n) ↦ x (i + r, j) ω)
      (fun ω (j : Fin n) ↦ rowCombination x a j ω) P := by
  have h := hindep.indepFun_set₀ (I := {ij | r ≤ ij.1}) (J := {ij | ij.1 < r})
    (Set.disjoint_left.2 fun ij h₁ h₂ ↦ (Set.mem_ofPred.1 h₁).not_gt h₂)
    fun ij ↦ (hx ij).aemeasurable
  refine h.comp (φ := fun z ↦ Matrix.of fun (i : Fin s) (j : Fin n) ↦
    z ⟨(i + r, j), Nat.le_add_left r i⟩)
    (ψ := fun z (j : Fin n) ↦ ∑ i : Fin r, star (z ⟨(i, j), i.isLt⟩) * a i) ?_ (by fun_prop)
  exact Measurable.of_eval_matrix _ fun i j ↦ by simp only [of_apply]; fun_prop

/-- **The isotropic law for the companion in the direction of finitely many independent rows.** Let
the entries of an array indexed by `ℕ × ℕ` be independent sub-Gaussian complex variables with a
common law of unit second absolute moment. Let `q(n) ≥ 1` with `q(n) / n → y > 0`, let `Xₙ` be the
`q(n) × n` matrix of the first `n` entries of the rows `r, …, r + q(n) - 1`, and let `Uₙ` be the
`n × r` matrix whose columns are the conjugates of the first `n` entries of the rows `0, …, r - 1`,
divided by `√n`. Then almost surely `Uₙᴴ (Xₙᴴ Xₙ / n - t)⁻¹ Uₙ` tends to `m(t) • 1` at every real
`t > (1 + √y)²`, where `m` is the companion transform of `MP_y`. -/
theorem ae_forall_tendsto_conjTranspose_mul_inv_companion_sub_smul_one_mul [∀ n, NeZero (q n)]
    (hx : ∀ ij, HasLaw (x ij) ν P) (hindep : iIndepFun x P) (hvar : ∫ z, ‖z‖ ^ 2 ∂ν = 1)
    (hsub : ∀ ij, IsSubgaussianVector (x ij) K P) (hy : 0 < y)
    (hq : Tendsto (fun n ↦ (q n : ℝ) / n) atTop (𝓝 y)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, (1 + √(y : ℝ)) ^ 2 < t → Tendsto (fun n ↦
      (Matrix.of fun (j : Fin n) (i : Fin r) ↦ (((√n)⁻¹ : ℝ) : ℂ) * star (x (i, j) ω))ᴴ *
        ((1 / (Fintype.card (Fin n) : ℝ)) •
          ((Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i + r, j) ω)ᴴ *
            Matrix.of fun (i : Fin (q n)) (j : Fin n) ↦ x (i + r, j) ω) - (t : ℂ) • 1)⁻¹ *
          Matrix.of fun (j : Fin n) (i : Fin r) ↦ (((√n)⁻¹ : ℝ) : ℂ) * star (x (i, j) ω)) atTop
        (𝓝 (((marchenkoPasturCompanion y t : ℝ) : ℂ) • 1)) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hmean : ∫ z, z ∂ν = 0 := (hx (0, 0)).integral_eq.symm.trans (hsub (0, 0)).integral_eq_zero
  have h4 : MemLp id 4 ν := by
    rw [← (hx (0, 0)).map_eq,
      memLp_map_measure_iff aestronglyMeasurable_id (hx (0, 0)).aemeasurable]
    exact (hsub (0, 0)).memLp 4
  have hinj : Function.Injective fun ij : ℕ × ℕ ↦ (ij.1 + r, ij.2) :=
    (add_left_injective r).prodMap Function.injective_id
  let a (i j : Fin r) (c : ℂ) : Fin r → ℂ := Pi.single i 1 + c • Pi.single j 1
  have hdir := ae_all_iff.2 fun i ↦ ae_all_iff.2 fun j ↦
    (ae_ball_iff (Set.toFinite ({0, 1, Complex.I} : Set ℂ)).countable).2 fun c _ ↦
      ae_forall_tendsto_quadraticForm_companion (x := fun ij ↦ x (ij.1 + r, ij.2)) (fun ij ↦ hx _)
        (hindep.precomp hinj) hmean hvar h4 hy hq (hasLaw_rowCombination hx hindep (a i j c))
        (iIndepFun_rowCombination hx hindep _) (isSubgaussianVector_rowCombination hindep hsub _)
        fun n ↦ indepFun_rowCombination hx hindep (a i j c) (q n) n
  filter_upwards [hdir] with ω hω t ht
  refine tendsto_of_forall_tendsto_star_dotProduct_mulVec fun i j c hc ↦ ?_
  have h := hω i j c hc t ht
  have hd (n : ℕ) : direction (fun k ↦ rowCombination x (a i j c) k ω) n =
      (Matrix.of fun (j : Fin n) (i : Fin r) ↦ (((√n)⁻¹ : ℝ) : ℂ) * star (x (i, j) ω)) *ᵥ
        a i j c := by
    funext k
    simp only [direction, mulVec, dotProduct, of_apply, Finset.mul_sum, mul_assoc]
  have ha : ((∑ k, ‖a i j c k‖ ^ 2 : ℝ) : ℂ) = star (a i j c) ⬝ᵥ a i j c := by
    simp only [dotProduct, Complex.ofReal_sum, Pi.star_apply, RCLike.star_def, RCLike.conj_mul,
      Complex.ofReal_pow, Complex.coe_algebraMap]
  rw [integral_norm_sq_rowCombination hx hindep hvar hsub, Complex.ofReal_mul, ha, mul_comm] at h
  rw [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  refine h.congr fun n ↦ ?_
  rw [hd, Matrix.star_dotProduct_conjTranspose_mul_mul_mulVec]

end Rows

end TauCeti.Probability
