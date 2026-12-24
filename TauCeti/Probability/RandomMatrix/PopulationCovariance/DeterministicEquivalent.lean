/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Resolvent.PopulationCovariance
public import TauCeti.Probability.Distributions.MarchenkoPastur.Generalized
public import TauCeti.Probability.Moments.HansonWright
import TauCeti.Analysis.Matrix.SpectralMeasure.TraceMoments
import TauCeti.Probability.Moments.BoundedApproximation
import TauCeti.Probability.RandomMatrix.Frobenius
import TauCeti.Probability.RandomMatrix.PopulationCovariance.Concentration

/-!
# Deterministic equivalents of sample covariance resolvents

Let `Xₙ` be `p(n) × n` matrices with independent entries of mean zero and unit second moment, with
`p(n) / n → y > 0`, let `Aₙ` be deterministic matrices of bounded norm, and suppose that the
spectral measures of the population covariances `Tₙ = Aₙ Aₙᴴ` tend to a probability measure `ν`. For
`Im z > 0` let `s` be the solution of Silverstein's equation for `ν`, `y` and `z`. The resolvent
`Rₙ` at `z` of the sample covariance of `Aₙ Xₙ` has the deterministic equivalent
`Qₙ = (-z • (1 + s • Tₙ))⁻¹`: almost surely `p(n)⁻¹ tr (Bₙ (Rₙ - Qₙ)) → 0` for all deterministic
matrices `Bₙ` of bounded norm. The matrices `Tₙ` may be singular, and `ν` is arbitrary.

By `Matrix.norm_trace_mul_inv_sampleCovariance_sub_covarianceEquivalent_le`, the difference is
controlled by column errors with test matrices `Qₙ(w)` for deterministic parameters `w`, which
vanish almost surely for all `w` in a countable dense set. By compactness this suffices for the
random parameter given by the companion transform of the data itself, which therefore solves
Silverstein's equation up to a vanishing error, and stability of the equation shows that it tends to
`s`. This gives the statement for directionally sub-Gaussian entries, and approximation of the
entries by bounded ones gives it for all i.i.d. entries of finite variance.

## Main results

* `TauCeti.Probability.ae_tendsto_normalizedTrace_mul_sub_covarianceEquivalent_of_hasSubgaussianMGF`
  is the deterministic equivalent for directionally sub-Gaussian entries with any coupling of the
  matrices of different sizes.
* `TauCeti.Probability.ae_tendsto_normalizedTrace_mul_sub_covarianceEquivalent`: the deterministic
  equivalent for the corners of an i.i.d. array of finite variance.

## References

* Z. D. Bai, *Methodologies in spectral analysis of large dimensional random matrices, a review*,
  Statistica Sinica 9 (1999), 611–677, §3.1.
* Z. D. Bai, J. W. Silverstein, *Spectral Analysis of Large Dimensional Random Matrices*, 2nd ed.,
  Springer, 2010, Chapter 4.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory
open scoped NNReal Topology

namespace TauCeti.Probability

variable {p : ℕ → ℕ} {y : ℝ≥0} {z s : ℂ} {ν : ProbabilityMeasure ℝ}

section Frobenius

open scoped Matrix.Norms.Frobenius

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The sums of squares of the entries of the `p(n) × n` corners of an i.i.d. array are almost
surely eventually at most `c σ p(n) n`, where `σ` is any number above the second moment of an entry
and `c` only depends on the limiting dimension ratio. -/
private lemma ae_eventually_sum_sum_norm_sq_le {x : ℕ × ℕ → Ω → ℂ} (h2 : MemLp (x (0, 0)) 2 P)
    (hind : Pairwise fun ij kl ↦ IndepFun (x ij) (x kl) P)
    (hid : ∀ ij, IdentDistrib (x ij) (x (0, 0)) P P)
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) {σ : ℝ}
    (hσ : ∫ ω, ‖x (0, 0) ω‖ ^ 2 ∂P < σ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∑ i : Fin (p n), ∑ j : Fin n, ‖x (i, j) ω‖ ^ 2 ≤
      (y + 1 + ((y : ℝ)⁻¹ + 1)) * σ * (p n * n) := by
  have hσ0 : 0 ≤ σ := (integral_nonneg fun ω ↦ sq_nonneg _).trans hσ.le
  have hpi := hp.inv₀ (by exact_mod_cast hy)
  filter_upwards [ae_tendsto_frobenius_norm_sq_div_sq h2 hind hid] with ω hω
  -- Compare the `p(n) × n` corner with the square corner of size `max p(n) n`.
  have hN : Tendsto (fun n ↦ max (p n) n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_max_right _ _) tendsto_id
  filter_upwards [(hω.comp hN).eventually_lt_const hσ, hp.eventually_lt_const (lt_add_one (y : ℝ)),
    hpi.eventually_lt_const (lt_add_one ((y : ℝ)⁻¹)),
    hp.eventually_const_lt (by positivity : (0 : ℝ) < y),
    eventually_gt_atTop 0] with n h₁ h₂ h₃ h₄ hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp0 : (0 : ℝ) < p n := (div_pos_iff_of_pos_right hn').1 h₄
  have hNpos : (0 : ℝ) < (max (p n) n : ℕ) := by exact_mod_cast lt_max_of_lt_right hn
  have hsum : ∑ i : Fin (p n), ∑ j : Fin n, ‖x (i, j) ω‖ ^ 2 ≤
      ‖Matrix.of fun i j : Fin (max (p n) n) ↦ x (i, j) ω‖ ^ 2 := by
    have h := frobenius_norm_submatrix_le (Matrix.of fun i j : Fin (max (p n) n) ↦ x (i, j) ω)
      (Fin.castLE_injective (le_max_left (p n) n)) (Fin.castLE_injective (le_max_right (p n) n))
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) h 2)
    rw [frobenius_norm_sq_eq_sum_norm_sq]
    rfl
  have hle : ((max (p n) n : ℕ) : ℝ) ^ 2 ≤ (y + 1 + ((y : ℝ)⁻¹ + 1)) * (p n * n) := by
    have h₂' := (div_lt_iff₀ hn').1 h₂
    rw [inv_div, div_lt_iff₀ hp0] at h₃
    have h₅ : (0 : ℝ) ≤ (y : ℝ)⁻¹ := by positivity
    rcases le_total (p n) n with h | h
    · rw [max_eq_right h]
      nlinarith [mul_pos hp0 hn', mul_nonneg y.coe_nonneg (mul_pos hp0 hn').le,
        mul_lt_mul_of_pos_right h₃ hn']
    · rw [max_eq_left h]
      nlinarith [mul_pos hp0 hn', mul_nonneg h₅ (mul_pos hp0 hn').le,
        mul_lt_mul_of_pos_right h₂' hp0]
  simp only [Function.comp_apply] at h₁
  rw [div_lt_iff₀ (pow_pos hNpos 2)] at h₁
  calc _ ≤ σ * ((max (p n) n : ℕ) : ℝ) ^ 2 := hsum.trans h₁.le
    _ ≤ σ * ((y + 1 + ((y : ℝ)⁻¹ + 1)) * (p n * n)) := mul_le_mul_of_nonneg_left hle hσ0
    _ = _ := by ring

end Frobenius

open scoped ComplexOrder Matrix.Norms.L2Operator

section Deterministic

variable {T B : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℂ}
  {Y : (n : ℕ) → Matrix (Fin (p n)) (Fin n) ℂ} {a b : ℝ}

/-- Along a filter on which the companion transforms tend to `s∞`, the averages
`n⁻¹ tr (Bₙ (Rₙ - Qₙ(sₙ)))` tend to zero if `sₙ → s∞` and the column errors vanish for a set `D` of
parameters whose closure contains `s∞`. -/
private lemma tendsto_trace_mul_sub_covarianceEquivalent {l : Filter ℕ} (hl : l ≤ atTop)
    (hz : 0 < z.im) (hT : ∀ n, (T n).PosSemidef) (hTa : ∀ᶠ n in atTop, ‖T n‖ ≤ a)
    (hB : ∀ᶠ n in atTop, ‖B n‖ ≤ b) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y))
    {D : Set ℂ} (hDz : ∀ w ∈ D, 0 ≤ (z * w).im) (hsD : s ∈ closure D)
    (herr : ∀ w ∈ D, Tendsto (fun n ↦ ‖populationCovarianceColumnError (T n) (Y n)
      (B n * covarianceEquivalent (T n) w z) z‖) atTop (𝓝 0))
    {ss : ℕ → ℂ} (hssz : ∀ n, 0 ≤ (z * ss n).im) (hss : Tendsto ss l (𝓝 s))
    (hcomp : Tendsto (fun n ↦ companionTransform (Y n) z) l (𝓝 s)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ‖(B n * ((sampleCovariance (Y n) - z • 1)⁻¹ -
      covarianceEquivalent (T n) (ss n) z)).trace‖) l (𝓝 0) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hTa.exists.choose_spec
  have hb : 0 ≤ b := (norm_nonneg _).trans hB.exists.choose_spec
  set c := ‖z‖ * a * b * z.im⁻¹ ^ 2
  have hc : 0 ≤ c := by positivity
  -- For fixed `w ∈ D` the averages have limit superior at most `2 y c |s - w|`.
  have hbound (w : ℂ) (hw : w ∈ D) : ∀ᶠ n : ℕ in l, (n : ℝ)⁻¹ * ‖(B n *
      ((sampleCovariance (Y n) - z • 1)⁻¹ - covarianceEquivalent (T n) (ss n) z)).trace‖ ≤
        ‖z‖ / z.im * (‖populationCovarianceColumnError (T n) (Y n)
          (B n * covarianceEquivalent (T n) w z) z‖ + (n : ℝ)⁻¹ * (a * b * z.im⁻¹ ^ 2)) +
        p n / n * c * (‖companionTransform (Y n) z - w‖ + ‖w - ss n‖) := by
    filter_upwards [hl hTa, hl hB, hl (eventually_gt_atTop 0)] with n h₁ h₂ hn
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn
    have h := norm_trace_mul_inv_sampleCovariance_sub_covarianceEquivalent_le (Y n) (B n) (hT n) hz
      (hssz n) (hDz w hw) fun k ↦ norm_le_pi_norm (populationCovarianceColumnError (T n) (Y n)
        (B n * covarianceEquivalent (T n) w z) z) k
    simp only [Fintype.card_fin] at h
    have hcn : ‖z‖ * ‖T n‖ * ‖B n‖ * z.im⁻¹ ^ 2 ≤ c := by
      simp only [c]
      gcongr
    refine h.trans ?_
    gcongr
  have hlim (w : ℂ) (hw : w ∈ D) := ((((herr w hw).mono_left hl).add
    (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl).mul_const
      (a * b * z.im⁻¹ ^ 2))).const_mul (‖z‖ / z.im)).add
        (((hp.mono_left hl).mul_const c).mul
          ((hcomp.sub_const w).norm.add (hss.const_sub w).norm))
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- Choose `w ∈ D` close enough to `s`.
  have hy : (0 : ℝ) < 2 * (y * c) + 1 := by positivity
  obtain ⟨w, hw, hsw⟩ := Metric.mem_closure_iff.1 hsD (ε / (2 * (y * c) + 1)) (by positivity)
  have hlt : ‖z‖ / z.im * (0 + 0 * (a * b * z.im⁻¹ ^ 2)) + y * c * (‖s - w‖ + ‖w - s‖) < ε := by
    rw [norm_sub_rev w s, ← dist_eq_norm]
    rw [lt_div_iff₀ hy] at hsw
    nlinarith [dist_nonneg (x := s) (y := w), mul_nonneg y.coe_nonneg hc]
  filter_upwards [hbound w hw, (hlim w hw).eventually_lt_const hlt] with n h₁ h₂
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
  exact h₁.trans_lt h₂

/-- For the companion transform `s_Y` of `Y` itself, the error of `s_Y` in Silverstein's equation
for the empirical spectral measure of `T` is `z n⁻¹ tr (R - Q(s_Y))`. -/
private lemma silverstein_error_eq {m n : ℕ} [NeZero m] (hn : n ≠ 0)
    {T : Matrix (Fin m) (Fin m) ℂ} (hT : T.PosSemidef) (Y : Matrix (Fin m) (Fin n) ℂ)
    (hz : 0 < z.im) :
    (((m : ℝ≥0) / n : ℝ≥0) : ℂ) * ∫ t, (1 + (t : ℂ) * companionTransform Y z)⁻¹
        ∂(T.spectralMeasure hT.isHermitian : Measure ℝ) -
        (((m : ℝ≥0) / n : ℝ≥0) - 1 - z * companionTransform Y z) =
      z * ((n : ℂ)⁻¹ * (1 * ((sampleCovariance Y - z • 1)⁻¹ -
        covarianceEquivalent T (companionTransform Y z) z)).trace) := by
  have hz0 : z ≠ 0 := fun h ↦ by simp [h] at hz
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h := normalizedTrace_covarianceEquivalent hT hz (im_mul_companionTransform_nonneg Y hz)
  have hs := companionTransform_def Y z
  simp only [Fintype.card_fin] at h hs
  rw [one_mul, trace_sub]
  set I := ∫ t, (1 + (t : ℂ) * companionTransform Y z)⁻¹
    ∂(T.spectralMeasure hT.isHermitian : Measure ℝ)
  set q := (covarianceEquivalent T (companionTransform Y z) z).trace
  set r := (sampleCovariance Y - z • 1)⁻¹.trace
  have hI : I = -z * ((m : ℂ)⁻¹ * q) := by
    rw [h]
    field_simp
  rw [hI, hs]
  push_cast
  field_simp
  ring

/-- **Convergence of the companion transforms.** Let `Tₙ` be positive semidefinite of bounded norm
with spectral measures tending to `ν`, let `p(n) / n → y`, and suppose that the column errors of
`Yₙ` vanish for the test matrices `Qₙ(w)`, for `w` in a dense subset `D` of the region `0 ≤ Im w`,
`0 ≤ Im (z w)`. Then the companion transforms of `Yₙ` tend to the solution of Silverstein's
equation. -/
private lemma tendsto_companionTransform [∀ n, NeZero (p n)] (hz : 0 < z.im)
    (hT : ∀ n, (T n).PosSemidef) (hTa : ∀ᶠ n in atTop, ‖T n‖ ≤ a)
    (hν : Tendsto (fun n ↦ (T n).spectralMeasure (hT n).isHermitian) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y))
    (hs : IsSilversteinSolution (ν : Measure ℝ) y z s)
    {D : Set ℂ} (hDz : D ⊆ {w | 0 ≤ w.im ∧ 0 ≤ (z * w).im})
    (hD : {w | 0 ≤ w.im ∧ 0 ≤ (z * w).im} ⊆ closure D)
    (herr : ∀ w ∈ D, Tendsto (fun n ↦ ‖populationCovarianceColumnError (T n) (Y n)
      (covarianceEquivalent (T n) w z) z‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ companionTransform (Y n) z) atTop (𝓝 s) := by
  have hzs n := im_mul_companionTransform_nonneg (Y n) hz
  have hys : Tendsto (fun n ↦ (p n : ℝ≥0) / n) atTop (𝓝 y) := by
    rw [← NNReal.tendsto_coe]
    simpa using hp
  refine hs.tendsto_of_tendsto_zero hz hν hys (.of_forall fun n ↦ (hT n).ae_mem_Ici_spectralMeasure)
    (.of_forall fun n ↦ im_companionTransform_nonneg (Y n) hz) (.of_forall hzs) ?_
  have hgoal : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ‖(1 * ((sampleCovariance (Y n) - z • 1)⁻¹ -
      covarianceEquivalent (T n) (companionTransform (Y n) z) z)).trace‖) atTop (𝓝 0) := by
    -- Along every ultrafilter the bounded sequence `companionTransform (Y n) z` converges.
    refine tendsto_iff_ultrafilter _ _ _ |>.2 fun U hU ↦ ?_
    obtain ⟨w, -, hw⟩ := (isCompact_closedBall (0 : ℂ) |z.im|⁻¹).ultrafilter_le_nhds
      (U.map fun n : ℕ ↦ companionTransform (Y n) z)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun n ↦ by
        simpa using norm_companionTransform_le (Y n) hz.ne')))
    have hw : Tendsto (fun n : ℕ ↦ companionTransform (Y n) z) U (𝓝 w) := hw
    have hwD : w ∈ closure D := hD
      ⟨ge_of_tendsto' ((Complex.continuous_im.tendsto w).comp hw) fun n ↦
        im_companionTransform_nonneg (Y n) hz,
      ge_of_tendsto' (((Complex.continuous_im.comp (continuous_const_mul z)).tendsto w).comp hw)
        hzs⟩
    exact tendsto_trace_mul_sub_covarianceEquivalent (b := 1) hU hz hT hTa
      (.of_forall fun n ↦ l2_opNorm_one_le) hp (fun v hv ↦ (hDz hv).2) hwD
      (by simpa only [one_mul] using herr) hzs hw hw
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hgoal.const_mul ‖z‖)
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [silverstein_error_eq hn.ne' (hT n) (Y n) hz, norm_mul, norm_mul, norm_inv,
    Complex.norm_natCast]

end Deterministic

section SubGaussian

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [∀ n, NeZero (p n)]
  {A B : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℂ} {a b : ℝ}

/-- **Deterministic equivalent for sub-Gaussian data.** Let `Xₙ` be `p(n) × n` matrices, each with
independent entries of unit second moment which are directionally sub-Gaussian with a common proxy,
and let `Aₙ`, `Bₙ` be deterministic matrices of bounded norm. Suppose that `p(n) / n → y > 0` and
that the spectral measures of the population covariances `Tₙ = Aₙ Aₙᴴ` tend to `ν`. For `Im z > 0`
let `s` be the solution of Silverstein's equation for `ν`, `y` and `z`. Then almost surely
`p⁻¹ tr (Bₙ (Rₙ - (-z • (1 + s • Tₙ))⁻¹)) → 0`, where `Rₙ` is the resolvent at `z` of the sample
covariance of `Aₙ Xₙ`. The matrices of different sizes may have any coupling. -/
theorem ae_tendsto_normalizedTrace_mul_sub_covarianceEquivalent_of_hasSubgaussianMGF
    {X : (n : ℕ) → Ω → Matrix (Fin (p n)) (Fin n) ℂ} {K : ℝ≥0}
    (hind : ∀ n, iIndepFun (fun ij : Fin (p n) × Fin n ↦ fun ω ↦ X n ω ij.1 ij.2) P)
    (hX : ∀ n i j (u : ℂ), HasSubgaussianMGF (fun ω ↦ (star u * X n ω i j).re) (‖u‖₊ ^ 2 * K) P)
    (hunit : ∀ n i j, ∫ ω, ‖X n ω i j‖ ^ 2 ∂P = 1) (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ a)
    (hB : ∀ᶠ n in atTop, ‖B n‖ ≤ b) (hν : Tendsto (fun n ↦ (A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) (hz : 0 < z.im)
    (hs : IsSilversteinSolution (ν : Measure ℝ) y z s) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (p n : ℂ)⁻¹ * (B n * ((sampleCovariance (A n * X n ω) - z • 1)⁻¹ -
      covarianceEquivalent (A n * (A n)ᴴ) s z)).trace) atTop (𝓝 0) := by
  have hT n : (A n * (A n)ᴴ).PosSemidef := posSemidef_self_mul_conjTranspose _
  have hTa : ∀ᶠ n in atTop, ‖A n * (A n)ᴴ‖ ≤ a * a := hA.mono fun n hn ↦ by
    rw [l2_opNorm_mul_conjTranspose_self]
    exact mul_self_le_mul_self (norm_nonneg _) hn
  have hdim : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (y + 1) * n := by
    filter_upwards [hp.eventually_lt_const (lt_add_one (y : ℝ)), eventually_gt_atTop 0]
      with n hn hn0
    exact ((div_lt_iff₀ (by exact_mod_cast hn0)).1 hn).le
  have hsz : 0 ≤ (z * s).im :=
    hs.im_mul_nonneg (ae_nonneg_of_tendsto_spectralMeasure (.of_forall hT) hν)
  -- The column errors vanish for the parameters in a countable dense set `D`, and for `Bₙ Qₙ(s)`.
  obtain ⟨D, hDz, hDc, hD⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
    {w : ℂ | 0 ≤ w.im ∧ 0 ≤ (z * w).im}).exists_countable_dense_subset
  have herr {w : ℂ} (hw : 0 ≤ (z * w).im) {C : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℂ} {c : ℝ}
      (hC : ∀ᶠ n in atTop, ‖C n‖ ≤ c) := ae_tendsto_norm_populationCovarianceColumnError hind hX
    hunit (C := fun n ↦ C n * covarianceEquivalent (A n * (A n)ᴴ) w z) (c := c * z.im⁻¹) hA
    (hC.mono fun n hn ↦ (norm_mul_le _ _).trans (mul_le_mul hn
      (norm_covarianceEquivalent_le (hT n) hz hw) (norm_nonneg _) ((norm_nonneg _).trans hn)))
    hdim hz.ne'
  filter_upwards [(ae_ball_iff hDc).2 fun w hw ↦ herr (hDz hw).2 (C := fun _ ↦ 1) (c := 1)
    (.of_forall fun n ↦ l2_opNorm_one_le), herr hsz hB] with ω hω hωB
  have hcomp := tendsto_companionTransform hz hT hTa hν hp hs hDz hD
    (by simpa only [one_mul] using hω)
  have h := tendsto_trace_mul_sub_covarianceEquivalent (D := {s}) le_rfl hz hT hTa hB hp
    (by simpa using hsz) (subset_closure rfl) (by simpa using hωB) (fun _ ↦ hsz)
    tendsto_const_nhds hcomp
  have h' := (hp.inv₀ (by exact_mod_cast hy)).mul h
  rw [mul_zero] at h'
  refine squeeze_zero_norm' ?_ h'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_div, ← mul_assoc, div_mul_eq_mul_div,
    mul_inv_cancel₀ hn', one_div]

end SubGaussian

section FiniteVariance

/-- Changing the data `X` into `X'` changes the normalized traces `m⁻¹ tr (B R)` of the resolvents
for `A X` by at most a constant times the root mean square of the entries of `X - X'`. -/
private lemma norm_normalizedTrace_mul_sub_le {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    {A B : Matrix (Fin m) (Fin m) ℂ} (X X' : Matrix (Fin m) (Fin n) ℂ) {a b c : ℝ} (hA : ‖A‖ ≤ a)
    (hB : ‖B‖ ≤ b) (hz : z.im ≠ 0) (hc : ∑ i, ∑ j, ‖X i j - X' i j‖ ^ 2 ≤ c * (m * n)) :
    ‖(m : ℂ)⁻¹ * (B * ((sampleCovariance (A * X) - z • 1)⁻¹ -
      (sampleCovariance (A * X') - z • 1)⁻¹)).trace‖ ≤
        2 * √((1 + ‖z‖ * |z.im|⁻¹) * |z.im|⁻¹) * |z.im|⁻¹ * b * a * √c := by
  have hm' : (0 : ℝ) < m := by positivity
  have hn' : (0 : ℝ) < n := by positivity
  have ha : 0 ≤ a := (norm_nonneg A).trans hA
  have hb : 0 ≤ b := (norm_nonneg B).trans hB
  have hsum : √(∑ i, ∑ j, ‖(A * X) i j - (A * X') i j‖ ^ 2) ≤ a * (√c * (√m * √n)) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h := sum_sum_norm_sq_mul_le A (X - X')
    simp only [Matrix.mul_sub, Matrix.sub_apply] at h
    have hc0 : 0 ≤ c := nonneg_of_mul_nonneg_left
      ((Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _).trans hc)
      (mul_pos hm' hn')
    calc _ ≤ ‖A‖ ^ 2 * (c * (m * n)) := h.trans (by gcongr)
      _ ≤ a ^ 2 * (c * (m * n)) := by gcongr
      _ = _ := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hc0, Real.sq_sqrt hm'.le, Real.sq_sqrt hn'.le]
  have h := norm_trace_mul_inv_sampleCovariance_sub_inv_sampleCovariance_le (A * X) (A * X') B hz
  simp only [Fintype.card_fin] at h
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hm']
  have hB' : 2 * √((1 + ‖z‖ * |z.im|⁻¹) * |z.im|⁻¹) * |z.im|⁻¹ * ‖B‖ * √(m / n : ℝ) ≤
      2 * √((1 + ‖z‖ * |z.im|⁻¹) * |z.im|⁻¹) * |z.im|⁻¹ * b * √(m / n : ℝ) := by gcongr
  refine h.trans ((mul_le_mul hB' hsum (Real.sqrt_nonneg _) (by positivity)).trans_eq ?_)
  rw [Real.sqrt_div hm'.le]
  have hsn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn').ne'
  field_simp
  rw [Real.sq_sqrt hm'.le]
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [∀ n, NeZero (p n)]
  {A B : (n : ℕ) → Matrix (Fin (p n)) (Fin (p n)) ℂ} {a b : ℝ} {x : ℕ × ℕ → Ω → ℂ} {μ : Measure ℂ}

omit [∀ n, NeZero (p n)] in
/-- Replacing the entries `x` of an i.i.d. array by `f(x)` changes the `p(n) × n` corners by a
matrix whose sum of squared entries is eventually at most `c δ p(n) n`, if the mean square of
`x - f(x)` is less than `δ`. -/
private lemma ae_eventually_sum_sum_norm_sq_sub_le (hx : ∀ ij, HasLaw (x ij) μ P)
    (hindep : iIndepFun x P) (h2 : MemLp (id : ℂ → ℂ) 2 μ) {f : ℂ → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ w, ‖f w‖ ≤ C) (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) {δ : ℝ}
    (hδ : ∫ w, ‖w - f w‖ ^ 2 ∂μ < δ) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ∑ i : Fin (p n), ∑ l : Fin n, ‖x (i, l) ω - f (x (i, l) ω)‖ ^ 2 ≤
      (y + 1 + ((y : ℝ)⁻¹ + 1)) * δ * (p n * n) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hx (0, 0)).isProbabilityMeasure_iff.1 ‹_›
  have hfm : Measurable fun w ↦ w - f w := measurable_id.sub hf
  refine ae_eventually_sum_sum_norm_sq_le (x := fun il ω ↦ x il ω - f (x il ω)) ?_
    (fun il il' h ↦ (hindep.indepFun h).comp hfm hfm)
    (fun il ↦ ((hx il).identDistrib (hx (0, 0))).comp hfm) hp hy ?_
  · exact (hx (0, 0)).memLp_comp (h2.sub (.of_bound hf.aestronglyMeasurable C (.of_forall hC)))
  · exact ((hx (0, 0)).integral_comp (f := fun w ↦ ‖w - f w‖ ^ 2)
      (hfm.norm.pow_const 2).aestronglyMeasurable).trans_lt hδ

/-- The deterministic equivalent for the array `f(x)`, where `f` is bounded, `f(x)` is centered and
has unit second moment. -/
private lemma ae_tendsto_normalizedTrace_mul_sub_covarianceEquivalent_of_bounded_comp
    (hx : ∀ ij, HasLaw (x ij) μ P) (hindep : iIndepFun x P) {f : ℂ → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ w, ‖f w‖ ≤ C) (hmean : ∫ w, f w ∂μ = 0) (hvar : ∫ w, ‖f w‖ ^ 2 ∂μ = 1)
    (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ a) (hB : ∀ᶠ n in atTop, ‖B n‖ ≤ b)
    (hν : Tendsto (fun n ↦ (A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) (hz : 0 < z.im)
    (hs : IsSilversteinSolution (ν : Measure ℝ) y z s) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (p n : ℂ)⁻¹ * (B n * ((sampleCovariance (A n *
      Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ f (x (i, j) ω)) - z • 1)⁻¹ -
        covarianceEquivalent (A n * (A n)ᴴ) s z)).trace) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  exact ae_tendsto_normalizedTrace_mul_sub_covarianceEquivalent_of_hasSubgaussianMGF
    (X := fun n ω ↦ Matrix.of fun (i : Fin (p n)) (l : Fin n) ↦ f (x (i, l) ω))
    (K := C.toNNReal ^ 2)
    (fun n ↦ (hindep.comp (fun _ ↦ f) fun _ ↦ hf).precomp
      (Fin.val_injective.prodMap Fin.val_injective))
    (fun n i l ↦ hasSubgaussianMGF_re_star_mul_of_norm_le (hf.comp_aemeasurable (hx _).aemeasurable)
      (.of_forall fun ω ↦ (hC _).trans (Real.le_coe_toNNReal C))
      (((hx _).integral_comp hf.aestronglyMeasurable).trans hmean))
    (fun n i l ↦ ((hx _).integral_comp (f := fun w ↦ ‖f w‖ ^ 2)
      (hf.norm.pow_const 2).aestronglyMeasurable).trans hvar) hA hB hν hp hy hz hs

/-- **Deterministic equivalent for entries of finite variance.** Let `x` be an array, indexed by
`ℕ × ℕ`, of independent complex entries with common law of mean zero and unit second absolute
moment, let `Xₙ` be its top-left `p(n) × n` corner, and let `Aₙ`, `Bₙ` be deterministic matrices of
bounded norm. Suppose that `p(n) / n → y > 0` and that the spectral measures of the population
covariances `Tₙ = Aₙ Aₙᴴ` tend to `ν`. For `Im z > 0` let `s` be the solution of Silverstein's
equation for `ν`, `y` and `z`. Then almost surely `p⁻¹ tr (Bₙ (Rₙ - (-z • (1 + s • Tₙ))⁻¹)) → 0`,
where `Rₙ` is the resolvent at `z` of the sample covariance of `Aₙ Xₙ`. The entries need no
regularity beyond the second moment; real entries are the case where the common law is carried by
the real line. -/
theorem ae_tendsto_normalizedTrace_mul_sub_covarianceEquivalent
    (hx : ∀ ij, HasLaw (x ij) μ P) (hindep : iIndepFun x P) (hmean : ∫ w, w ∂μ = 0)
    (hvar : ∫ w, ‖w‖ ^ 2 ∂μ = 1) (hA : ∀ᶠ n in atTop, ‖A n‖ ≤ a) (hB : ∀ᶠ n in atTop, ‖B n‖ ≤ b)
    (hν : Tendsto (fun n ↦ (A n * (A n)ᴴ).spectralMeasure
      (isHermitian_mul_conjTranspose_self _)) atTop (𝓝 ν))
    (hp : Tendsto (fun n ↦ (p n : ℝ) / n) atTop (𝓝 y)) (hy : y ≠ 0) (hz : 0 < z.im)
    (hs : IsSilversteinSolution (ν : Measure ℝ) y z s) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ (p n : ℂ)⁻¹ * (B n * ((sampleCovariance (A n *
      Matrix.of fun (i : Fin (p n)) (j : Fin n) ↦ x (i, j) ω) - z • 1)⁻¹ -
        covarianceEquivalent (A n * (A n)ᴴ) s z)).trace) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have : IsProbabilityMeasure μ := (hx (0, 0)).isProbabilityMeasure_iff.1 ‹_›
  have h2 : MemLp (id : ℂ → ℂ) 2 μ := (memLp_two_iff_integrable_sq_norm
    measurable_id.aestronglyMeasurable).2 (integrable_of_integral_eq_one hvar)
  obtain ⟨f, hf, herr⟩ := exists_bounded_centered_unitSecondMoment_approx h2 hmean hvar
  -- Choose approximations with mean square error less than `1 / (j + 1)`.
  have hk (j : ℕ) : ∃ k, ∫ w, ‖w - f k w‖ ^ 2 ∂μ < (j + 1 : ℝ)⁻¹ :=
    (herr.eventually_lt_const (by positivity)).exists
  choose k hk using hk
  choose C hC using fun j ↦ (hf (k j)).2.1
  have hsub (j : ℕ) := ae_eventually_sum_sum_norm_sq_sub_le hx hindep h2 (hf (k j)).1 (hC j) hp hy
    (hk j)
  have hbdd (j : ℕ) := ae_tendsto_normalizedTrace_mul_sub_covarianceEquivalent_of_bounded_comp hx
    hindep (hf (k j)).1 (hC j) (hf (k j)).2.2.1 (hf (k j)).2.2.2 hA hB hν hp hy hz hs
  filter_upwards [ae_all_iff.2 hsub, ae_all_iff.2 hbdd] with ω h₁ h₂
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- The error of the `j`-th approximation is at most `L √(c / (j + 1))`.
  set L := 2 * √((1 + ‖z‖ * |z.im|⁻¹) * |z.im|⁻¹) * |z.im|⁻¹ * b * a
  have hlim : Tendsto (fun j : ℕ ↦ L * √((y + 1 + ((y : ℝ)⁻¹ + 1)) * (j + 1 : ℝ)⁻¹)) atTop
      (𝓝 0) := by
    have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
      (y + 1 + ((y : ℝ)⁻¹ + 1))).sqrt.const_mul L
    simpa only [one_div, mul_zero, Real.sqrt_zero] using h
  obtain ⟨j, hj⟩ := (hlim.eventually_lt_const (half_pos hε)).exists
  filter_upwards [h₁ j, Metric.tendsto_nhds.1 (h₂ j) (ε / 2) (half_pos hε), hA, hB,
    eventually_gt_atTop 0] with n hn₁ hn₂ hAn hBn hn
  rw [dist_zero_right] at hn₂ ⊢
  have h := norm_normalizedTrace_mul_sub_le (NeZero.ne (p n)) hn.ne'
    (Matrix.of fun (i : Fin (p n)) (l : Fin n) ↦ x (i, l) ω)
    (Matrix.of fun (i : Fin (p n)) (l : Fin n) ↦ f (k j) (x (i, l) ω)) hAn hBn hz.ne' hn₁
  refine lt_of_eq_of_lt (congrArg norm ?_) ((norm_add_le _ _).trans_lt
    ((add_lt_add_of_le_of_lt (h.trans hj.le) hn₂).trans_eq (add_halves ε)))
  rw [← mul_add, ← trace_add, ← Matrix.mul_add, sub_add_sub_cancel]

end FiniteVariance

end TauCeti.Probability
