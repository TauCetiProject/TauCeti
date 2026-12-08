/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Algebra.Order.GroupWithZero.Finset
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Distributions.Gaussian.Isotropic
import TauCeti.Probability.Distributions.Gaussian.Maximum
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.SudakovFernique
import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Sudakov's minoration

If the coordinates of a centred Gaussian vector in `ℝⁿ` are pairwise at `L²` distance at least
`ε`, its expected maximum is at least `c ε √(log n)` for an absolute constant `c > 0`
(`Matrix.PosSemidef.sudakov_minoration`, with `c = 1 / 156`). This is a lower counterpart of
the `√(2 log n)` upper bound for maxima of `n` sub-Gaussian variables.

The proof compares the vector with `N(0, (ε² / 2) I)`, whose increments are exactly `ε²`, by the
Sudakov–Fernique inequality (`Matrix.PosSemidef.sudakov_fernique`). This reduces the statement to
the expected maximum of `n` independent standard Gaussians, for which this file proves the lower
bound `√(log n) / 110` (`TauCeti.Probability.sqrt_log_card_div_le_integral_sup'_stdGaussian`). It
combines the bound `√(log n) / 32 ≤ E maxᵢ |gᵢ|` with `E maxᵢ |gᵢ| ≤ 2 E maxᵢ gᵢ + E |g₁|`, which
holds because `maxᵢ (-gᵢ)` has the same law as `maxᵢ gᵢ`, and with the bound `1 / √π ≤ E maxᵢ gᵢ`
for `n ≥ 2` (`TauCeti.Probability.inv_sqrt_pi_le_integral_sup'_stdGaussian`), an equality for
`n = 2`.

## References

* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  Theorem 7.4.1 (Sudakov's minoration inequality).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Finset

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- Under the standard Gaussian, each coordinate is integrable. -/
private theorem integrable_apply_stdGaussian (i : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x i) (stdGaussian (EuclideanSpace ℝ ι)) := by
  classical
  simpa [EuclideanSpace.inner_single_left] using
    (memLp_inner_stdGaussian (EuclideanSpace.single i (1 : ℝ)) 1 ENNReal.one_ne_top).integrable
      le_rfl

/-- Under the standard Gaussian, each coordinate has mean zero. -/
private theorem integral_apply_stdGaussian (i : ι) :
    ∫ x, x i ∂stdGaussian (EuclideanSpace ℝ ι) = 0 := by
  classical
  simpa [EuclideanSpace.inner_single_left] using
    integral_inner_stdGaussian (EuclideanSpace.single i (1 : ℝ))

/-- The expected maximum of the coordinates is at least the mean of one coordinate, `0`. -/
private theorem integral_sup'_stdGaussian_nonneg [Nonempty ι] :
    0 ≤ ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [← integral_apply_stdGaussian i]
  exact integral_mono (integrable_apply_stdGaussian i)
    (integrable_finset_sup' _ fun j _ ↦ integrable_apply_stdGaussian j)
    fun x ↦ le_sup' (fun j ↦ x j) (mem_univ i)

/-- Under the standard Gaussian, the expected maximum of the absolute values of the coordinates is
at most twice the expected maximum of the coordinates plus `E |g| = √(2 / π)`. -/
private theorem integral_sup'_abs_le_stdGaussian [Nonempty ι] :
    ∫ x, univ.sup' univ_nonempty (fun i ↦ |x i|) ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      2 * ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂stdGaussian (EuclideanSpace ℝ ι) +
        √(2 / π) := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ ι)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let M (x : EuclideanSpace ℝ ι) := univ.sup' univ_nonempty fun i ↦ x i
  let N (x : EuclideanSpace ℝ ι) := univ.sup' univ_nonempty fun i ↦ -x i
  have hM : Integrable M μ := integrable_finset_sup' _ fun i _ ↦ integrable_apply_stdGaussian i
  have hN : Integrable N μ :=
    integrable_finset_sup' _ fun i _ ↦ (integrable_apply_stdGaussian i).neg
  have hA : Integrable (fun x : EuclideanSpace ℝ ι ↦ |x i₀|) μ :=
    (integrable_apply_stdGaussian i₀).abs
  -- The maximum of `-x i` has the law of the maximum of `x i`, since `-x` is standard Gaussian.
  have hNM : ∫ x, N x ∂μ = ∫ x, M x ∂μ := by
    simpa [M, N] using (LinearIsometryEquiv.neg ℝ).integral_comp_stdGaussian M
  -- The coordinate `x i₀` is standard normal, of mean absolute value `√(2 / π)`.
  have habs : ∫ x, |x i₀| ∂μ = √(2 / π) := by
    simpa [EuclideanSpace.inner_single_left] using
      integral_abs_inner_stdGaussian (EuclideanSpace.single i₀ (1 : ℝ))
  -- Pointwise, `|x i| ≤ M x + N x + |x i₀|`, because `M x + |x i₀|` and `N x + |x i₀|` are
  -- nonnegative.
  have hpt (x : EuclideanSpace ℝ ι) :
      univ.sup' univ_nonempty (fun i ↦ |x i|) ≤ M x + N x + |x i₀| := by
    have hM (i : ι) : x i ≤ M x := le_sup' (fun j ↦ x j) (mem_univ i)
    have hN (i : ι) : -x i ≤ N x := le_sup' (fun j ↦ -x j) (mem_univ i)
    refine sup'_le _ _ fun i _ ↦ abs_le'.2 ⟨?_, ?_⟩
    · linarith [hM i, hN i₀, le_abs_self (x i₀)]
    · linarith [hN i, hM i₀, neg_le_abs (x i₀)]
  calc ∫ x, univ.sup' univ_nonempty (fun i ↦ |x i|) ∂μ ≤ ∫ x, M x + N x + |x i₀| ∂μ :=
        integral_mono (integrable_finset_sup' _ fun i _ ↦ (integrable_apply_stdGaussian i).abs)
          ((hM.add hN).add hA) hpt
    _ = 2 * ∫ x, M x ∂μ + √(2 / π) := by
        rw [integral_add (f := fun x : EuclideanSpace ℝ ι ↦ M x + N x) (hM.add hN) hA,
          integral_add hM hN, hNM, habs]
        ring

/-- **The expected maximum of two or more independent standard Gaussians** is at least `1 / √π`,
the expected maximum of two of them. -/
theorem inv_sqrt_pi_le_integral_sup'_stdGaussian [Nontrivial ι] :
    (√π)⁻¹ ≤ ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ ι)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single i 1 - EuclideanSpace.single j 1
  have hv : ‖v‖ ^ 2 = 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [v, inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_left, map_one,
      one_mul, PiLp.single_apply, hij, hij.symm]
    norm_num
  -- The increment `x i - x j` has law `N(0, 2)`, of mean absolute value `2 / √π`.
  have habs : ∫ x, |x i - x j| ∂μ = 2 * (√π)⁻¹ := by
    have h := integral_abs_inner_stdGaussian v
    simp only [v, inner_sub_left, EuclideanSpace.inner_single_left, map_one, one_mul] at h
    rw [h, ← sqrt_sq (norm_nonneg v), hv, sqrt_div' 2 pi_pos.le, div_mul_eq_mul_div,
      mul_self_sqrt zero_le_two, div_eq_mul_inv]
  have hi := integrable_apply_stdGaussian (ι := ι) i
  have hj := integrable_apply_stdGaussian (ι := ι) j
  -- Pointwise, `x i + x j + |x i - x j| = 2 max (x i) (x j)` is at most twice the maximum.
  have hpt (x : EuclideanSpace ℝ ι) :
      x i + x j + |x i - x j| ≤ 2 * univ.sup' univ_nonempty (fun k ↦ x k) := by
    have hi : x i ≤ univ.sup' univ_nonempty (fun k ↦ x k) := le_sup' (fun k ↦ x k) (mem_univ i)
    have hj : x j ≤ univ.sup' univ_nonempty (fun k ↦ x k) := le_sup' (fun k ↦ x k) (mem_univ j)
    rcases abs_cases (x i - x j) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hmono := integral_mono (f := fun x ↦ x i + x j + |x i - x j|)
    ((hi.add hj).add (hi.sub hj).abs)
    ((integrable_finset_sup' _ fun k _ ↦ integrable_apply_stdGaussian k).const_mul 2) hpt
  rw [integral_add (f := fun x : EuclideanSpace ℝ ι ↦ x i + x j)
    (g := fun x : EuclideanSpace ℝ ι ↦ |x i - x j|) (hi.add hj)
    (hi.sub hj).abs, integral_add hi hj, integral_apply_stdGaussian, integral_apply_stdGaussian,
    habs, integral_const_mul] at hmono
  linarith

/-- **The expected maximum of independent standard Gaussians.** For `n ≥ 1` coordinates, the
expected maximum under the standard Gaussian is at least `√(log n) / 110`. -/
theorem sqrt_log_card_div_le_integral_sup'_stdGaussian [Nonempty ι] :
    √(Real.log (Fintype.card ι)) / 110 ≤
      ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rcases subsingleton_or_nontrivial ι with hι | hι
  · have hcard : Fintype.card ι = 1 := le_antisymm (Fintype.card_le_one_iff_subsingleton.2 hι)
      Fintype.card_pos
    simpa [hcard] using integral_sup'_stdGaussian_nonneg (ι := ι)
  -- The coordinates are independent standard Gaussians, so `√(log n) / 32 ≤ E maxᵢ |xᵢ|`.
  have habs : √(Real.log (Fintype.card ι)) / 32 ≤
      ∫ x, univ.sup' univ_nonempty (fun i ↦ |x i|) ∂stdGaussian (EuclideanSpace ℝ ι) := by
    rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
      (Continuous.aestronglyMeasurable (by fun_prop))]
    exact sqrt_log_card_div_le_integral_sup'_abs
      (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
      (fun i ↦ (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw)
  have hle := integral_sup'_abs_le_stdGaussian (ι := ι)
  have hpi := inv_sqrt_pi_le_integral_sup'_stdGaussian (ι := ι)
  have h2 : √(2 / π) = √2 * (√π)⁻¹ := by rw [sqrt_div' _ pi_pos.le, div_eq_mul_inv]
  have hsqrt2 : √2 ≤ 23 / 16 := by
    rw [sqrt_le_left (by norm_num)]
    norm_num
  have hinv : 0 ≤ (√π)⁻¹ := by positivity
  rw [h2] at hle
  nlinarith [mul_le_mul_of_nonneg_left hpi (sqrt_nonneg 2)]

end TauCeti.Probability

open TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sudakov's minoration** (Vershynin, Theorem 7.4.1). If the increments
`S i i + S j j - 2 * S i j` of a centred Gaussian vector with positive semidefinite covariance
`S`, indexed by a nonempty finite type of cardinality `n`, are at least `ε ^ 2` for all `i ≠ j`,
then its expected maximum is at least `ε √(log n) / 156`. -/
theorem Matrix.PosSemidef.sudakov_minoration [Nonempty ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) {ε : ℝ} (h : ∀ i j, i ≠ j → ε ^ 2 ≤ S i i + S j j - 2 * S i j) :
    ε * √(Real.log (Fintype.card ι)) / 156 ≤
      ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂multivariateGaussian 0 S := by
  set σ : ℝ := |ε| / √2 with hσ_def
  have hσ : 0 ≤ σ := by positivity
  have hσ2 : σ ^ 2 = ε ^ 2 / 2 := by
    rw [hσ_def, div_pow, sq_abs, sq_sqrt zero_le_two]
  -- Compare with `N(0, σ² I)`, whose increments are `2 σ² = ε²` off the diagonal.
  have hcomp := hS.sudakov_fernique (S := σ ^ 2 • (1 : Matrix ι ι ℝ)) fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · simp
      linarith
    · simp [Matrix.one_apply_ne hij, hσ2]
      linarith [h i j hij]
  rw [EuclideanSpace.multivariateGaussian_sq_smul_one_eq_map_stdGaussian,
    integral_map (by fun_prop) (Continuous.aestronglyMeasurable (by fun_prop))] at hcomp
  simp only [zero_add, PiLp.smul_apply, smul_eq_mul, ← mul₀_sup' hσ, integral_const_mul] at hcomp
  have hL : 0 ≤ √(Real.log (Fintype.card ι)) := sqrt_nonneg _
  have hsqrt2 : √2 ≤ 709 / 500 := by
    rw [sqrt_le_left (by norm_num)]
    norm_num
  have hsqrt2' : 0 < √2 := by positivity
  calc ε * √(Real.log (Fintype.card ι)) / 156 ≤ σ * (√(Real.log (Fintype.card ι)) / 110) := by
        rw [hσ_def, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hsqrt2']
        have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self ε) hL)
          hsqrt2'.le
        have h₀ := mul_nonneg (abs_nonneg ε) hL
        have h₂ := mul_le_mul_of_nonneg_left hsqrt2 h₀
        linarith
    _ ≤ σ * ∫ x, univ.sup' univ_nonempty (fun i ↦ x i) ∂stdGaussian (EuclideanSpace ℝ ι) :=
        mul_le_mul_of_nonneg_left sqrt_log_card_div_le_integral_sup'_stdGaussian hσ
    _ ≤ _ := hcomp
