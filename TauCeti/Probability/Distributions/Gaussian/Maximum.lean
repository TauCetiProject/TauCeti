/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Interval
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.OrderStatistic.Ranks
import TauCeti.Probability.Distributions.Relations

/-!
# The expected maximum of independent Gaussians

Let `g₁, …, gₘ` be independent standard Gaussian random variables. Their largest absolute value
grows like `√(log m)` in expectation. This file proves the lower bound

`√(log m) / 2 ≤ 𝔼 max_j |g_j|`

(`TauCeti.Probability.sqrt_log_card_div_le_integral_sup'_abs`), and in particular the bound
`(1 / 100) √(log m)`. The constant is not optimal.

Lower bounds of this kind measure the average norm on the Euclidean sphere of a finite-dimensional
normed space that has many unit vectors of large norm, which is the input to the logarithmic
dimension bound in Dvoretzky's theorem.

For `log m ≥ 2`, the lower Gaussian tail bound at `s = √(log m)` makes the expected
number of absolute coordinates above `s` at least `3/4`. Independence then gives probability
at least `1/2` of exceeding `s`, so the expectation is at least `s/2`. For `log m ≤ 2`,
the mean modulus of one Gaussian coordinate suffices.

For the coordinates of the standard Gaussian on `EuclideanSpace ℝ ι`, the file also bounds the
expected maximum without absolute values: it is at least `1 / √π` for two or more coordinates
(`TauCeti.Probability.inv_sqrt_pi_le_integral_sup'_stdGaussian`, an equality for two), and at least
`√(log m) / 110` (`TauCeti.Probability.sqrt_log_card_div_le_integral_sup'_stdGaussian`). The latter
combines `√(log m) / 2 ≤ 𝔼 max_j |g_j|` with `𝔼 max_j |g_j| ≤ 2 𝔼 max_j g_j + 𝔼 |g_1|`, which
holds because `max_j (-g_j)` has the same law as `max_j g_j`.

The location of the maximum is uniform: each coordinate of the standard Gaussian on
`EuclideanSpace ℝ ι` is the strict maximum with probability `1 / m`
(`TauCeti.Probability.measureReal_stdGaussian_forall_ne_lt`), because the coordinates are an
i.i.d. sample with null singletons, for which this holds by
`MeasureTheory.Measure.measureReal_pi_forall_ne_lt`.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Lemma 13.3.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real

namespace TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Nonempty ι] {P : Measure Ω}
  {g : ι → Ω → ℝ}

/-- A density bound at the level `√(log m)` used for the maximum estimate. -/
private theorem three_div_four_mul_sqrt_log_le_mul_gaussianPDFReal {m : ℝ} (hm : 0 < m)
    (hlog : 2 ≤ Real.log m) :
    3 / 4 * √(Real.log m) ≤ m * gaussianPDFReal 0 1 √(Real.log m) := by
  let s := √(Real.log m)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Real.log m := Real.sq_sqrt (by linarith)
  have hs14 : 1.4 ≤ s := by nlinarith
  have hexp : (3 / 4 : ℝ) * √(2 * π) * s ≤ Real.exp (s ^ 2 / 2) := by
    have hπ : √(2 * π) ≤ 2.51 := by
      rw [Real.sqrt_le_left (by norm_num)]
      nlinarith [Real.pi_lt_d2]
    have he : Real.exp 1 * (s ^ 2 / 2) ≤ Real.exp (s ^ 2 / 2) := by
      calc Real.exp 1 * (s ^ 2 / 2) ≤ Real.exp 1 * Real.exp (s ^ 2 / 2 - 1) := by
            gcongr
            linarith [Real.add_one_le_exp (s ^ 2 / 2 - 1)]
        _ = Real.exp (s ^ 2 / 2) := by
            rw [← Real.exp_add]
            congr 1
            ring
    have hquad : (0.7 : ℝ) * s ≤ s ^ 2 / 2 := by nlinarith
    have he1 := mul_le_mul_of_nonneg_left hquad (Real.exp_pos 1).le
    nlinarith [he1, Real.exp_one_gt_d9, mul_le_mul_of_nonneg_right hπ hs0]
  have hcancel : m * gaussianPDFReal 0 1 s = Real.exp (s ^ 2 / 2) / √(2 * π) := by
    rw [gaussianPDFReal_zero_one, ← Real.exp_log hm, ← hs2]
    rw [mul_left_comm, ← Real.exp_add]
    rw [show s ^ 2 + -(s ^ 2 / 2) = s ^ 2 / 2 by ring]
    ring
  rw [hcancel]
  exact (le_div_iff₀ (by positivity)).2 (by nlinarith [hexp])

/-- At the level `s = √(log m)` with `log m ≥ 2`, the expected number of absolute
Gaussian coordinates exceeding `s` is at least `3 / 4`. -/
private theorem three_div_four_le_mul_measureReal_abs_tail {m : ℝ} (hm : 0 < m)
    (hlog : 2 ≤ Real.log m) :
    3 / 4 ≤ m * ((gaussianReal 0 1).map abs).real (Ioi √(Real.log m)) := by
  let s := √(Real.log m)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Real.log m := Real.sq_sqrt (by linarith)
  have hs14 : 1.4 ≤ s := by nlinarith
  have htail : ((gaussianReal 0 1).map abs).real (Ioi s) =
      2 * (1 - cdf (gaussianReal 0 1) s) := by
    rw [map_measureReal_apply measurable_abs measurableSet_Ioi]
    have heq : abs ⁻¹' Ioi s = Iio (-s) ∪ Ioi s := by
      ext x
      simp only [mem_preimage, mem_Ioi, mem_union, mem_Iio, lt_abs]
      grind
    rw [heq, measureReal_union (by
      apply Set.disjoint_left.2; intro x hx hy; simp only [mem_Iio, mem_Ioi] at hx hy; linarith)
      measurableSet_Ioi]
    have hneg : (gaussianReal 0 1).real (Iio (-s)) = (gaussianReal 0 1).real (Ioi s) :=
      congrArg ENNReal.toReal ((gaussianReal 0 1).measure_Iio_neg_eq_measure_Ioi s)
    rw [hneg, Measure.measureReal_Ioi_eq_one_sub_cdf]
    ring
  have hlow := gaussianPDFReal_div_two_mul_le_one_sub_cdf (r := s) (by linarith)
  have hdensity := three_div_four_mul_sqrt_log_le_mul_gaussianPDFReal hm hlog
  rw [htail]
  have hlow' : gaussianPDFReal 0 1 s ≤ 2 * s * (1 - cdf (gaussianReal 0 1) s) := by
    have := (div_le_iff₀ (by linarith : 0 < 2 * s)).1 hlow
    nlinarith
  have hM := mul_le_mul_of_nonneg_left hlow' hm.le
  nlinarith [hdensity]

/-- The expected maximum of the absolute values of `m` independent standard Gaussian random
variables is at least `√(log m) / 2`. -/
theorem sqrt_log_card_div_le_integral_sup'_abs (hindep : iIndepFun g P)
    (hlaw : ∀ i, HasLaw (g i) (gaussianReal 0 1) P) :
    √(Real.log (Fintype.card ι)) / 2 ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => |g i ω|) ∂P := by
  have _ : IsProbabilityMeasure P := (hlaw (Classical.arbitrary ι)).isProbabilityMeasure
  let s := √(Real.log (Fintype.card ι))
  set M : Ω → ℝ := fun ω => Finset.univ.sup' Finset.univ_nonempty fun i => |g i ω|
  have hM0 : ∀ ω, 0 ≤ M ω := fun ω => (abs_nonneg _).trans
    (Finset.le_sup' (fun i => |g i ω|) (Finset.mem_univ (Classical.arbitrary ι)))
  have hint : Integrable M P := integrable_finset_sup' _ fun i _ =>
    ((hlaw i).integrable IsGaussian.integrable_id).abs
  by_cases hlog : Real.log (Fintype.card ι) ≤ 2
  · have hs2 : s ^ 2 ≤ 2 := (Real.sq_sqrt (by positivity)).trans_le hlog
    have hπ : (3 / 4 : ℝ) ≤ √(2 / π) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      rw [le_div_iff₀ Real.pi_pos]
      nlinarith [Real.pi_lt_d2]
    have hmean : √(2 / π) ≤ ∫ ω, M ω ∂P := by
      have h := (hlaw (Classical.arbitrary ι)).integral_comp (f := abs) (by fun_prop)
      rw [integral_abs_gaussianReal] at h
      simp only [NNReal.coe_one, mul_one] at h
      rw [← h]
      exact integral_mono ((hlaw _).integrable IsGaussian.integrable_id).abs hint
        fun ω ↦ Finset.le_sup' (fun i ↦ |g i ω|) (Finset.mem_univ _)
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  · have hmp := three_div_four_le_mul_measureReal_abs_tail
      (by exact_mod_cast Fintype.card_pos (α := ι)) (le_of_not_ge hlog)
    have hprob : P.real {ω | M ω ≤ s} ≤ 1 / 2 := by
      calc _ ≤ Real.exp (-((Fintype.card ι : ℝ) *
            ((gaussianReal 0 1).map abs).real (Ioi s))) :=
          (hindep.comp (fun _ ↦ abs) fun _ ↦ measurable_abs).measureReal_setOf_max_le_iid_le_exp
            (fun i ↦ (hasLaw_map measurable_abs.aemeasurable).comp (hlaw i)) s
        _ ≤ Real.exp (-(3 / 4)) := Real.exp_le_exp.2 (by linarith)
        _ ≤ 1 / 2 := by
          rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
          nlinarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have h := MeasureTheory.mul_one_sub_le_integral_of_measureReal_le (ae_of_all _ hM0)
      hint (by positivity : 0 ≤ s) hprob
    linarith

end TauCeti.Probability

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- The expected maximum of the coordinates is at least the mean of one coordinate, `0`. -/
private theorem integral_sup'_stdGaussian_nonneg [Nonempty ι] :
    0 ≤ ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
      ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  obtain ⟨i⟩ := ‹Nonempty ι›
  -- The coordinate `x i` has mean zero: the case `m = 0`, `S = 1` of the multivariate mean.
  have h := integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ ι) 1 i
  rw [multivariateGaussian_zero_one, PiLp.zero_apply] at h
  rw [← h]
  exact integral_mono (IsGaussian.integrable_id.eval_piLp i)
    IsGaussian.integrable_id.sup'_eval_piLp fun x ↦ Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i)

/-- Under the standard Gaussian, the expected maximum of the absolute values of the coordinates is
at most twice the expected maximum of the coordinates plus `E |g| = √(2 / π)`. -/
private theorem integral_sup'_abs_le_stdGaussian [Nonempty ι] :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|)
        ∂stdGaussian (EuclideanSpace ℝ ι) ≤
      2 * ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
          ∂stdGaussian (EuclideanSpace ℝ ι) + √(2 / π) := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ ι)
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let M (x : EuclideanSpace ℝ ι) := Finset.univ.sup' Finset.univ_nonempty fun i ↦ x i
  let N (x : EuclideanSpace ℝ ι) := Finset.univ.sup' Finset.univ_nonempty fun i ↦ -x i
  have hM : Integrable M μ := IsGaussian.integrable_id.sup'_eval_piLp
  have hN : Integrable N μ :=
    integrable_finset_sup' _ fun i _ ↦ (IsGaussian.integrable_id.eval_piLp (f := id) i).neg
  have hA : Integrable (fun x : EuclideanSpace ℝ ι ↦ |x i₀|) μ :=
    (IsGaussian.integrable_id.eval_piLp i₀).abs
  -- The maximum of `-x i` has the law of the maximum of `x i`, since `-x` is standard Gaussian.
  have hNM : ∫ x, N x ∂μ = ∫ x, M x ∂μ := by
    simpa [M, N] using (LinearIsometryEquiv.neg ℝ).integral_comp_stdGaussian M
  -- The coordinate `x i₀` is standard normal, of mean absolute value `√(2 / π)`.
  have habs : ∫ x, |x i₀| ∂μ = √(2 / π) := by
    simpa [EuclideanSpace.inner_single_left] using
      integral_abs_inner_stdGaussian (EuclideanSpace.single i₀ (1 : ℝ))
  have hsum : ∫ x, M x + N x + |x i₀| ∂μ = 2 * ∫ x, M x ∂μ + √(2 / π) := by
    rw [integral_add (hM.fun_add hN) hA, integral_add hM hN, hNM, habs]
    ring
  -- Pointwise, `|x i| ≤ M x + N x + |x i₀|`, because `M x + |x i₀|` and `N x + |x i₀|` are
  -- nonnegative.
  have hpt (x : EuclideanSpace ℝ ι) :
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|) ≤ M x + N x + |x i₀| := by
    have hM (i : ι) : x i ≤ M x := Finset.le_sup' (fun j ↦ x j) (Finset.mem_univ i)
    have hN (i : ι) : -x i ≤ N x := Finset.le_sup' (fun j ↦ -x j) (Finset.mem_univ i)
    refine Finset.sup'_le _ _ fun i _ ↦ abs_le'.2 ⟨?_, ?_⟩
    · linarith [hM i, hN i₀, le_abs_self (x i₀)]
    · linarith [hN i, hM i₀, neg_le_abs (x i₀)]
  rw [← hsum]
  exact integral_mono
    (integrable_finset_sup' _ fun i _ ↦ (IsGaussian.integrable_id.eval_piLp i).abs)
    ((hM.add hN).add hA) hpt

/-- **The expected maximum of two or more independent standard Gaussians** is at least `1 / √π`,
the expected maximum of two of them. -/
theorem inv_sqrt_pi_le_integral_sup'_stdGaussian [Nontrivial ι] :
    (√π)⁻¹ ≤ ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
      ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  set μ := stdGaussian (EuclideanSpace ℝ ι)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single i 1 - EuclideanSpace.single j 1
  have hv : ‖v‖ = √2 := by
    rw [← sqrt_sq (norm_nonneg v), ← real_inner_self_eq_norm_sq]
    simp only [v, inner_sub_left, inner_sub_right, EuclideanSpace.inner_single_left, map_one,
      one_mul, PiLp.single_apply, hij, hij.symm]
    norm_num
  -- The increment `x i - x j` has law `N(0, 2)`, of mean absolute value `√(2 / π) * √2 = 2 / √π`.
  have habs : ∫ x, |x i - x j| ∂μ = 2 * (√π)⁻¹ := by
    have h := integral_abs_inner_stdGaussian v
    simp only [v, inner_sub_left, EuclideanSpace.inner_single_left, map_one, one_mul] at h
    rw [h, hv, sqrt_div' 2 pi_pos.le]
    -- Clearing denominators leaves `√2 ^ 2 = 2`.
    field_simp
    exact sq_sqrt zero_le_two
  have hi : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i) μ := IsGaussian.integrable_id.eval_piLp i
  have hj : Integrable (fun x : EuclideanSpace ℝ ι ↦ x j) μ := IsGaussian.integrable_id.eval_piLp j
  have hd : Integrable (fun x : EuclideanSpace ℝ ι ↦ |x i - x j|) μ := (hi.sub hj).abs
  -- Since `x i` and `x j` have mean zero, `𝔼 (x i + x j + |x i - x j|) = 2 / √π`.
  have hmean (k : ι) : ∫ x, x k ∂μ = 0 := by
    simpa [μ] using integral_eval_multivariateGaussian (0 : EuclideanSpace ℝ ι) 1 k
  have hsum : ∫ x, x i + x j + |x i - x j| ∂μ = 2 * (√π)⁻¹ := by
    rw [integral_add (hi.fun_add hj) hd, integral_add hi hj, hmean, hmean, habs, zero_add,
      zero_add]
  -- Pointwise, `x i + x j + |x i - x j| = 2 max (x i) (x j)` is at most twice the maximum.
  have hpt (x : EuclideanSpace ℝ ι) :
      x i + x j + |x i - x j| ≤ 2 * Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k) := by
    have hi : x i ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k) :=
      Finset.le_sup' (fun k ↦ x k) (Finset.mem_univ i)
    have hj : x j ≤ Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k) :=
      Finset.le_sup' (fun k ↦ x k) (Finset.mem_univ j)
    rcases abs_cases (x i - x j) with ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have hmono : 2 * (√π)⁻¹ ≤
      2 * ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun k ↦ x k) ∂μ := by
    rw [← hsum, ← integral_const_mul]
    exact integral_mono ((hi.add hj).add hd)
      (IsGaussian.integrable_id.sup'_eval_piLp.const_mul 2) hpt
  linarith

/-- **The expected maximum of independent standard Gaussians.** For `n ≥ 1` coordinates, the
expected maximum under the standard Gaussian is at least `√(log n) / 110`. -/
theorem sqrt_log_card_div_le_integral_sup'_stdGaussian [Nonempty ι] :
    √(Real.log (Fintype.card ι)) / 110 ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rcases subsingleton_or_nontrivial ι with hι | hι
  · have hcard : Fintype.card ι = 1 := le_antisymm (Fintype.card_le_one_iff_subsingleton.2 hι)
      Fintype.card_pos
    simpa [hcard] using integral_sup'_stdGaussian_nonneg (ι := ι)
  -- The coordinates are independent standard Gaussians, so `√(log n) / 32 ≤ E maxᵢ |xᵢ|`.
  have habs : √(Real.log (Fintype.card ι)) / 32 ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |x i|)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
    rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
      (Continuous.aestronglyMeasurable (by fun_prop))]
    apply le_trans (b := √(Real.log (Fintype.card ι)) / 2)
    · nlinarith [Real.sqrt_nonneg (Real.log (Fintype.card ι))]
    exact sqrt_log_card_div_le_integral_sup'_abs
      (iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
      (fun i ↦ (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw)
  have hle := integral_sup'_abs_le_stdGaussian (ι := ι)
  have hpi := inv_sqrt_pi_le_integral_sup'_stdGaussian (ι := ι)
  set M := ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
    ∂stdGaussian (EuclideanSpace ℝ ι)
  have hM : 0 ≤ M := (inv_nonneg.2 (sqrt_nonneg π)).trans hpi
  have hsqrt2 : √2 ≤ 23 / 16 := by
    rw [sqrt_le_left (by norm_num)]
    norm_num
  -- With `M = E maxᵢ xᵢ ≥ 1 / √π`, the summand `√(2 / π) = √2 / √π` is at most `(23 / 16) M`, so
  -- `√(log n) / 32 ≤ E maxᵢ |xᵢ| ≤ 2 M + √(2 / π) ≤ (55 / 16) M`, and `32 * 55 / 16 = 110`.
  have h2 : √(2 / π) ≤ 23 / 16 * M := by
    rw [sqrt_div' _ pi_pos.le, div_eq_mul_inv]
    calc √2 * (√π)⁻¹ ≤ √2 * M := mul_le_mul_of_nonneg_left hpi (sqrt_nonneg 2)
      _ ≤ 23 / 16 * M := mul_le_mul_of_nonneg_right hsqrt2 hM
  linarith


/-- **Each coordinate is the strict maximum with equal probability.** For a standard Gaussian
vector indexed by a finite type `ι`, the coordinate `j` exceeds every other coordinate with
probability `1 / card ι`. -/
theorem measureReal_stdGaussian_forall_ne_lt (j : ι) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {z | ∀ i ≠ j, z i < z j} =
      (Fintype.card ι : ℝ)⁻¹ := by
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  let S := {y : ι → ℝ | ∀ i ≠ j, y i < y j}
  have hS : MeasurableSet S := by
    simp only [S, ofPred_forall]
    exact .iInter fun i ↦ .iInter fun _ ↦ measurableSet_lt (by fun_prop) (by fun_prop)
  -- The event is the preimage of `S` under `WithLp.ofLp`, since `z i` is `WithLp.ofLp z i`;
  -- read the standard Gaussian as the product of its coordinate laws.
  have hpre : {z : EuclideanSpace ℝ ι | ∀ i ≠ j, z i < z j} = WithLp.ofLp ⁻¹' S := rfl
  rw [hpre, ← map_pi_eq_stdGaussian,
    map_measureReal_apply (by fun_prop) (hS.preimage (by fun_prop)),
    Function.LeftInverse.preimage_preimage (WithLp.ofLp_toLp (p := 2)) S]
  exact (gaussianReal 0 1).measureReal_pi_forall_ne_lt j

end TauCeti.Probability
