/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Algebra.Order.Module.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Order.Group.Lattice
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.SpecialFunctions.Gaussian.DecimalBounds
import TauCeti.LinearAlgebra.Matrix.PosSemidef.Increment
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Increment
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Tail
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import TauCeti.Probability.Distributions.OrderStatistic.Ranks
import TauCeti.Probability.Distributions.Relations
import TauCeti.Probability.RandomSums.CoefficientLaw

/-!
# The expected maximum of Gaussians

If `X` is integrable and `Y - X` has law `N(0, v)`, then `𝔼 max (X, Y) = 𝔼 X + √(v / (2π))` and
`𝔼 min (X, Y) = 𝔼 X - √(v / (2π))`
(`ProbabilityTheory.HasLaw.integral_max_of_sub_gaussianReal`,
`ProbabilityTheory.HasLaw.integral_min_of_sub_gaussianReal`). For two independent centered Gaussian
variables of variances `v` and `w`, the expected maximum is therefore `√(2 * (v + w) / π) / 2`, half
the mean absolute difference. Two coordinates of a centered Gaussian vector with covariance matrix
`S` have expected maximum
`√((S i i + S j j - 2 S i j) / (2π))`, and expected minimum the negative of this
(`TauCeti.Probability.integral_max_eval_multivariateGaussian`,
`TauCeti.Probability.integral_min_eval_multivariateGaussian`).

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
`√(log m) / 4` (`TauCeti.Probability.sqrt_log_card_div_le_integral_sup'_stdGaussian`). For
`√(log m) ≤ 9 / 4` the latter follows from the former. Otherwise the expected number of coordinates
exceeding `s = √(log m)` is at least `3 / 5`, so the maximum exceeds `s` with probability at least
`1 - exp (-3 / 5)`, and its negative part has mean at most `𝔼 g₁⁻ = 1 / √(2π)`. The constant `1 / 4`
is not optimal; the case `m = 2` shows that it cannot exceed `1 / √(π log 2) < 0.68`.

The location of the maximum is uniform: each coordinate of the standard Gaussian on
`EuclideanSpace ℝ ι` is the strict maximum with probability `1 / m`
(`TauCeti.Probability.measureReal_stdGaussian_forall_ne_lt`), because the coordinates are an
i.i.d. sample with null singletons, for which this holds by
`MeasureTheory.Measure.measureReal_pi_forall_ne_lt`.

Products of two independent Gaussians have heavier tails, and their maxima grow like `log N`
rather than `√(log N)`. For `N` independent pairs of independent standard Gaussians,
`log N / (2e) ≤ 𝔼 maxᵢ |gᵢ g'ᵢ|`
(`ProbabilityTheory.iIndepFun.log_card_div_le_integral_sup'_abs_mul_gaussianReal`). This
logarithmic growth is the scalar obstruction to dominating diagonal products of two independent
Gaussian families by a single Gaussian sum on finite supremum spaces. The circular complex
counterpart is
`ProbabilityTheory.iIndepFun.log_card_div_le_integral_sup'_norm_mul_properComplexGaussianScalar`.
The input is the tail bound `exp (-√2 t) / 2 ≤ P(|g g'| > t)` for `t ≥ 0`
(`TauCeti.Probability.exp_neg_sqrt_two_mul_div_two_le_measureReal_abs_mul_gt_gaussianReal`).
To prove it, write `(g, g') = √2 (Re z, Im z)` for a standard circular Gaussian `z`, so that
`g g' = Im (z²)`. Since `(Re w)² + (Im w)² = |w|²` for `w = z²`, one of `|Re (z²)|` and
`|Im (z²)|` exceeds `t` as soon as `|z|² > √2 t`, an event of probability `exp (-√2 t)`.
Multiplying `z` by `exp (iπ/4)` preserves its law and exchanges these two parts, so each exceeds
`t` with probability at least half of `exp (-√2 t)`. This exponential lower tail, with rate `√2`
and constant `1 / 2`, feeds the general iid-maximum bounds
`ProbabilityTheory.iIndepFun.measureReal_setOf_max_le_le_exp_of_tail`, which gives
`P(maxᵢ |gᵢ g'ᵢ| ≤ t) ≤ exp (-N exp (-√2 t) / 2)`, and
`ProbabilityTheory.iIndepFun.log_card_div_mul_one_sub_exp_le_integral_max_of_tail`, which is
Markov's inequality at `t = log N / √2` and gives `log N / √2 * (1 - exp (-1/2))`.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Lemma 13.3.6.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.5.18, pp. 142–144.
* R. van Handel, *Probability in High Dimension*, Lemma 6.4, for the bound `√(log m) / 4`, whose
  proof is adapted from LML (https://github.com/anhhuyalex/LML at commit
  3e9c56282aa894f8ba05cd008cd6d399a2104501, Apache 2.0), file
  `LeanMachineLearning/ForMathlib/Probability/Distributions/Gaussian/ExpectedMaximum.lean`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped NNReal

namespace TauCeti.Probability

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} [Fintype ι] [Nonempty ι] {P : Measure Ω}
  {g : ι → Ω → ℝ}

/-- At the level `s = √(log m)`, for `m > 0`, the expected number of standard Gaussian coordinates
among `m` that exceed `s` is at least `27 / 100 * s`. -/
private theorem mul_sqrt_log_le_mul_measureReal_Ioi {m : ℝ} (hm : 0 < m) :
    27 / 100 * √(Real.log m) ≤ m * (gaussianReal 0 1).real (Ioi √(Real.log m)) := by
  rcases le_or_gt (Real.log m) 0 with hlog | hlog
  · rw [Real.sqrt_eq_zero_of_nonpos hlog, mul_zero]
    positivity
  set s := √(Real.log m) with hs_def
  have hs2 : Real.exp (s ^ 2) = m := by rw [hs_def, Real.sq_sqrt hlog.le, Real.exp_log hm]
  have hπ : √(2 * π) ≤ 251 / 100 :=
    ((lt_inv_comm₀ (by norm_num) (by positivity)).1 Real.inv_sqrt_two_mul_pi_gt_d8).le.trans
      (by norm_num)
  rw [Measure.measureReal_Ioi_eq_one_sub_cdf]
  -- The density at `s` satisfies `m φ(s) = exp (s² / 2) / √(2π)`.
  have hdensity : 27 / 100 * (1 + s ^ 2) ≤ m * gaussianPDFReal 0 1 s := by
    have hcancel : m * gaussianPDFReal 0 1 s = Real.exp (s ^ 2 / 2) / √(2 * π) := by
      have hexp : Real.exp (s ^ 2) * Real.exp (-(s ^ 2 / 2)) = Real.exp (s ^ 2 / 2) := by
        rw [← Real.exp_add]
        ring_nf
      rw [gaussianPDFReal_zero_one, ← hs2, mul_left_comm, hexp, inv_mul_eq_div]
    rw [hcancel, le_div_iff₀ (by positivity)]
    calc 27 / 100 * (1 + s ^ 2) * √(2 * π) ≤ 27 / 100 * (1 + s ^ 2) * (251 / 100) := by gcongr
      _ ≤ 1 + s ^ 2 / 2 + (s ^ 2 / 2) ^ 2 / 2 := by nlinarith [sq_nonneg (s ^ 2 - 71 / 100)]
      _ ≤ Real.exp (s ^ 2 / 2) := Real.quadratic_le_exp_of_nonneg (by positivity)
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < 1 + s ^ 2)
  linarith [mul_le_mul_of_nonneg_left hdensity (Real.sqrt_nonneg (Real.log m)),
    mul_le_mul_of_nonneg_left (mul_gaussianPDFReal_le_one_add_sq_mul_one_sub_cdf s) hm.le]

/-- At the level `s = √(log m)` with `log m ≥ 2`, the expected number of absolute
Gaussian coordinates exceeding `s` is at least `3 / 4`. -/
private theorem three_div_four_le_mul_measureReal_abs_tail {m : ℝ} (hm : 0 < m)
    (hlog : 2 ≤ Real.log m) :
    3 / 4 ≤ m * ((gaussianReal 0 1).map abs).real (Ioi √(Real.log m)) := by
  have hs : 7 / 5 ≤ √(Real.log m) := Real.le_sqrt_of_sq_le (by linarith)
  have htail : ((gaussianReal 0 1).map abs).real (Ioi √(Real.log m)) =
      2 * (gaussianReal 0 1).real (Ioi √(Real.log m)) := by
    have : IsProbabilityMeasure ((gaussianReal 0 1).map abs) :=
      (Measure.isProbabilityMeasure_map_iff measurable_abs.aemeasurable).2 inferInstance
    rw [Measure.measureReal_Ioi_eq_one_sub_cdf, Measure.measureReal_Ioi_eq_one_sub_cdf,
      Measure.cdf_map_abs_of_isNegInvariant _ (Real.sqrt_nonneg _)]
    ring
  rw [htail]
  linarith [mul_sqrt_log_le_mul_measureReal_Ioi hm]

/-- The expected maximum of the absolute values of `m` independent standard Gaussian random
variables is at least `√(log m) / 2`. -/
theorem sqrt_log_card_div_le_integral_sup'_abs (hindep : iIndepFun g P)
    (hlaw : ∀ i, HasLaw (g i) (gaussianReal 0 1) P) :
    √(Real.log (Fintype.card ι)) / 2 ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => |g i ω|) ∂P := by
  let s := √(Real.log (Fintype.card ι))
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hint (i : ι) : Integrable (fun ω ↦ |g i ω|) P :=
    ((hlaw i).integrable IsGaussian.integrable_id).abs
  by_cases hlog : Real.log (Fintype.card ι) ≤ 2
  · -- Here `s / 2 ≤ 3 / 4`, which is below the mean modulus `√(2 / π)` of one coordinate.
    have hs2 : s ^ 2 ≤ 2 := (Real.sq_sqrt (by positivity)).trans_le hlog
    have hmean : √(2 / π) ≤
        ∫ ω, Finset.univ.sup' Finset.univ_nonempty (fun i => |g i ω|) ∂P := by
      have h := (hlaw (Classical.arbitrary ι)).integral_comp (f := abs) (by fun_prop)
      rw [integral_abs_gaussianReal] at h
      simp only [NNReal.coe_one, mul_one] at h
      rw [← h]
      exact integral_mono (hint _) (integrable_finset_sup' _ fun i _ ↦ hint i)
        fun ω ↦ Finset.le_sup' (fun i ↦ |g i ω|) (Finset.mem_univ _)
    nlinarith [Real.sqrt_two_div_pi_gt_d6]
  · have hexp : Real.exp (-(3 / 4)) ≤ 1 / 2 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      nlinarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    calc s / 2 = s * (1 / 2) := by ring
      _ ≤ s * (1 - Real.exp (-(3 / 4))) := by
          gcongr
          linarith
      _ ≤ _ := (hindep.comp (fun _ ↦ abs) fun _ ↦ measurable_abs)
          |>.mul_one_sub_exp_neg_le_integral_sup'_iid
            (fun i ↦ (hasLaw_map measurable_abs.aemeasurable).comp (hlaw i))
            (fun _ ↦ .of_forall fun _ ↦ abs_nonneg _) hint hs0
            (three_div_four_le_mul_measureReal_abs_tail
              (by exact_mod_cast Fintype.card_pos (α := ι)) (le_of_not_ge hlog))

end TauCeti.Probability

section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ} {v w : ℝ≥0}

/-- **The expected maximum of two variables with a centered Gaussian difference.** If `X` is
integrable and `Y - X` has law `N(0, v)`, then `E max (X, Y) = E X + √(v / (2π))`. Nothing else is
assumed on the joint law; `X` and `Y` have the same mean. -/
theorem ProbabilityTheory.HasLaw.integral_max_of_sub_gaussianReal
    (hd : HasLaw (fun ω ↦ Y ω - X ω) (gaussianReal 0 v) P) (hX : Integrable X P) :
    ∫ ω, max (X ω) (Y ω) ∂P = ∫ ω, X ω ∂P + √(v / (2 * π)) := by
  have hD := hd.integrable IsGaussian.integrable_id
  have habs := hd.integral_abs_sub_gaussianReal
  simp only [sub_zero] at habs
  have hmax (ω : Ω) : max (X ω) (Y ω) = X ω + 2⁻¹ * ((Y ω - X ω) + |Y ω - X ω|) := by
    rw [sup_eq_half_smul_add_add_abs_sub' ℝ, smul_eq_mul]
    ring
  simp_rw [hmax]
  rw [integral_add hX ((hD.fun_add hD.abs).const_mul _), integral_const_mul,
    integral_add hD hD.abs, hd.integral_gaussianReal, habs, zero_add,
    show 2 * (v : ℝ) / π = 2 ^ 2 * (v / (2 * π)) by field_simp, sqrt_mul (by positivity),
    sqrt_sq zero_le_two, inv_mul_cancel_left₀ two_ne_zero]

/-- **The expected minimum of two variables with a centered Gaussian difference.** If `X` is
integrable and `Y - X` has law `N(0, v)`, then `E min (X, Y) = E X - √(v / (2π))`. -/
theorem ProbabilityTheory.HasLaw.integral_min_of_sub_gaussianReal
    (hd : HasLaw (fun ω ↦ Y ω - X ω) (gaussianReal 0 v) P) (hX : Integrable X P) :
    ∫ ω, min (X ω) (Y ω) ∂P = ∫ ω, X ω ∂P - √(v / (2 * π)) := by
  have hd' : HasLaw (fun ω ↦ -Y ω - -X ω) (gaussianReal 0 v) P := by
    simpa only [Pi.neg_def, neg_sub, neg_sub_neg, neg_zero] using gaussianReal_neg hd
  have h := hd'.integral_max_of_sub_gaussianReal hX.fun_neg
  simp only [max_neg_neg, integral_neg] at h
  linarith

/-- Two independent centered Gaussian variables of variances `v` and `w` have expected
maximum `√(2 * (v + w) / π) / 2`, even if either variance vanishes. -/
theorem ProbabilityTheory.IndepFun.integral_max_gaussianReal
    (hi : IndepFun X Y P) (hX : HasLaw X (gaussianReal 0 v) P)
    (hY : HasLaw Y (gaussianReal 0 w) P) :
    ∫ ω, max (X ω) (Y ω) ∂P = √(2 * (↑v + ↑w) / π) / 2 := by
  have hd : HasLaw (fun ω ↦ Y ω - X ω) (gaussianReal 0 (w + v)) P := by
    refine ⟨hY.aemeasurable.sub hX.aemeasurable, ?_⟩
    simpa only [sub_eq_add_neg, Pi.add_def, Pi.neg_def, neg_zero, add_zero] using
      gaussianReal_add_gaussianReal_of_indepFun hi.symm.neg_right hY (gaussianReal_neg hX)
  rw [hd.integral_max_of_sub_gaussianReal (hX.integrable IsGaussian.integrable_id),
    hX.integral_gaussianReal, zero_add, NNReal.coe_add, add_comm (w : ℝ),
    show 2 * ((v : ℝ) + w) / π = 2 ^ 2 * ((v + w) / (2 * π)) by field_simp,
    sqrt_mul (by positivity), sqrt_sq zero_le_two, mul_div_cancel_left₀ _ two_ne_zero]

end

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- **The expected maximum of two coordinates** of a centred Gaussian vector with positive
semidefinite covariance `S` is `√((S i i + S j j - 2 S i j) / (2π))`. It depends only on the mean
squared increment `E (x i - x j)² = S i i + S j j - 2 S i j`. -/
theorem integral_max_eval_multivariateGaussian [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (i j : ι) :
    ∫ x, max (x i) (x j) ∂multivariateGaussian 0 S =
      √((S i i + S j j - 2 * S i j) / (2 * π)) := by
  have hlaw := (measurePreserving_eval_sub_eval_multivariateGaussian (m := 0) hS i j).hasLaw
  rw [PiLp.zero_apply, PiLp.zero_apply, sub_zero] at hlaw
  rw [hlaw.integral_max_of_sub_gaussianReal (IsGaussian.integrable_id.eval_piLp i),
    integral_eval_multivariateGaussian, PiLp.zero_apply, zero_add,
    coe_toNNReal _ (hS.add_sub_two_mul_apply_nonneg i j)]

/-- **The expected minimum of two coordinates** of a centred Gaussian vector with positive
semidefinite covariance `S` is the negative of their expected maximum. -/
theorem integral_min_eval_multivariateGaussian [DecidableEq ι] {S : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (i j : ι) :
    ∫ x, min (x i) (x j) ∂multivariateGaussian 0 S =
      -√((S i i + S j j - 2 * S i j) / (2 * π)) := by
  have hlaw := (measurePreserving_eval_sub_eval_multivariateGaussian (m := 0) hS i j).hasLaw
  rw [PiLp.zero_apply, PiLp.zero_apply, sub_zero] at hlaw
  rw [hlaw.integral_min_of_sub_gaussianReal (IsGaussian.integrable_id.eval_piLp i),
    integral_eval_multivariateGaussian, PiLp.zero_apply, zero_sub,
    coe_toNNReal _ (hS.add_sub_two_mul_apply_nonneg i j)]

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

/-- **The expected maximum of two or more independent standard Gaussians** is at least `1 / √π`,
the expected maximum of two of them. -/
theorem inv_sqrt_pi_le_integral_sup'_stdGaussian [Nontrivial ι] :
    (√π)⁻¹ ≤ ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
      ∂stdGaussian (EuclideanSpace ℝ ι) := by
  classical
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  -- The coordinates `x i` and `x j` have increment variance `2`.
  have h := integral_max_eval_multivariateGaussian (Matrix.PosSemidef.one (n := ι) (R := ℝ)) i j
  have h2 : (1 + 1) / (2 * π) = π⁻¹ := by field_simp; norm_num
  simp only [multivariateGaussian_zero_one, Matrix.one_apply_eq, Matrix.one_apply_ne hij, mul_zero,
    sub_zero, h2, sqrt_inv] at h
  have hi (k : ι) : Integrable (fun x : EuclideanSpace ℝ ι ↦ x k) (stdGaussian _) :=
    IsGaussian.integrable_id.eval_piLp k
  rw [← h]
  exact integral_mono ((hi i).sup (hi j)) IsGaussian.integrable_id.sup'_eval_piLp fun x ↦
    max_le (Finset.le_sup' (fun k ↦ x k) (Finset.mem_univ i))
      (Finset.le_sup' (fun k ↦ x k) (Finset.mem_univ j))

/-- **The expected maximum of independent standard Gaussians.** For `n ≥ 1` coordinates, the
expected maximum under the standard Gaussian is at least `√(log n) / 4`. -/
theorem sqrt_log_card_div_le_integral_sup'_stdGaussian [Nonempty ι] :
    √(Real.log (Fintype.card ι)) / 4 ≤
      ∫ x, Finset.univ.sup' Finset.univ_nonempty (fun i ↦ x i)
        ∂stdGaussian (EuclideanSpace ℝ ι) := by
  rcases subsingleton_or_nontrivial ι with hι | hι
  · have hcard : Fintype.card ι = 1 := le_antisymm (Fintype.card_le_one_iff_subsingleton.2 hι)
      Fintype.card_pos
    simpa [hcard] using integral_sup'_stdGaussian_nonneg (ι := ι)
  set s := √(Real.log (Fintype.card ι))
  rcases le_total s (9 / 4) with hs | hs
  · -- Here `s / 4 ≤ 9 / 16 ≤ 1 / √π`, the expected maximum of two coordinates.
    refine le_trans ?_ inv_sqrt_pi_le_integral_sup'_stdGaussian
    have hπ : √π ≤ 16 / 9 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_lt_d2]
    calc s / 4 ≤ (16 / 9)⁻¹ := by linarith
      _ ≤ (√π)⁻¹ := inv_anti₀ (Real.sqrt_pos.2 Real.pi_pos) hπ
  -- Otherwise the expected number of coordinates exceeding `s` is at least `3 / 5`.
  have htail : 3 / 5 ≤ Fintype.card ι * (gaussianReal 0 1).real (Ioi s) := by
    linarith [mul_sqrt_log_le_mul_measureReal_Ioi (m := Fintype.card ι)
      (by exact_mod_cast Fintype.card_pos)]
  have hint : Integrable (fun x : ℝ ↦ x) (gaussianReal 0 1) := IsGaussian.integrable_id
  -- The mean negative part is half the mean modulus `√(2 / π)`.
  have hneg : ∫ x, x⁻ ∂gaussianReal 0 1 ≤ 2 / 5 := by
    have h := integral_abs_eq_two_mul_integral_negPart_add_integral hint
    simp only [integral_abs_gaussianReal, integral_id_gaussianReal, NNReal.coe_one, mul_one,
      add_zero] at h
    linarith [Real.sqrt_two_div_pi_lt_d6]
  have hexp : Real.exp (-(3 / 5)) ≤ 9 / 16 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 5)]
  have h := (iIndepFun_pi (X := fun _ : ι ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id)
    |>.mul_one_sub_exp_neg_sub_integral_negPart_le_integral_sup'_iid
      (fun i ↦ (measurePreserving_eval (fun _ : ι ↦ gaussianReal 0 1) i).hasLaw) hint
      (Real.sqrt_nonneg _) htail
  rw [← map_pi_eq_stdGaussian, integral_map (by fun_prop)
    (Continuous.aestronglyMeasurable (by fun_prop))]
  -- The coordinates `(WithLp.toLp 2 y) i` in the goal and `id (y i)` in `h` both become `y i`.
  simp only
  simp only [id_eq] at h
  refine le_trans ?_ h
  nlinarith [mul_le_mul_of_nonneg_left hexp (by linarith : 0 ≤ s)]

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

/-- The square of a standard circular Gaussian has imaginary part of modulus greater than
`t ≥ 0` with probability at least `exp (-√2 t) / 2`. -/
private theorem exp_neg_sqrt_two_mul_div_two_le_measureReal_abs_im_sq_gt {t : ℝ} (ht : 0 ≤ t) :
    rexp (-(√2 * t)) / 2 ≤ properComplexGaussianScalar.real {z | t < |(z ^ 2).im|} := by
  set ν := properComplexGaussianScalar
  let A : Set ℂ := {z | t < |(z ^ 2).im|}
  have hA : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  -- Rotating by `u = exp (iπ/4)`, with `u² = i`, exchanges the real and imaginary parts of `z²`.
  set u : ℂ := Complex.exp (↑(π / 4) * Complex.I)
  have hu2 : u ^ 2 = Complex.I := by
    rw [← Complex.exp_natCast_mul, show ((2 : ℕ) : ℂ) * (↑(π / 4) * Complex.I) =
      π / 2 * Complex.I by push_cast; ring, Complex.exp_pi_div_two_mul_I]
  have hrot : ν.map (u * ·) = ν :=
    Measure.isStandardGaussianLaw_properComplexGaussianScalar.map_const_mul
      (Complex.norm_exp_ofReal_mul_I (π / 4))
  have hre : ν.real {z | t < |(z ^ 2).re|} = ν.real A := by
    conv_rhs => rw [← hrot]
    rw [map_measureReal_apply (by fun_prop) hA]
    congr 1
    ext z
    simp [A, mul_pow, hu2]
  -- If both parts of `w = z²` are at most `t` in modulus, then `|z|⁴ = |w|² ≤ 2t²`.
  have hcover : {z : ℂ | √(√2 * t) < ‖z‖} ⊆ A ∪ {z | t < |(z ^ 2).re|} := by
    intro z hz
    by_contra h
    simp only [A, mem_union, mem_ofPred_eq, not_or, not_lt, abs_le] at h hz
    have hsq : 2 * t ^ 2 < ‖z ^ 2‖ ^ 2 := by
      have := pow_lt_pow_left₀ (norm_pow z 2 ▸ lt_sq_of_sqrt_lt hz) (by positivity) two_ne_zero
      rwa [mul_pow, Real.sq_sqrt zero_le_two] at this
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    nlinarith [mul_nonneg (sub_nonneg.2 h.2.2) (neg_le_iff_add_nonneg.1 h.2.1),
      mul_nonneg (sub_nonneg.2 h.1.2) (neg_le_iff_add_nonneg.1 h.1.1)]
  -- The modulus squared of `z` has the rate-one exponential law.
  calc rexp (-(√2 * t)) / 2 = ν.real {z | √(√2 * t) < ‖z‖} / 2 := by
        rw [measureReal_norm_gt_properComplexGaussianScalar (Real.sqrt_nonneg _),
          Real.sq_sqrt (by positivity)]
    _ ≤ (ν.real A + ν.real {z | t < |(z ^ 2).re|}) / 2 := by
        gcongr
        exact (measureReal_mono hcover).trans (measureReal_union_le _ _)
    _ = ν.real A := by rw [hre]; ring

/-- **Product tail of two independent standard Gaussians.** For independent standard real
Gaussians `g` and `g'`, the product `g g'` has modulus greater than `t ≥ 0` with probability at
least `exp (-√2 t) / 2`. -/
theorem exp_neg_sqrt_two_mul_div_two_le_measureReal_abs_mul_gt_gaussianReal {t : ℝ}
    (ht : 0 ≤ t) :
    rexp (-(√2 * t)) / 2 ≤
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).real {x : ℝ × ℝ | t < |x.1 * x.2|} := by
  -- The pair `√2 (Re z, Im z)` has the product law, and its product is `Im (z²)`.
  have hlaw : properComplexGaussianScalar.map (fun z ↦ (√2 * z.re, √2 * z.im)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    rw [← (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq,
      ← map_finTwo_sqrt_two_re_im_properComplexGaussianScalar,
      Measure.map_map (by fun_prop) (by fun_prop)]
    -- `finTwoArrow` sends the vector `![a, b]` to the pair `(a, b)`.
    simp only [MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo, MeasurableEquiv.coe_mk,
      piFinTwoEquiv_apply, Function.comp_def, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  rw [← hlaw, map_measureReal_apply (by fun_prop)
    (measurableSet_lt measurable_const (by fun_prop))]
  convert exp_neg_sqrt_two_mul_div_two_le_measureReal_abs_im_sq_gt ht using 2
  refine Set.ext fun z ↦ ?_
  have hz : √2 * z.re * (√2 * z.im) = z.re * z.im + z.im * z.re := by
    linear_combination z.re * z.im * hs2
  simp only [mem_preimage, mem_ofPred_eq, pow_two, Complex.mul_im, hz]

end TauCeti.Probability

namespace ProbabilityTheory.iIndepFun

open TauCeti.Probability

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
  {P : Measure Ω} {Z : ι → Ω → ℝ × ℝ}

/-- The law of the modulus of a product of two independent standard Gaussians exceeds each
`s ≥ 0` with probability at least `exp (-√2 s) / 2`. -/
private theorem exp_neg_sqrt_two_mul_div_two_le_measureReal_Ioi_map_abs_mul {s : ℝ}
    (hs : 0 ≤ s) :
    1 / 2 * rexp (-(√2 * s)) ≤ (((gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (fun x : ℝ × ℝ ↦ |x.1 * x.2|)).real (Ioi s) := by
  rw [one_div_mul_eq_div, map_measureReal_apply (by fun_prop) measurableSet_Ioi]
  exact exp_neg_sqrt_two_mul_div_two_le_measureReal_abs_mul_gt_gaussianReal hs

/-- The maximum of `N` independent moduli of products of two independent standard Gaussians is
at most `t` with probability at most `exp (-N exp (-√2 t) / 2)`. -/
theorem measureReal_sup'_abs_mul_le_le_exp_gaussianReal (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P) (t : ℝ) :
    P.real {ω | Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ |(Z i ω).1 * (Z i ω).2|) ≤ t} ≤
      rexp (-(Fintype.card ι * rexp (-(√2 * t)) / 2)) := by
  refine ((hindep.comp (fun _ x ↦ |x.1 * x.2|) (fun _ ↦ by fun_prop))
    |>.measureReal_setOf_max_le_le_exp_of_tail
      (fun i ↦ (hasLaw_map (X := fun x : ℝ × ℝ ↦ |x.1 * x.2|) (by fun_prop)).fun_comp (hlaw i))
      (fun _ ↦ .of_forall fun _ ↦ abs_nonneg _)
      (fun _ ↦ exp_neg_sqrt_two_mul_div_two_le_measureReal_Ioi_map_abs_mul) t).trans_eq ?_
  ring_nf

/-- **Maxima of products of real Gaussians.** The expected largest modulus of `N` independent
products of two independent standard real Gaussians is at least `log N / (2e)`. -/
theorem log_card_div_le_integral_sup'_abs_mul_gaussianReal (hindep : iIndepFun Z P)
    (hlaw : ∀ i, HasLaw (Z i) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P) :
    Real.log (Fintype.card ι) / (2 * rexp 1) ≤
      ∫ ω, Finset.univ.sup' Finset.univ_nonempty
        (fun i ↦ |(Z i ω).1 * (Z i ω).2|) ∂P := by
  have hi := ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).abs
  have hpair : Integrable (fun x : ℝ × ℝ ↦ |x.1 * x.2|)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa only [abs_mul, id_eq] using hi.mul_prod hi
  -- `exp (-1/2) ≤ 2/3`, `√2 < 3/2` and `e ≥ 9/4` give `√2 / (2e) ≤ 1/3 ≤ 1 - exp (-1/2)`.
  have he : √2 / (2 * rexp 1) ≤ 1 - rexp (-(1 / 2)) := by
    have h1 : 3 / 2 ≤ rexp (1 / 2) := by linarith [Real.add_one_le_exp (1 / 2 : ℝ)]
    have h2 : rexp (-(1 / 2)) ≤ 2 / 3 := by
      rw [Real.exp_neg]
      calc (rexp (1 / 2))⁻¹ ≤ (3 / 2)⁻¹ := inv_anti₀ (by norm_num) h1
        _ = 2 / 3 := by norm_num
    have h4 : √2 / (2 * rexp 1) ≤ 1 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.exp_one_gt_d9, Real.sqrt_two_lt_three_halves]
    linarith
  calc _ = Real.log (Fintype.card ι) / √2 * (√2 / (2 * rexp 1)) := by field_simp
    _ ≤ Real.log (Fintype.card ι) / √2 * (1 - rexp (-(1 / 2))) := by gcongr
    _ ≤ _ := (hindep.comp (fun _ x ↦ |x.1 * x.2|) (fun _ ↦ by fun_prop))
      |>.log_card_div_mul_one_sub_exp_le_integral_max_of_tail
        (fun i ↦ (hasLaw_map (X := fun x : ℝ × ℝ ↦ |x.1 * x.2|) (by fun_prop)).fun_comp (hlaw i))
        (fun _ ↦ .of_forall fun _ ↦ abs_nonneg _)
        ((integrable_map_measure (by fun_prop) (by fun_prop)).2 hpair)
        (by positivity) (fun _ ↦ exp_neg_sqrt_two_mul_div_two_le_measureReal_Ioi_map_abs_mul)

end ProbabilityTheory.iIndepFun
