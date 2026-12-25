/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Stable.LevyMeasure.Triplet
public import TauCeti.Probability.Distributions.Stable.Tails
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.PowSubExp
import TauCeti.MeasureTheory.Group.Convolution.Tail
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Moments
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.InfinitelyDivisible.Existence
import TauCeti.Probability.InfinitelyDivisible.Poisson
import TauCeti.Probability.InfinitelyDivisible.TailConvergence
import TauCeti.Probability.InfinitelyDivisible.Gaussian
import TauCeti.Probability.Moments.PowerTail
import TauCeti.Probability.Distributions.Stable.Asymptotics

/-!
# Attraction to stable laws through power tails

Let `X 0, X 1, …` be independent identically distributed real random variables whose tails are
asymptotic to a power law of index `α ∈ (0, 2)`:

`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)`, `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` as `x → ∞`,

where `C_α = Γ(α) sin(π α / 2) / π` is `TauCeti.Probability.stableTailConstant α` and `s > 0`. Any
pair of nonnegative limits which are not both zero has this form, with `|β| ≤ 1`
(`TauCeti.Probability.exists_rpow_mul_one_add_eq_and_one_sub_eq`). Then
`(X 0 + ⋯ + X (n - 1) - b n) / n ^ (1 / α)` converges in distribution to the stable law
`stableMeasure α β s m`, for suitable centering constants `b n`.

The centering is through the truncated means `E[X 0; |X 0| ≤ n ^ (1 / α)]`, which exist for every
`α`, and the location `m` of the limit is read off from the drift of its Lévy–Khintchine triplet.
This covers all indices in `(0, 2)` at once, including `α = 1` with unbalanced tails, `β ≠ 0`. In
that case the truncated means grow like a multiple of `log n`, the centering `b n` like a multiple
of `n log n`, and the location of the limit involves Euler's constant.

At index one the statement includes `s = 0`, the weak law of large numbers of Kolmogorov and Feller:
if `x P(|X 0| > x) → 0`, then `(X 0 + ⋯ + X (n - 1)) / n - E[X 0; |X 0| ≤ n]` tends to `0` in
distribution.

## Proof

Let `μ` be the law of `X 0`, with characteristic function `φ`, and `a n = n ^ (1 / α)`. The
compound Poisson law with jump measure `n` times the law of `X 0 / a n`, shifted by `-b n / a n`,
has characteristic function `exp (n (φ(t / a n) - 1) - i t b n / a n)`. Its Lévy measure gives
`(x, ∞)` the mass `n P(X 0 > x a n)`, which tends to `C_α s ^ α (1 + β) x ^ (-α)`, the mass given by
the Lévy measure of the limit law. The criterion `TauCeti.tendsto_of_tendsto_levyMeasure_tails`
then gives the convergence of these compound Poisson laws. Finally `φ(t / a n) ^ n` and
`exp (n (φ(t / a n) - 1))` differ by at most `2 n ‖φ(t / a n) - 1‖ ^ 2`, which tends to zero because
`X 0` has absolute moments of all orders less than `α`.

## Main results

* `ProbabilityTheory.iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails`: the
  convergence theorem for `0 < α < 2`.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails_one`: the case
  `α = 1`, with an explicit location, and the weak law of large numbers.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Chapter II, §6.
* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, Addison-Wesley, 1954, §35.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped NNReal Topology ENNReal

namespace TauCeti.Probability

variable {α β m : ℝ} {s : ℝ≥0} {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- The triplet of the compound Poisson law with jump measure `n • law (X / a)`, shifted by
`-b / a`, where `X` has law `μ`. -/
private noncomputable def rowTriplet (μ : Measure ℝ) [IsProbabilityMeasure μ] (n : ℕ) (a b : ℝ) :
    LevyTriplet :=
  { LevyTriplet.compoundPoisson ((n : ℝ≥0) • μ.map (· / a)) with
    drift := (n * ∫ x, truncate a x ∂μ - b) / a }

private theorem rowTriplet_drift (n : ℕ) (a b : ℝ) :
    (rowTriplet μ n a b).drift = (n * ∫ x, truncate a x ∂μ - b) / a := rfl

private theorem rowTriplet_gaussVar (n : ℕ) (a b : ℝ) : (rowTriplet μ n a b).gaussVar = 0 := by
  simp [rowTriplet]

/-- The exponent of `rowTriplet μ n a b`, in terms of the characteristic function of `μ`. -/
private theorem exponent_rowTriplet {n : ℕ} {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    (rowTriplet μ n a b).exponent t =
      n * (charFun μ (t / a) - 1) - (b / a * t : ℂ) * Complex.I := by
  have : IsProbabilityMeasure (μ.map (· / a)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have h := LevyTriplet.exponent_compoundPoisson_smul n (μ.map (· / a)) t
  have hdrift : ∫ x, truncate 1 x ∂((n : ℝ≥0) • μ.map (· / a)) =
      n * (∫ x, truncate a x ∂μ) / a := by
    rw [integral_smul_nnreal_measure, integral_map (by fun_prop) (by fun_prop)]
    simp only [div_eq_inv_mul, truncate_mul, abs_inv, abs_of_pos ha, inv_inv, mul_one,
      integral_const_mul]
    rw [NNReal.smul_def, NNReal.coe_natCast, smul_eq_mul]
    ring
  have hφ : charFun (μ.map (· / a)) t = charFun μ (t / a) := by
    simp only [div_eq_inv_mul]
    rw [charFun_map_mul]
  rw [LevyTriplet.exponent_def, LevyTriplet.compoundPoisson_drift, hdrift, hφ] at h
  rw [LevyTriplet.exponent_def]
  simp only [rowTriplet]
  rw [← eq_sub_iff_add_eq'] at h
  rw [h]
  push_cast
  ring

/-- The Lévy measure of `rowTriplet μ n a b` on a set `A` that does not contain `0`. -/
private theorem levyMeasure_real_rowTriplet (n : ℕ) (a b : ℝ) {A : Set ℝ}
    (hA : MeasurableSet A) (h0 : (0 : ℝ) ∉ A) :
    (rowTriplet μ n a b).levyMeasure.real A = n * μ.real ((· / a) ⁻¹' A) := by
  simp only [rowTriplet, LevyTriplet.compoundPoisson_levyMeasure]
  rw [measureReal_restrict_apply hA, inter_eq_left.2 (subset_compl_singleton_iff.2 h0),
    measureReal_nnreal_smul_apply, map_measureReal_apply (by fun_prop) hA]
  simp

/-- If `μ` has absolute moments of all orders `p ∈ (0, α)`, where `0 < α < 2`, and `φ` is its
characteristic function, then `n ‖φ(t / n ^ (1 / α)) - 1‖ ^ 2 → 0`: a moment of an order
`p ∈ (α / 2, 1]`, `p < α`, bounds the left side by a multiple of `n ^ (1 - 2 p / α)`. -/
private theorem tendsto_natCast_mul_sq_norm_charFun_sub_one (hα : α ∈ Ioo 0 2)
    (hint : ∀ p, 0 < p → p < α → Integrable (fun x ↦ |x| ^ p) μ) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ 2 * n * ‖charFun μ (t / (n : ℝ) ^ α⁻¹) - 1‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨hα0, hα2⟩ := hα
  obtain ⟨p, hp, hp'⟩ := exists_between (lt_min (by linarith : α / 2 < α) (by linarith : α / 2 < 1))
  have hp0 : 0 < p := by linarith
  obtain ⟨hpα, hp1⟩ := lt_min_iff.1 hp'
  set M := ∫ x, |x| ^ p ∂μ
  have hexp : 0 < 2 * p / α - 1 := by rw [sub_pos, one_lt_div hα0]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ 2 * (2 * |t| ^ p * M) ^ 2 * (n : ℝ) ^ (-(2 * p / α - 1)))
      atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hexp).comp tendsto_natCast_atTop_atTop).const_mul
      (2 * (2 * |t| ^ p * M) ^ 2)
  refine squeeze_zero' (.of_forall fun n ↦ by positivity) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h := norm_charFun_sub_measureReal_univ_le_rpow hp0.le hp1.le (hint p hp0 hpα)
    (t / (n : ℝ) ^ α⁻¹)
  rw [probReal_univ, Complex.ofReal_one] at h
  have hpow : |t / (n : ℝ) ^ α⁻¹| ^ p = |t| ^ p * (n : ℝ) ^ (-(p / α)) := by
    rw [abs_div, abs_of_pos (rpow_pos_of_pos hn' _), div_rpow (abs_nonneg t) (by positivity),
      ← rpow_mul hn'.le, rpow_neg hn'.le, div_eq_mul_inv, inv_mul_eq_div]
  have hn2 : (n : ℝ) * ((n : ℝ) ^ (-(p / α))) ^ 2 = (n : ℝ) ^ (-(2 * p / α - 1)) := by
    rw [← rpow_mul_natCast hn'.le]
    nth_rw 1 [← rpow_one (n : ℝ)]
    rw [← rpow_add hn']
    congr 1
    push_cast
    ring
  calc 2 * (n : ℝ) * ‖charFun μ (t / (n : ℝ) ^ α⁻¹) - 1‖ ^ 2
      ≤ 2 * n * (2 * |t / (n : ℝ) ^ α⁻¹| ^ p * M) ^ 2 := by gcongr
    _ = 2 * (2 * |t| ^ p * M) ^ 2 * (n * ((n : ℝ) ^ (-(p / α))) ^ 2) := by rw [hpow]; ring
    _ = _ := by rw [hn2]

/-- Let `A x`, `x > 0`, be measurable sets without `0` such that dilation by `a > 0` maps `A x` to
`A (x a)`. If `x ^ α μ(A x) → c` as `x → ∞`, then the masses of `A x` under the Lévy measures of the
triplets `rowTriplet μ n (n ^ (1 / α)) (b n)` tend to `c x ^ (-α)`. -/
private theorem tendsto_levyMeasure_real_rowTriplet {A : ℝ → Set ℝ} {c : ℝ} (hα : 0 < α)
    (hA : ∀ x, MeasurableSet (A x)) (h0 : ∀ x > 0, 0 ∉ A x)
    (hdil : ∀ x, ∀ a > 0, (· / a) ⁻¹' A x = A (x * a))
    (h : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (A x)) atTop (𝓝 c)) (b : ℕ → ℝ) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ (rowTriplet μ n ((n : ℝ) ^ α⁻¹) (b n)).levyMeasure.real (A x)) atTop
      (𝓝 (c * x ^ (-α))) := by
  refine ((h.mul_comp_mul_rpow_inv hα hx).comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [Function.comp_apply, levyMeasure_real_rowTriplet n _ _ (hA x) (h0 x hx),
    hdil x _ (by positivity)]

/-- If both tails of `μ` are of order `x ^ (-α)` at infinity, then the absolute tails of the Lévy
measures of the triplets `rowTriplet μ n (n ^ (1 / α)) (b n)` are at most `C x ^ (-α)`, for all
`x > 0` and `n ≥ 1` and a constant `C`. -/
private theorem exists_levyMeasure_real_rowTriplet_abs_gt_le {c₁ c₂ : ℝ} (hα : 0 < α)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c₁))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop (𝓝 c₂)) (b : ℕ → ℝ) :
    ∃ C, ∀ n > 0, ∀ x > 0,
      (rowTriplet μ n ((n : ℝ) ^ α⁻¹) (b n)).levyMeasure.real {y | x < |y|} ≤ C * x ^ (-α) := by
  have hneg (x : ℝ) : (μ.map Neg.neg).real (Ioi x) = μ.real (Iio (-x)) := by
    rw [map_measureReal_apply measurable_neg measurableSet_Ioi]
    simp
  obtain ⟨C₁, hC₁⟩ := Measure.exists_rpow_mul_real_Ioi_le μ hα.le hright
  obtain ⟨C₂, hC₂⟩ := Measure.exists_rpow_mul_real_Ioi_le (μ.map Neg.neg) hα.le
    (by simpa only [hneg])
  refine ⟨C₁ + C₂, fun n hn x hx ↦ ?_⟩
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have ha : 0 < (n : ℝ) ^ α⁻¹ := by positivity
  -- Bounds for `y ^ α μ(A y)` at `y = x n ^ (1 / α)` are bounds for `n x ^ α μ(A y)`.
  have hscale {C u : ℝ} (h : (x * (n : ℝ) ^ α⁻¹) ^ α * u ≤ C) : n * u ≤ C * x ^ (-α) := by
    rw [mul_rpow hx.le ha.le, rpow_inv_rpow hn'.le hα.ne', mul_assoc] at h
    rwa [rpow_neg hx.le, ← div_eq_mul_inv, le_div_iff₀' (rpow_pos_of_pos hx α)]
  have h₁ := hscale (hC₁ _ (mul_pos hx ha))
  have h₂ := hscale (hC₂ _ (mul_pos hx ha))
  rw [hneg] at h₂
  rw [LevyTriplet.measureReal_abs_gt_eq_add _ hx, add_mul,
    levyMeasure_real_rowTriplet n _ _ measurableSet_Ioi (by simpa using hx.le),
    levyMeasure_real_rowTriplet n _ _ measurableSet_Iio (by simpa using hx.le)]
  refine add_le_add (le_of_eq_of_le ?_ h₁) (le_of_eq_of_le ?_ h₂) <;> congr 2 <;> ext y
  · simp [lt_div_iff₀ ha]
  · simp [div_lt_iff₀ ha]

/-- If `x ^ α μ(x, ∞)` and `x ^ α μ(-∞, -x)` have finite limits, which may be `0`, then `μ` has
absolute moments of all orders `p ∈ (0, α)`. The threshold for nonzero limits is applied to the sum
of `μ` and a stable law. -/
private theorem integrable_abs_rpow_of_tendsto_tails {c₁ c₂ p : ℝ} (hα : α ∈ Ioo 0 2)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c₁))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop (𝓝 c₂)) (hp : 0 < p)
    (hpα : p < α) : Integrable (fun x ↦ |x| ^ p) μ := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have : IsProbabilityMeasure (stableMeasure α 0 1 0) :=
    isProbabilityMeasure_stableMeasure_iff.2 ⟨Ioo_subset_Ioc_self hα, h0⟩
  have hR := hright.add (tendsto_rpow_mul_stableMeasure_real_Ioi (s := 1) (m := 0) hα h0)
  have hL := hleft.add (tendsto_rpow_mul_stableMeasure_real_Iio_neg (s := 1) (m := 0) hα h0)
  have hc₁ : 0 ≤ c₁ := ge_of_tendsto hright <| (eventually_ge_atTop 0).mono fun x hx ↦ by positivity
  have hc₂ : 0 ≤ c₂ := ge_of_tendsto hleft <| (eventually_ge_atTop 0).mono fun x hx ↦ by positivity
  have hC := stableTailConstant_pos hα
  have hadd (A : Set ℝ) : (μ + stableMeasure α 0 1 0).real A =
      μ.real A + (stableMeasure α 0 1 0).real A := measureReal_add_apply
  simp only [← mul_add, ← hadd] at hR hL
  refine ((integrable_abs_rpow_iff_of_tendsto_tails (μ := μ + stableMeasure α 0 1 0)
    aemeasurable_id' hp ?_ hR hL).2 hpα).left_of_add_measure
  simp only [NNReal.coe_one, one_rpow, mul_one, add_zero, sub_zero]
  positivity

section PowerTails

variable {c₁ c₂ : ℝ} {ν₀ : Measure ℝ} [IsProbabilityMeasure ν₀] {T₀ : LevyTriplet}
  (hα : α ∈ Ioo 0 2) (hT₀ : HasLevyTriplet ν₀ T₀) (hg : T₀.gaussVar = 0)
  (hR : ∀ x > 0, T₀.levyMeasure.real (Ioi x) = c₁ * x ^ (-α))
  (hL : ∀ x > 0, T₀.levyMeasure.real (Iio (-x)) = c₂ * x ^ (-α))

include hα hT₀ hg hR hL

/-- If the tails of `μ` have the power-law constants of the tails of `T₀.levyMeasure`, then the
compound Poisson laws with triplets `rowTriplet μ n (n ^ (1 / α)) (b n)` converge to the law with
triplet `T₀`, stated for their characteristic functions. -/
private theorem tendsto_exp_exponent_rowTriplet
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c₁))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop (𝓝 c₂)) {b : ℕ → ℝ}
    (hb : Tendsto (fun n : ℕ ↦ (n * ∫ x, truncate ((n : ℝ) ^ α⁻¹) x ∂μ - b n) / (n : ℝ) ^ α⁻¹)
      atTop (𝓝 T₀.drift)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ Complex.exp ((rowTriplet μ n ((n : ℝ) ^ α⁻¹) (b n)).exponent t)) atTop
      (𝓝 (charFun ν₀ t)) := by
  choose κ _ hκ using
    fun n : ℕ ↦ (rowTriplet μ n ((n : ℝ) ^ α⁻¹) (b n)).exists_hasLevyTriplet
  have hκp (n : ℕ) : IsProbabilityMeasure (κ n) := (hκ n).isProbabilityMeasure
  suffices Tendsto (β := ProbabilityMeasure ℝ) (fun n ↦ ⟨κ n, hκp n⟩) atTop
      (𝓝 ⟨ν₀, inferInstance⟩) from
    ((ProbabilityMeasure.tendsto_iff_tendsto_charFun.1 this) t).congr fun n ↦ (hκ n).charFun_eq t
  obtain ⟨C, hC⟩ := exists_levyMeasure_real_rowTriplet_abs_gt_le hα.1 hright hleft b
  refine tendsto_of_tendsto_levyMeasure_tails hκ hT₀ (fun x hx ↦ ?_) (fun x hx ↦ ?_) hα.2
    ((eventually_gt_atTop 0).mono fun n hn x hx ↦ hC n hn x hx.1)
    (by simp [rowTriplet_gaussVar, hg]) (by simpa only [rowTriplet_drift] using hb)
  · rw [hR x hx]
    exact tendsto_levyMeasure_real_rowTriplet hα.1 (fun _ ↦ measurableSet_Ioi)
      (fun x hx ↦ by simpa using hx.le) (fun x a ha ↦ by ext y; simp [lt_div_iff₀ ha]) hright b hx
  · rw [hL x hx]
    exact tendsto_levyMeasure_real_rowTriplet (A := fun x ↦ Iio (-x)) hα.1
      (fun _ ↦ measurableSet_Iio) (fun x hx ↦ by simpa using hx.le)
      (fun x a ha ↦ by ext y; simp [div_lt_iff₀ ha]) hleft b hx

/-- The convergence theorem for characteristic functions: `μ` is the law of one summand, and the
left side is the characteristic function of `(X 0 + ⋯ + X (n - 1) - b n) / n ^ (1 / α)`. -/
private theorem tendsto_charFun_pow_of_tendsto_tails
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Ioi x)) atTop (𝓝 c₁))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * μ.real (Iio (-x))) atTop (𝓝 c₂)) {b : ℕ → ℝ}
    (hb : Tendsto (fun n : ℕ ↦ (n * ∫ x, truncate ((n : ℝ) ^ α⁻¹) x ∂μ - b n) / (n : ℝ) ^ α⁻¹)
      atTop (𝓝 T₀.drift)) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ Complex.exp (-(b n / ((n : ℝ) ^ α⁻¹ : ℝ) * t) * Complex.I) *
      charFun μ (t / (n : ℝ) ^ α⁻¹) ^ n) atTop (𝓝 (charFun ν₀ t)) := by
  refine (tendsto_iff_of_dist ?_).1
    (tendsto_exp_exponent_rowTriplet hα hT₀ hg hR hL hright hleft hb t)
  refine squeeze_zero' (.of_forall fun _ ↦ dist_nonneg) ?_
    (tendsto_natCast_mul_sq_norm_charFun_sub_one (μ := μ) hα
      (fun p ↦ integrable_abs_rpow_of_tendsto_tails hα hright hleft) t)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hsplit : Complex.exp ((rowTriplet μ n ((n : ℝ) ^ α⁻¹) (b n)).exponent t) =
      Complex.exp (-(b n / ((n : ℝ) ^ α⁻¹ : ℝ) * t) * Complex.I) *
        Complex.exp (n * (charFun μ (t / (n : ℝ) ^ α⁻¹) - 1)) := by
    rw [exponent_rowTriplet (by positivity), ← Complex.exp_add, neg_mul, neg_add_eq_sub]
  rw [hsplit, dist_comm, dist_eq_norm, ← mul_sub, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
    (Complex.norm_pow_sub_exp_natCast_mul_sub_one_le (norm_charFun_le_one _) n)
  simp [Complex.norm_exp]

/-- The convergence theorem for random variables, with the limit given by its triplet. -/
private theorem tendstoInDistribution_of_tendsto_tails {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop (𝓝 c₁))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop (𝓝 c₂)) {b : ℕ → ℝ}
    (hb : Tendsto (fun n : ℕ ↦ (n * ∫ ω, truncate ((n : ℝ) ^ α⁻¹) (X 0 ω) ∂P - b n) /
      (n : ℝ) ^ α⁻¹) atTop (𝓝 T₀.drift)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (∑ i ∈ Finset.range n, X i ω - b n) / (n : ℝ) ^ α⁻¹) atTop id (fun _ ↦ P) ν₀ := by
  have hX (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  have := (Measure.isProbabilityMeasure_map_iff (hX 0)).2 inferInstance
  refine (tendstoInDistribution_iff_tendsto_charFun (fun n ↦ by fun_prop) aemeasurable_id).2
    fun t ↦ ?_
  simp only [Measure.map_id, hindep.charFun_map_sum_range_sub_div hident]
  refine tendsto_charFun_pow_of_tendsto_tails hα hT₀ hg hR hL ?_ ?_ ?_ t
  · simpa only [map_measureReal_apply_of_aemeasurable (hX 0) measurableSet_Ioi, preimage,
      mem_Ioi] using hright
  · simpa only [map_measureReal_apply_of_aemeasurable (hX 0) measurableSet_Iio, preimage,
      mem_Iio] using hleft
  · simpa only [integral_map (hX 0) (Real.measurable_truncate _).aestronglyMeasurable] using hb

end PowerTails

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

variable {α β m κ : ℝ} {s : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- **Domains of attraction of stable laws through power tails.** Let `X 0, X 1, …` be independent
identically distributed real random variables with
`x ^ α P(X 0 > x) → C_α s ^ α (1 + β)` and `x ^ α P(X 0 < -x) → C_α s ^ α (1 - β)` as `x → ∞`, where
`0 < α < 2`, `s ≠ 0` and `C_α = stableTailConstant α`. Write `a n = n ^ (1 / α)`, and let `b n` be
centering constants for which `(n E[X 0; |X 0| ≤ a n] - b n) / a n` converges to the drift of the
Lévy–Khintchine triplet of `stableMeasure α β s m`. Then
`(X 0 + ⋯ + X (n - 1) - b n) / a n` converges in distribution to `stableMeasure α β s m`.

The hypothesis on `b` holds for `b n = n E[X 0; |X 0| ≤ a n] - a n D`, with `D` the drift, so
centering constants always exist. For `α = 1` the drift is explicit; see
`ProbabilityTheory.iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails_one`. -/
theorem iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hα : α ∈ Ioo 0 2) (hs : s ≠ 0)
    [IsProbabilityMeasure P] [IsProbabilityMeasure (stableMeasure α β s m)]
    (hright : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | x < X 0 ω}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 + β))))
    (hleft : Tendsto (fun x : ℝ ↦ x ^ α * P.real {ω | X 0 ω < -x}) atTop
      (𝓝 (stableTailConstant α * (s : ℝ) ^ α * (1 - β)))) {b : ℕ → ℝ}
    (hb : Tendsto (fun n : ℕ ↦ (n * ∫ ω, truncate ((n : ℝ) ^ α⁻¹) (X 0 ω) ∂P - b n) /
      (n : ℝ) ^ α⁻¹) atTop
      (𝓝 ((stableLevyTriplet α β).mapAffine (NNReal.coe_ne_zero.2 hs) m).drift)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (∑ i ∈ Finset.range n, X i ω - b n) / (n : ℝ) ^ α⁻¹)
      atTop id (fun _ ↦ P) (stableMeasure α β s m) := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hs)
  have hβ : |β| ≤ 1 := (isProbabilityMeasure_stableMeasure_iff.1 ‹_›).2
  refine tendstoInDistribution_of_tendsto_tails hα (hasLevyTriplet_stableMeasure hα hβ hs m)
    (by rw [LevyTriplet.mapAffine_gaussVar, stableLevyTriplet_gaussVar, mul_zero])
    (fun x hx ↦ ?_) (fun x hx ↦ ?_) hindep hident hright hleft hb
  · rw [LevyTriplet.mapAffine_levyMeasure, stableLevyTriplet_levyMeasure,
      measureReal_map_mul_stableLevyMeasure_Ioi hα hβ hs' hx]
  · rw [LevyTriplet.mapAffine_levyMeasure, stableLevyTriplet_levyMeasure,
      measureReal_map_mul_stableLevyMeasure_Iio hα hβ hs' hx]

/-- **Domains of attraction at index one.** Let `X 0, X 1, …` be independent identically distributed
real random variables with `x P(X 0 > x) → s (1 + β) / π` and `x P(X 0 < -x) → s (1 - β) / π` as
`x → ∞`, where `s ≥ 0`, and let `b n` be such that `E[X 0; |X 0| ≤ n] - b n / n → κ`. Then
`(X 0 + ⋯ + X (n - 1) - b n) / n` converges in distribution to the stable law of index one, skewness
`β`, scale `s` and location `κ + (2 / π) β s (1 - γ + log s)`, where `γ` is Euler's constant.

For `s = 0` this is the **weak law of large numbers of Kolmogorov and Feller**: if
`x P(|X 0| > x) → 0`, then the limit is the constant `κ`. -/
theorem iIndepFun.tendstoInDistribution_stableMeasure_of_tendsto_tails_one
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    [IsProbabilityMeasure P]
    [IsProbabilityMeasure
      (stableMeasure 1 β s (κ + 2 / π * β * s * (1 - eulerMascheroniConstant + log s)))]
    (hright : Tendsto (fun x : ℝ ↦ x * P.real {ω | x < X 0 ω}) atTop (𝓝 (s * (1 + β) / π)))
    (hleft : Tendsto (fun x : ℝ ↦ x * P.real {ω | X 0 ω < -x}) atTop (𝓝 (s * (1 - β) / π)))
    {b : ℕ → ℝ} (hb : Tendsto (fun n : ℕ ↦ ∫ ω, truncate n (X 0 ω) ∂P - b n / n) atTop (𝓝 κ)) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / n)
      atTop id (fun _ ↦ P)
      (stableMeasure 1 β s (κ + 2 / π * β * s * (1 - eulerMascheroniConstant + log s))) := by
  have hβ : |β| ≤ 1 := (isProbabilityMeasure_stableMeasure_iff.1 ‹_›).2
  have hα : (1 : ℝ) ∈ Ioo 0 2 := ⟨one_pos, one_lt_two⟩
  have hb' : Tendsto (fun n : ℕ ↦ (n * ∫ ω, truncate ((n : ℝ) ^ (1 : ℝ)⁻¹) (X 0 ω) ∂P - b n) /
      (n : ℝ) ^ (1 : ℝ)⁻¹) atTop (𝓝 κ) := by
    refine hb.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
    simp only [inv_one, rpow_one]
    field_simp
  rcases eq_or_ne s 0 with rfl | hs
  · -- The limit is the Dirac mass at `κ`, with triplet `(κ, 0, 0)`.
    have hT₀ : HasLevyTriplet (stableMeasure 1 β 0 (κ + 2 / π * β * (0 : ℝ≥0) *
        (1 - eulerMascheroniConstant + log (0 : ℝ≥0)))) (LevyTriplet.gaussian κ 0) := by
      rw [stableMeasure_zero_scale (Ioo_subset_Ioc_self hα) hβ, NNReal.coe_zero, mul_zero, zero_mul,
        add_zero, ← gaussianReal_zero_var]
      exact hasLevyTriplet_gaussianReal κ 0
    have h := tendstoInDistribution_of_tendsto_tails (c₁ := 0) (c₂ := 0) (b := b) hα hT₀ (by simp)
      (by simp) (by simp) hindep hident (by simpa using hright) (by simpa using hleft)
      (by simpa only [LevyTriplet.gaussian_drift] using hb')
    simpa only [inv_one, rpow_one] using h
  have h := hindep.tendstoInDistribution_stableMeasure_of_tendsto_tails (α := 1) (β := β)
    (m := κ + 2 / π * β * s * (1 - eulerMascheroniConstant + log s)) (b := b) hident hα hs ?_ ?_ ?_
  · simpa only [inv_one, rpow_one] using h
  · simpa only [rpow_one, stableTailConstant_one, inv_mul_eq_div, div_mul_eq_mul_div] using hright
  · simpa only [rpow_one, stableTailConstant_one, inv_mul_eq_div, div_mul_eq_mul_div] using hleft
  · rw [mapAffine_stableLevyTriplet_one_drift hβ hs]
    exact hb'.trans_eq (congrArg 𝓝 (by ring))

end ProbabilityTheory
