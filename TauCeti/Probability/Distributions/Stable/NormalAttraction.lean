/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.InfinitelyDivisible.Stable
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Moments
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Stable.PDF
import TauCeti.Probability.Independence.CharacteristicFunction

/-!
# Normal attraction to a stable law

A law on `ℝ` with characteristic function `φ` is attracted to the stable law
`ν = stableMeasure α β s m` with the pure power norming `a n = n ^ (1 / α)` as soon as `φ` agrees
with the characteristic function `ψ` of `ν` to first order at the origin:

`φ(t) - ψ(t) = o(|t| ^ α)` as `t → 0`.

Indeed, `n |t / a n| ^ α = |t| ^ α`, so `n |φ(t / a n) - ψ(t / a n)| → 0` for every `t`, and
`|z ^ n - w ^ n| ≤ n |z - w|` for `|z|, |w| ≤ 1` replaces `φ(t / a n) ^ n` by `ψ(t / a n) ^ n`. The
stability relation says that the latter is `ψ(t)` up to the phase of the centering constant
`b n = stableCentering α β s m n`, which is computed here; at `α = 1` it is `(2 / π) β s n log n`.
Attraction with norming proportional to `n ^ (1 / α)` is called *normal* attraction.

Two further facts are used in local limit theorems. If `φ(0) = 1`, then the criterion forces the
shape parameters to be valid, `0 < α ≤ 2` and `|β| ≤ 1`; and if moreover `s > 0`, then
`|φ(t)| ≤ exp (-s ^ α |t| ^ α / 2)` for `t` near `0`.

For a symmetric limit, `β = m = 0`, one has `ψ(t) = exp (-|s t| ^ α)`, and the criterion becomes
`(1 - φ(t)) / |t| ^ α → s ^ α` as `t → 0`. For `s > 0` this again forces `0 < α ≤ 2`: for `α > 2`
the second moment of the law would vanish. The symmetric law is strictly stable, so that no
centering is needed: `b n = 0`.

## Main definitions

* `TauCeti.Probability.stableCentering`: the centering constants `b n` of `stableMeasure α β s m`.

## Main results

* `TauCeti.Probability.mem_Ioc_and_abs_le_one_of_isLittleO_sub_charFun_stableMeasure`: the criterion
  forces valid shape parameters.
* `TauCeti.Probability.mem_Ioc_of_tendsto_one_sub_charFun_div`: if `(1 - φ(t)) / |t| ^ α` has a
  nonzero limit at `0`, then `0 < α ≤ 2`.
* `TauCeti.Probability.isLittleO_sub_charFun_stableMeasure_of_tendsto`: the criterion for a
  symmetric limit.
* `TauCeti.Probability.eventually_norm_le_exp_of_isLittleO_sub_charFun_stableMeasure`: the bound of
  `|φ|` near the origin.
* `TauCeti.Probability.iidSumLaw_stableMeasure_eq_map`: the stability relation of
  `stableMeasure α β s m`, with these centering constants.
* `TauCeti.Probability.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure`: convergence
  in distribution of `(X 0 + ⋯ + X (n - 1) - b n) / n ^ (1 / α)` to the stable law.

## References

* B. V. Gnedenko and A. N. Kolmogorov, *Limit Distributions for Sums of Independent Random
  Variables*, 1954, §35.
* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters–Noordhoff, 1971, Chapter II, §6.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal Topology

namespace TauCeti.Probability

variable {α β m : ℝ} {s : ℝ≥0}

/-- If a function `φ` with `φ 0 = 1` agrees with the characteristic function of
`stableMeasure α β s m` up to `o(|t| ^ α)` at `0`, then the shape parameters are valid: otherwise
`stableMeasure α β s m` is the zero measure. -/
theorem mem_Ioc_and_abs_le_one_of_isLittleO_sub_charFun_stableMeasure {φ : ℝ → ℂ} (h0 : φ 0 = 1)
    (hφ : (fun t ↦ φ t - charFun (stableMeasure α β s m) t) =o[𝓝 0] fun t ↦ |t| ^ α) :
    α ∈ Set.Ioc 0 2 ∧ |β| ≤ 1 := by
  by_contra h
  have h1 := (hφ.def (c := 1 / 2) (by norm_num)).self_of_nhds
  rw [stableMeasure_of_not_valid h, h0, charFun_zero_measure, abs_zero,
    Real.norm_of_nonneg (by positivity)] at h1
  have : (0 : ℝ) ^ α ≤ 1 := Real.zero_rpow_le_one α
  norm_num at h1
  linarith

/-- If `φ 0 = 1` and `φ` agrees with the characteristic function of `stableMeasure α β s m`,
`s > 0`, up to `o(|t| ^ α)` at `0`, then `‖φ t‖ ≤ exp (-s ^ α |t| ^ α / 2)` for `t` near `0`. -/
theorem eventually_norm_le_exp_of_isLittleO_sub_charFun_stableMeasure (hs : 0 < s) {φ : ℝ → ℂ}
    (h0 : φ 0 = 1)
    (hφ : (fun t ↦ φ t - charFun (stableMeasure α β s m) t) =o[𝓝 0] fun t ↦ |t| ^ α) :
    ∀ᶠ t in 𝓝 0, ‖φ t‖ ≤ Real.exp (-((s : ℝ) ^ α / 2) * |t| ^ α) := by
  obtain ⟨hα, hβ⟩ := mem_Ioc_and_abs_le_one_of_isLittleO_sub_charFun_stableMeasure h0 hφ
  have hy : Tendsto (fun t : ℝ ↦ |s * t| ^ α) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ |s * t| ^ α :=
      (by fun_prop : Continuous fun t : ℝ ↦ |s * t|).rpow_const fun _ ↦ .inr hα.1.le
    simpa [Real.zero_rpow hα.1.ne'] using this.tendsto 0
  filter_upwards [hφ.def (c := (s : ℝ) ^ α / 4) (by positivity),
    hy.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht hyt
  have hy0 : 0 ≤ |s * t| ^ α := by positivity
  have hst : (s : ℝ) ^ α * |t| ^ α = |s * t| ^ α := by rw [Real.abs_mul_rpow, NNReal.abs_eq]
  rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, hst] at ht
  have h1 : ‖φ t‖ ≤ Real.exp (-|s * t| ^ α) + |s * t| ^ α / 4 := by
    rw [← norm_charFun_stableMeasure hα hβ s m t]
    linarith [norm_sub_norm_le (φ t) (charFun (stableMeasure α β s m) t)]
  -- With `y = |s t| ^ α ≤ 1 / 4`, `exp (-y) + y / 4 ≤ 1 - y + y ^ 2 + y / 4 ≤ 1 - y / 2`.
  have h2 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -|s * t| ^ α)
    (by rw [abs_neg, abs_of_nonneg hy0]; linarith))).2
  rw [show -((s : ℝ) ^ α / 2) * |t| ^ α = -(|s * t| ^ α / 2) by rw [← hst]; ring]
  nlinarith [Real.add_one_le_exp (-(|s * t| ^ α / 2))]

/-- If the characteristic function `φ` of a probability measure on `ℝ` satisfies
`(1 - φ t) / |t| ^ α → c` as `t → 0`, with `c ≠ 0`, then `0 < α ≤ 2`. -/
theorem mem_Ioc_of_tendsto_one_sub_charFun_div {μ : Measure ℝ} [IsProbabilityMeasure μ] {c : ℂ}
    (hc : c ≠ 0) (hμ : Tendsto (fun t ↦ (1 - charFun μ t) / (|t| ^ α : ℝ)) (𝓝[≠] 0) (𝓝 c)) :
    α ∈ Set.Ioc 0 2 := by
  constructor
  · -- If `α ≤ 0`, then `|t| ^ α ≥ 1` near `0`, and the quotient tends to `0`.
    by_contra! hα
    have h0 : Tendsto (fun t ↦ 1 - charFun μ t) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (((continuous_charFun (μ := μ)).tendsto 0).const_sub 1).mono_left
        nhdsWithin_le_nhds
    refine hc (tendsto_nhds_unique hμ (squeeze_zero_norm' ?_
      (tendsto_zero_iff_norm_tendsto_zero.1 h0)))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with t ht ht1
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at ht1
    have h1 := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (abs_pos.2 ht) ht1 hα
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans h1)]
    exact div_le_self (norm_nonneg _) h1
  · -- If `α > 2`, then `1 - φ t = O(|t| ^ α) = o(t ^ 2)`, so `μ` is the point mass at `0`.
    by_contra! hα
    have hO : (fun t ↦ 1 - charFun μ t) =O[𝓝 0] fun t ↦ |t| ^ α := by
      rw [← nhdsNE_sup_pure, isBigO_sup]
      refine ⟨Complex.isBigO_ofReal_right.1 (isBigO_of_div_tendsto_nhds ?_ c hμ),
        isBigO_pure.2 (by simp)⟩
      filter_upwards [self_mem_nhdsWithin] with t ht h
      exact absurd h (Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (abs_pos.2 ht) α).ne')
    have ho : (fun t : ℝ ↦ |t| ^ α) =o[𝓝 0] fun t ↦ t ^ 2 := by
      refine isLittleO_of_tendsto (fun t ht ↦ ?_) ?_
      · rw [pow_eq_zero_iff two_ne_zero |>.1 ht, abs_zero, Real.zero_rpow (by linarith)]
      · have h : Tendsto (fun t : ℝ ↦ |t| ^ (α - 2)) (𝓝 0) (𝓝 0) := by
          simpa [Real.zero_rpow (sub_pos.2 hα).ne'] using
            (continuous_abs.rpow_const fun _ ↦ .inr (sub_pos.2 hα).le).tendsto (0 : ℝ)
        refine h.congr fun t ↦ ?_
        rw [Real.rpow_sub' (abs_nonneg t) (sub_pos.2 hα).ne', Real.rpow_two, sq_abs]
    have hae : ∀ᵐ x ∂μ, x = 0 := by
      refine ae_eq_zero_of_isLittleO_sub_re_charFun
        ((isBigO_of_le _ fun t ↦ ?_).trans_isLittleO (hO.trans_isLittleO ho))
      simpa using Complex.abs_re_le_norm (1 - charFun μ t)
    have h1 (t : ℝ) : charFun μ t = 1 := by
      rw [charFun_apply_real, integral_congr_ae (g := fun _ ↦ 1) (hae.mono fun x hx ↦ by simp [hx])]
      simp
    exact hc (tendsto_nhds_unique hμ (by simp [h1]))

/-- **The symmetric criterion.** If `φ 0 = 1` and `(1 - φ t) / |t| ^ α → s ^ α` as `t → 0`, then
`φ` agrees with the characteristic function `exp (-|s t| ^ α)` of the symmetric stable law
`stableMeasure α 0 s 0` up to `o(|t| ^ α)`. -/
theorem isLittleO_sub_charFun_stableMeasure_of_tendsto (hα : α ∈ Set.Ioc 0 2) {φ : ℝ → ℂ}
    (h0 : φ 0 = 1)
    (hφ : Tendsto (fun t ↦ (1 - φ t) / (|t| ^ α : ℝ)) (𝓝[≠] 0) (𝓝 ((s : ℝ) ^ α : ℝ))) :
    (fun t ↦ φ t - charFun (stableMeasure α 0 s 0) t) =o[𝓝 0] fun t ↦ |t| ^ α := by
  have h00 : |(0 : ℝ)| ^ α = 0 := by rw [abs_zero, Real.zero_rpow hα.1.ne']
  -- `1 - φ(t) - s ^ α |t| ^ α = o(|t| ^ α)`, first away from `0`.
  have h1 : (fun t ↦ (1 - φ t) - ((s : ℝ) ^ α : ℝ) * (|t| ^ α : ℝ)) =o[𝓝 0] fun t ↦ |t| ^ α := by
    rw [← nhdsNE_sup_pure, isLittleO_sup]
    refine ⟨Complex.isLittleO_ofReal_right.1 ((isLittleO_sub_mul_iff_tendsto_div ?_).2 hφ),
      isLittleO_pure.2 (by simp [h0, hα.1.ne'])⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos (abs_pos.2 ht) α).ne'
  -- `exp (-y) - 1 + y = o(y)` at `y = s ^ α |t| ^ α`.
  have hy : Tendsto (fun t : ℝ ↦ -((s : ℝ) ^ α * |t| ^ α)) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ ↦ -((s : ℝ) ^ α * |t| ^ α) :=
      (continuous_const.mul (continuous_abs.rpow_const fun _ ↦ .inr hα.1.le)).neg
    simpa only [h00, mul_zero, neg_zero] using this.tendsto 0
  have h2 : (fun t ↦ Real.exp (-((s : ℝ) ^ α * |t| ^ α)) - 1 + (s : ℝ) ^ α * |t| ^ α)
      =o[𝓝 0] fun t ↦ |t| ^ α := by
    have := (hasDerivAt_iff_isLittleO_nhds_zero.1 (Real.hasDerivAt_exp 0)).comp_tendsto hy
    refine (this.trans_isBigO ?_).congr_left fun t ↦ by simp
    exact ((isBigO_refl _ _).const_mul_left _).neg_left
  refine (h1.add (Complex.isLittleO_ofReal_left.2 h2)).neg_left.congr_left fun t ↦ ?_
  rw [charFun_stableMeasure_zero_skew_zero_location hα, Real.abs_mul_rpow, NNReal.abs_eq]
  push_cast
  ring

/-- The centering constants of the stable law `ν = stableMeasure α β s m`: for `n ≥ 1` and valid
shape parameters, the sum of `n` independent draws from `ν` has the law of
`n ^ (1 / α) Y + stableCentering α β s m n`, for `Y` of law `ν`. Away from `α = 1` they are
`(n - n ^ (1 / α)) μ`, where `μ` is the `S₁` location of `ν`; for `α = 1` they are
`(2 / π) β s n log n`. -/
noncomputable def stableCentering (α β : ℝ) (s : ℝ≥0) (m : ℝ) (n : ℕ) : ℝ :=
  if α = 1 then 2 / Real.pi * β * s * (n * Real.log n)
  else (n - (n : ℝ) ^ α⁻¹) * stableS1Location α β s m

/-- The centering constants away from `α = 1`. -/
theorem stableCentering_of_ne_one (hα : α ≠ 1) (β : ℝ) (s : ℝ≥0) (m : ℝ) (n : ℕ) :
    stableCentering α β s m n = (n - (n : ℝ) ^ α⁻¹) * stableS1Location α β s m :=
  ite_eq_right hα

/-- The logarithmic centering constants at `α = 1`. They do not depend on the location. -/
theorem stableCentering_one (β : ℝ) (s : ℝ≥0) (m : ℝ) (n : ℕ) :
    stableCentering 1 β s m n = 2 / Real.pi * β * s * (n * Real.log n) :=
  ite_eq_left rfl

/-- The symmetric stable law `stableMeasure α 0 s 0` is strictly stable: it needs no centering. -/
@[simp]
theorem stableCentering_zero_skew_zero_location (α : ℝ) (s : ℝ≥0) (n : ℕ) :
    stableCentering α 0 s 0 n = 0 := by
  rcases eq_or_ne α 1 with rfl | hα
  · simp [stableCentering_one]
  · simp [stableCentering_of_ne_one hα, stableS1Location_of_ne_one hα]

/-- **The stability relation with explicit centering.** The sum of `n ≥ 1` independent draws from
`stableMeasure α β s m` has the law of `n ^ (1 / α) Y + stableCentering α β s m n`, for `Y` of law
`stableMeasure α β s m`. For invalid shape parameters both sides are the zero measure. -/
theorem iidSumLaw_stableMeasure_eq_map (α β : ℝ) (s : ℝ≥0) (m : ℝ) {n : ℕ} (hn : 0 < n) :
    iidSumLaw (stableMeasure α β s m) n =
      (stableMeasure α β s m).map fun x ↦ (n : ℝ) ^ α⁻¹ * x + stableCentering α β s m n := by
  refine (iidSumLaw_eq_map_mul_add_iff_charFun _ n _ _).2 fun t ↦ ?_
  by_cases hv : α ∈ Set.Ioc 0 2 ∧ |β| ≤ 1
  swap
  · simp [stableMeasure_of_not_valid hv, hn.ne']
  obtain ⟨hα, hβ⟩ := hv
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [charFun_stableMeasure hα hβ, charFun_stableMeasure hα hβ, ← Complex.exp_natCast_mul,
    ← Complex.exp_add]
  congr 1
  rcases eq_or_ne α 1 with rfl | hα1
  · rw [stableCharacteristicExponent_add_location_eq_s1_one,
      stableCharacteristicExponent_add_location_eq_s1_one, stableCentering_one, inv_one,
      Real.rpow_one]
    rcases eq_or_ne t 0 with rfl | ht
    · simp
    rw [mul_left_comm (s : ℝ), abs_mul (n : ℝ), abs_mul (n : ℝ), Nat.abs_cast,
      Real.log_mul hn'.ne' (abs_ne_zero.2 ht)]
    push_cast
    ring
  · have hscale : |s * ((n : ℝ) ^ α⁻¹ * t)| ^ α = n * |s * t| ^ α := by
      rw [mul_left_comm, Real.abs_mul_rpow, abs_of_pos (Real.rpow_pos_of_pos hn' _),
        Real.rpow_inv_rpow hn'.le hα.1.ne']
    have hsign : Real.sign ((n : ℝ) ^ α⁻¹ * t) = Real.sign t := by
      have ha : 0 < (n : ℝ) ^ α⁻¹ := Real.rpow_pos_of_pos hn' _
      rcases lt_trichotomy t 0 with ht | rfl | ht
      · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg ha ht), Real.sign_of_neg ht]
      · rw [mul_zero]
      · rw [Real.sign_of_pos (mul_pos ha ht), Real.sign_of_pos ht]
    rw [stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα1 hα.1.ne',
      stableCharacteristicExponent_add_location_eq_s1_of_ne_one hα1 hα.1.ne', hscale, hsign,
      stableCentering_of_ne_one hα1]
    push_cast
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Normal attraction to a stable law.** Let `X 0, X 1, …` be independent identically distributed
real random variables whose characteristic function agrees with that of the stable law
`ν = stableMeasure α β s m` up to `o(|t| ^ α)` at `0`. Then
`(X 0 + ⋯ + X (n - 1) - b n) / n ^ (1 / α)` converges in distribution to `ν`, where
`b n = stableCentering α β s m n` are the centering constants of `ν`. -/
theorem tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    [IsProbabilityMeasure (stableMeasure α β s m)]
    (hφ : (fun t ↦ charFun (P.map (X 0)) t - charFun (stableMeasure α β s m) t)
      =o[𝓝 0] fun t ↦ |t| ^ α) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (∑ i ∈ Finset.range n, X i ω - stableCentering α β s m n) / (n : ℝ) ^ α⁻¹)
      atTop id (fun _ ↦ P) (stableMeasure α β s m) := by
  have hα := (isProbabilityMeasure_stableMeasure_iff.1 ‹_›).1
  have hX (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  have hb (n : ℕ) (hn : 0 < n) := iidSumLaw_stableMeasure_eq_map α β s m hn
  set b := stableCentering α β s m
  set ν := stableMeasure α β s m
  set φ := charFun (P.map (X 0))
  refine (tendstoInDistribution_iff_tendsto_charFun (fun n ↦ by fun_prop) aemeasurable_id).2
    fun t ↦ ?_
  rw [Measure.map_id, tendsto_iff_norm_sub_tendsto_zero]
  have hscale : Tendsto (fun n : ℕ ↦ t / (n : ℝ) ^ α⁻¹) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (inv_pos.2 hα.1)).comp tendsto_natCast_atTop_atTop).const_div_atTop t
  have hsmall : Tendsto (fun n : ℕ ↦ n * ‖φ (t / (n : ℝ) ^ α⁻¹) - charFun ν (t / (n : ℝ) ^ α⁻¹)‖)
      atTop (𝓝 0) := by
    have h := (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul_isLittleO
      (hφ.comp_tendsto hscale).norm_left
    refine (isLittleO_one_iff ℝ).1 (h.trans_isBigO ?_)
    refine (isBigO_const_const (|t| ^ α) one_ne_zero atTop).congr' ?_ .rfl
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (Real.mul_abs_div_rpow_inv_rpow (Nat.cast_pos.2 hn) hα.1.ne' t).symm
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hsmall
  filter_upwards [eventually_gt_atTop 0] with n hn
  -- Both characteristic functions are the same phase times the `n`-th powers at `t / n ^ (1/α)`:
  -- `ν` is the image of the law of the sum of `n` draws from `ν` under `x ↦ (x - b n) / n ^ (1/α)`.
  have ha : (n : ℝ) ^ α⁻¹ ≠ 0 := by positivity
  have hν : charFun ν t = Complex.exp (-(b n / ((n : ℝ) ^ α⁻¹ : ℝ) * t) * Complex.I) *
      charFun ν (t / (n : ℝ) ^ α⁻¹) ^ n := by
    rw [← charFun_iidSumLaw, ← charFun_map_sub_div, hb n hn, Measure.map_map (by fun_prop)
      (by fun_prop)]
    simp [Function.comp_def, mul_div_cancel_left₀ _ ha]
  rw [hindep.charFun_map_sum_range_sub_div hident, hν, ← mul_sub, norm_mul]
  have := (Measure.isProbabilityMeasure_map_iff (hX 0)).2 inferInstance
  have hpow := norm_pow_sub_pow_le (x := φ (t / (n : ℝ) ^ α⁻¹))
    (y := charFun ν (t / (n : ℝ) ^ α⁻¹)) (norm_charFun_le_one _) (norm_charFun_le_one _) n
  rw [one_pow, mul_one] at hpow
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hpow
  simp [Complex.norm_exp]

end TauCeti.Probability
