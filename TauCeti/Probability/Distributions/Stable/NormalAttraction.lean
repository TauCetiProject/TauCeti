/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import TauCeti.Probability.Distributions.Stable.SpectrallyPositive
public import TauCeti.Probability.Distributions.Stable.Sum
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Asymptotics.Lemmas
import TauCeti.Analysis.Normed.Ring.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.NhdsZero
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Moments
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Distributions.Stable.Operations
import TauCeti.Probability.Independence.CharacteristicFunction

/-!
# Normal attraction to a stable law

A law on `ℝ` with characteristic function `φ` is attracted to the stable law
`ν = stableMeasure α β s m` with the pure power norming `a n = n ^ (1 / α)` as soon as `φ` agrees
with the characteristic function `ψ` of `ν` to first order at the origin:

`φ(t) - ψ(t) = o(|t| ^ α)` as `t → 0`.

Indeed, `n |t / a n| ^ α = |t| ^ α`, so `n |φ(t / a n) - ψ(t / a n)| → 0` for every `t`, and
`|z ^ n - w ^ n| ≤ n |z - w|` for `|z|, |w| ≤ 1` replaces `φ(t / a n) ^ n` by `ψ(t / a n) ^ n`. The
stability relation `TauCeti.Probability.iidSumLaw_stableMeasure_eq_map` says that the latter is
`ψ(t)` up to the phase of the centering constant `b n = stableCentering α β s m n`.
Attraction with norming proportional to `n ^ (1 / α)` is called *normal* attraction.

Two further facts are used in local limit theorems. If `φ(0) = 1`, then the criterion forces the
shape parameters to be valid, `0 < α ≤ 2` and `|β| ≤ 1`; and if moreover `s > 0`, then
`|φ(t)| ≤ exp (-s ^ α |t| ^ α / 2)` for `t` near `0`.

For a symmetric limit, `β = m = 0`, one has `ψ(t) = exp (-|s t| ^ α)`, and the criterion becomes
`(1 - φ(t)) / |t| ^ α → s ^ α` as `t → 0`. For `s > 0` this again forces `0 < α ≤ 2`
(`TauCeti.mem_Ioc_of_tendsto_one_sub_charFun_div`). The symmetric law is strictly stable, so that no
centering is needed: `b n = 0`.

For the spectrally positive limit with characteristic function `exp (c (-it) ^ α)`, `1 < α ≤ 2`,
the criterion is the expansion `φ(t) = 1 + c (-it) ^ α + o(|t| ^ α)`. If `φ` is the characteristic
function of a probability law and `c ≠ 0`, then such an expansion with `α > 1` forces `α ≤ 2` and
`c > 0`.

## Main results

* `TauCeti.Probability.mem_Ioc_and_abs_le_one_of_isLittleO_sub_charFun_stableMeasure`: the criterion
  forces valid shape parameters.
* `TauCeti.Probability.isLittleO_sub_charFun_stableMeasure_of_tendsto`: the criterion for a
  symmetric limit.
* `TauCeti.Probability.le_two_and_pos_of_isLittleO_charFun_sub_cpow` and
  `TauCeti.Probability.isLittleO_sub_charFun_stableMeasure_stableScale`: the parameters and the
  criterion for a spectrally positive limit.
* `TauCeti.Probability.eventually_norm_le_exp_of_isLittleO_sub_charFun_stableMeasure`: the bound of
  `|φ|` near the origin.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure`:
  convergence in distribution of `(X 0 + ⋯ + X (n - 1) - b n) / n ^ (1 / α)` to the stable law.
* `iIndepFun.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure_of_ne_one`: for `α ≠ 1`
  and centering constants `n * μ` linear in `n`, where `μ = stableS1Location α β s m`, the limit is
  `stableMeasure α β s (m - μ)`, the translate of the stable law whose location in Nolan's `S₁`
  parametrization is zero.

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

/-- **The symmetric criterion.** Let `0 < α ≤ 2`. If `φ 0 = 1` and
`(1 - φ t) / |t| ^ α → s ^ α` as `t → 0`, then `φ` agrees with the characteristic
function `exp (-|s t| ^ α)` of the symmetric stable law `stableMeasure α 0 s 0` up to
`o(|t| ^ α)`. -/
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

/-- If the characteristic function of a measure on `ℝ` is `1 + c (-it) ^ α + o(|t| ^ α)` as `t → 0`,
with `α > 1` and `c ≠ 0`, then `α ≤ 2` and `c > 0`. The measure is then a probability measure, as
one sees at `t = 0`. For `c = 0` there is no restriction on `α`, by the example of the law `δ₀`. -/
theorem le_two_and_pos_of_isLittleO_charFun_sub_cpow {μ : Measure ℝ} {c : ℝ} (hα : 1 < α)
    (hc : c ≠ 0) (h : (fun t : ℝ ↦ charFun μ t - 1 - c * (-(t * Complex.I)) ^ (α : ℂ))
      =o[𝓝 0] fun t ↦ |t| ^ α) :
    α ≤ 2 ∧ 0 < c := by
  have hα0 : α ≠ 0 := (zero_lt_one.trans hα).ne'
  have : IsProbabilityMeasure μ := by
    have h0 := (h.def (c := 1) one_pos).self_of_nhds
    have h1 : ((μ.real Set.univ : ℝ) : ℂ) = 1 := by
      simpa [Real.zero_rpow hα0, hα0, sub_eq_zero, charFun_zero] using h0
    exact isProbabilityMeasure_iff_real.2 (by exact_mod_cast h1)
  -- The limit of `(φ t - 1) / t ^ α` as `t ↓ 0`.
  have hlim : Tendsto (fun t : ℝ ↦ (charFun μ t - 1) / (t ^ α : ℝ)) (𝓝[>] 0)
      (𝓝 (c * Complex.exp (-((Real.pi * α / 2 : ℝ) * Complex.I)))) := by
    have h2 := (Complex.isLittleO_ofReal_right.2 h).tendsto_div_nhds_zero.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [← zero_add ((c : ℂ) * _)]
    refine (h2.add_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht' : ((t ^ α : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos ht α).ne'
    rw [Complex.neg_ofReal_mul_I_cpow ht.le, abs_of_pos ht]
    field_simp
    ring
  have hα2 : α ≤ 2 := by
    -- For `α > 2` the law would be `δ₀`, and the limit would be `0`.
    by_contra! hα2
    have hO : (fun t : ℝ ↦ charFun μ t - μ.real Set.univ) =O[𝓝 0] fun t ↦ |t| ^ α :=
      (h.isBigO.add (isBigO_const_mul_neg_ofReal_mul_I_cpow c α _)).congr_left fun t ↦ by simp
    have h1 (t : ℝ) : charFun μ t = 1 := by
      simpa using charFun_eq_measureReal_univ_of_isBigO_sub_re_charFun hα2 hO.sub_re_charFun t
    simp only [h1, sub_self, zero_div] at hlim
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hc) (Complex.exp_ne_zero _)
      (tendsto_nhds_unique tendsto_const_nhds hlim).symm
  refine ⟨hα2, hc.lt_of_le' ?_⟩
  -- Since `Re φ ≤ 1`, the real part `c cos (π α / 2)` of the limit is nonpositive.
  have hre : (c * Complex.exp (-((Real.pi * α / 2 : ℝ) * Complex.I))).re ≤ 0 := by
    refine le_of_tendsto ((Complex.continuous_re.tendsto _).comp hlim) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [Function.comp_apply, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re]
    exact div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.2 ((Complex.re_le_norm _).trans (norm_charFun_le_one t)))
      (Real.rpow_nonneg ht.le α)
  have hcos : Real.cos (Real.pi * α / 2) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [Complex.re_ofReal_mul, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re,
    Real.cos_neg] at hre
  nlinarith

/-- **The criterion for a spectrally positive limit.** Let `1 < α ≤ 2` and `c ≥ 0`, and let `φ` be a
function with `exp (-i m t) φ(t) = 1 + c (-it) ^ α + o(|t| ^ α)` as `t → 0`. Then `φ` agrees up to
`o(|t| ^ α)` with the characteristic function `exp (i m t + c (-it) ^ α)` of a stable law, which for
`c = 0` is the point mass at `m`. -/
theorem isLittleO_sub_charFun_stableMeasure_stableScale {φ : ℝ → ℂ} {c : ℝ}
    (hα : α ∈ Set.Ioc 1 2) (hc : 0 ≤ c) (m : ℝ)
    (h : (fun t : ℝ ↦ Complex.exp (-(m * t * Complex.I)) * φ t - 1 -
      c * (-(t * Complex.I)) ^ (α : ℂ)) =o[𝓝 0] fun t ↦ |t| ^ α) :
    (fun t ↦ φ t - charFun (stableMeasure α 1 (Real.toNNReal (c ^ α⁻¹) * stableScale α)
      (m + c ^ α⁻¹ * stableLocation α)) t) =o[𝓝 0] fun t ↦ |t| ^ α := by
  have hα0 : 0 < α := zero_lt_one.trans hα.1
  have hO := isBigO_const_mul_neg_ofReal_mul_I_cpow c α (𝓝 0)
  have hy : Tendsto (fun t : ℝ ↦ (c : ℂ) * (-(t * Complex.I)) ^ (α : ℂ)) (𝓝 0) (𝓝 0) := by
    refine hO.trans_tendsto ?_
    simpa using (tendsto_norm_zero (E := ℝ)).rpow_const_nhds_zero hα0
  -- `exp y - 1 - y = o(y)` for `y = c (-it) ^ α`.
  have hexp := ((hasDerivAt_iff_isLittleO_nhds_zero.1 (Complex.hasDerivAt_exp 0)).comp_tendsto
    hy).trans_isBigO hO
  refine (isBigO_of_le _ fun t ↦ ?_).trans_isLittleO (h.sub hexp)
  have hphase : ‖Complex.exp (-(m * t * Complex.I))‖ = 1 := by simp [Complex.norm_exp]
  rw [charFun_stableMeasure_rpow_inv_mul_stableScale hα hc, ← one_mul ‖φ t - _‖, ← hphase,
    ← norm_mul, mul_sub, ← mul_assoc, ← Complex.exp_add]
  simp

end TauCeti.Probability

namespace ProbabilityTheory

open TauCeti TauCeti.Probability

variable {α β m : ℝ} {s : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- **Normal attraction to a stable law.** Let `X 0, X 1, …` be independent identically distributed
real random variables whose characteristic function agrees with that of the stable law
`ν = stableMeasure α β s m` up to `o(|t| ^ α)` at `0`. Then
`(X 0 + ⋯ + X (n - 1) - b n) / n ^ (1 / α)` converges in distribution to `ν`, where
`b n = stableCentering α β s m n` are the centering constants of `ν`. -/
theorem iIndepFun.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure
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
    rw [← charFun_iidSumLaw, ← Measure.charFun_map_sub_div, hb n hn, Measure.map_map (by fun_prop)
      (by fun_prop)]
    simp [Function.comp_def, mul_div_cancel_left₀ _ ha]
  rw [hindep.charFun_map_sum_range_sub_div hident, hν, ← mul_sub, norm_mul]
  have := (Measure.isProbabilityMeasure_map_iff (hX 0)).2 inferInstance
  have hpow := norm_pow_sub_pow_le (x := φ (t / (n : ℝ) ^ α⁻¹))
    (y := charFun ν (t / (n : ℝ) ^ α⁻¹)) (norm_charFun_le_one _) (norm_charFun_le_one _) n
  rw [one_pow, mul_one] at hpow
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans hpow
  simp [Complex.norm_exp]

/-- **Normal attraction to a strictly stable law.** Let `X 0, X 1, …` be independent identically
distributed real random variables whose characteristic function agrees with that of the stable law
`stableMeasure α β s m` up to `o(|t| ^ α)` at `0`, where `α ≠ 1`. Let `μ` be the location of that
law in Nolan's `S₁` parametrization, which is its mean when `α > 1`. Then
`(X 0 + ⋯ + X (n - 1) - n μ) / n ^ (1 / α)` converges in distribution to the translate of the stable
law whose `S₁` location is `0`. For `α = 1` the centering constants of a skewed law are not linear
in `n`. -/
theorem iIndepFun.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure_of_ne_one
    {X : ℕ → Ω → ℝ} (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hα : α ≠ 1) [IsProbabilityMeasure (stableMeasure α β s (β * s * Real.tan (Real.pi * α / 2)))]
    (hφ : (fun t ↦ charFun (P.map (X 0)) t - charFun (stableMeasure α β s m) t)
      =o[𝓝 0] fun t ↦ |t| ^ α) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
      (∑ i ∈ Finset.range n, X i ω - n * stableS1Location α β s m) / (n : ℝ) ^ α⁻¹)
      atTop id (fun _ ↦ P) (stableMeasure α β s (β * s * Real.tan (Real.pi * α / 2))) := by
  obtain ⟨hα', hβ⟩ := isProbabilityMeasure_stableMeasure_iff.1 ‹_›
  have := isProbabilityMeasure_stableMeasure hα' hβ s m
  have hX (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  -- Translate the limit theorem centred at `stableCentering α β s m n` by the `S₁` location.
  refine ((hindep.tendstoInDistribution_of_isLittleO_sub_charFun_stableMeasure hident
    hφ).continuous_comp (g := fun x ↦ -stableS1Location α β s m + 1 * x) (by fun_prop)).congr_map
    (fun n ↦ by fun_prop) aemeasurable_id ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ^ α⁻¹ ≠ 0 := by positivity
    congr 1 with ω
    rw [Function.comp_apply, stableCentering_of_ne_one hα]
    field_simp
    ring
  · rw [Function.comp_id, Measure.map_id, stableMeasure_map_affine (.inl one_ne_zero),
      stableS1Location_of_ne_one hα]
    simp

end ProbabilityTheory
