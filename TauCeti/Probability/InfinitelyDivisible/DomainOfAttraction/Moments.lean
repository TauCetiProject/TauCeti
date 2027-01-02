/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.MetricSpace.Sequences
import TauCeti.Analysis.Asymptotics.RegularVariation.Potter
import TauCeti.Analysis.Asymptotics.RegularVariation.Sequence
import TauCeti.Analysis.SpecialFunctions.Log.Bounds
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.Slutsky
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.Independence.Integration
import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
import TauCeti.Probability.Moments.Fractional
import TauCeti.Topology.Compactness.Compact

/-!
# Moments and centering at the mean in a stable domain of attraction

Let `X 0, X 1, …` be independent identically distributed real random variables with sums `S n`, and
suppose that `(S n - b n) / a n` converges in distribution to a stable law `ν` with index `α`. This
file shows that the moments of order `q < α` of the normalized sums are bounded in `n`; in
particular the `X i` have finite moments of every order `q < α`. For `α > 1` the expectations of the
normalized sums then converge to the mean of `ν`, so the centering constants `b n` can be replaced
by `n E X 0`: with the same norming constants, `(S n - n E X 0) / a n` converges in distribution to
`ν` translated to have mean `0`. For centered variables, `S n / a n` converges without any
centering. For `α < 2` the moments of every order `q > α` are infinite, so the index is the
supremum of the orders of the finite moments.

Conversely, suppose only that the `X i` have a finite mean and that the limit is not a point mass.
Then `a n = o(n)` and `b n = n E X 0 + o(n)`, by the law of large numbers; for these two facts
pairwise independence is enough. So the index of a stable limit is at least `1`, and summands whose
sums `S n / a n` converge without centering have mean `0`.

The condition `α > 1` cannot be dropped: a Cauchy law has index `1` and no mean. The norming
constants `a n` are arbitrary real numbers in the statements about random variables; convergence to
a nondegenerate limit forces them to be nonzero for large `n`.

## Proof

Let `φ` and `ψ` be the characteristic functions of `X 0` and `ν`. The modulus of the characteristic
function of `(S n - b n) / a n` at `t` is `‖φ(t / a n)‖ ^ n`, which converges to `‖ψ(t)‖`, locally
uniformly in `t`, and `ψ` has no zeros. Let `0 < p < α`. The sequence `|a n|` is regularly varying
with index `1 / α`, so Potter's bound gives `|a (k n)| ≤ 2 k ^ (1 / p) |a n|` for large `n` and all
`k ≥ 1`. For `0 < t ≤ 1` take `k = ⌊t ^ (-p)⌋`. Then `‖φ(t / a n)‖ ^ (k n)` is the modulus for the
index `k n` at the frequency `t a (k n) / a n`, which lies in `[-2, 2]`, so it is bounded below.
Therefore `1 - ‖φ(t / a n)‖ ^ (2 n) ≤ C t ^ p` for `0 < t ≤ 1` and all large `n`, with `C`
independent of `n`. By
`TauCeti.measure_mul_lintegral_rpow_eNorm_le_of_sq_sub_sq_norm_charFun_le`, such a bound at the
origin and the tightness of the normalized sums bound their moments of order `q < p`. The argument
does not use truncated moments.

For the infinite moments, suppose that `M = E |X 0| ^ p` is finite for `p = min q 2 > α`. Since
`1 - cos y ≤ 2 |y| ^ p`, the characteristic function `φ` of `X 0` satisfies
`1 - ‖φ(u)‖ ≤ 2 M |u| ^ p`. With the bound `|a n| ≥ n ^ (1 / α - ε)`
(`ProbabilityTheory.iIndepFun.eventually_rpow_le_and_le_rpow_abs_norming`) and Bernoulli's
inequality, `1 - ‖φ(t / a n)‖ ^ n ≤ 2 M |t| ^ p n |a n| ^ (-p) → 0`. So the characteristic function
of the limit has modulus one everywhere, and the limit is a point mass, which a stable law is not.

## Main results

* `ProbabilityTheory.iIndepFun.memLp_of_tendstoInDistribution`: `X i` has a finite moment of every
  order `q < α`.
* `ProbabilityTheory.iIndepFun.not_memLp_of_tendstoInDistribution`: for `α < 2`, `X i` has an
  infinite moment of every order `q > α`.
* `ProbabilityTheory.iIndepFun.exists_eLpNorm_le_of_tendstoInDistribution`: the moments of order
  `q < α` of `(S n - b n) / a n` are bounded in `n`.
* `ProbabilityTheory.iIndepFun.tendsto_mul_integral_sub_div_of_tendstoInDistribution`: for `α > 1`,
  `(n E X 0 - b n) / a n` converges to the mean of the limit.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_sum_range_sub_mul_integral_div`: for `α > 1`,
  `(S n - n E X 0) / a n` converges in distribution to the limit law translated to have mean `0`.
* `Pairwise.tendsto_norming_div_natCast_of_integrable`,
  `Pairwise.tendsto_centering_div_natCast_of_integrable`: `a n / n → 0` and `b n / n → E X 0` for
  pairwise independent identically distributed integrable summands and a limit that is not a point
  mass.
* `ProbabilityTheory.iIndepFun.one_le_index_of_integrable`: the index of the limit is at least `1`
  for integrable summands.
* `TauCeti.IsInDomainOfAttraction.memLp_id`: a law in the domain of attraction of a stable law with
  index `α` has a finite moment of every order `q < α`.
* `TauCeti.IsInDomainOfAttraction.not_memLp_id`: for `α < 2`, it has an infinite moment of every
  order `q > α`.
* `TauCeti.IsInDomainOfAttraction.exists_tendstoInDistribution_sub_mul_integral`: a law in the
  domain of attraction of a stable law with index `α > 1` has norming constants for which its sums,
  centered at their means, converge in distribution.

## References

* I. A. Ibragimov and Yu. V. Linnik, *Independent and Stationary Sequences of Random Variables*,
  Wolters-Noordhoff, 1971, Lemma 5.2.2, for the bound on the moments of the normalized sums. The
  proof given here is different.
* N. H. Bingham, C. M. Goldie and J. L. Teugels, *Regular Variation*, Encyclopedia of Mathematics
  and its Applications 27, Cambridge University Press, 1987, Section 8.3, for the centering at the
  mean when `α > 1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal NNReal Topology

namespace TauCeti

section Modulus

/-! ### The modulus of the characteristic function near the origin

The hypothesis `h` says that `‖charFun μ (t / a n)‖ ^ n → ‖charFun ν t‖` as `n → ∞`, locally
uniformly in `t`. -/

variable {μ ν : Measure ℝ} {a : ℕ → ℝ} {α p : ℝ}
  (h : ∀ t, Tendsto (fun x : ℕ × ℝ ↦ ‖charFun μ (x.2 / a x.1)‖ ^ x.1) (atTop ×ˢ 𝓝 t)
    (𝓝 ‖charFun ν t‖))

include h

/-- On a bounded set of `t`, the moduli `‖φ(t / a n)‖ ^ n` are bounded below by one positive
constant for all large `n`, as the characteristic function of a stable law has no zeros. -/
private theorem exists_eventually_forall_lt_norm_charFun_pow (hν : IsStableLaw ν) (R : ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ κ < 1 ∧ ∀ᶠ n in atTop, ∀ t, |t| ≤ R → κ < ‖charFun μ (t / a n)‖ ^ n := by
  have := hν.isProbabilityMeasure
  obtain ⟨c, hc, hcle⟩ := (isCompact_closedBall (0 : ℝ) R).exists_forall_le'
    (f := fun t ↦ ‖charFun ν t‖) continuous_charFun_of_opensMeasurableSpace.norm.continuousOn
    fun t _ ↦ norm_pos_iff.2 (hν.isInfinitelyDivisible.charFun_ne_zero t)
  obtain ⟨κ, hκ0, hκ⟩ := exists_between (lt_min hc one_pos)
  refine ⟨κ, hκ0, hκ.trans_le (min_le_right _ _), ?_⟩
  simpa using (isCompact_closedBall (0 : ℝ) R).eventually_forall_mem_of_tendsto_prod_nhds
    (f := fun n t ↦ ‖charFun μ (t / a n)‖ ^ n) (isOpen_Ioi (a := κ)) (fun t _ ↦ h t)
    fun t ht ↦ hκ.trans_le ((min_le_left _ _).trans (hcle t ht))

/-- **A power bound at the origin, uniform in `n`.** For `0 < p < α` there is `C` with
`1 - ‖φ(t / a n)‖ ^ (2 n) ≤ C t ^ p` for all large `n` and all `0 < t ≤ 1`. -/
private theorem exists_eventually_one_sub_sq_norm_charFun_pow_le (hν : IsStableLawWithIndex α ν)
    (hp : 0 < p) (hpα : p < α) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ t ∈ Ioc (0 : ℝ) 1,
      1 - (‖charFun μ (t / a n)‖ ^ n) ^ 2 ≤ C * t ^ p := by
  have hpt (t : ℝ) : Tendsto (fun n ↦ ‖charFun μ (t / a n)‖ ^ n) atTop (𝓝 ‖charFun ν t‖) :=
    (h t).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hreg := isRegularlyVarying_abs_of_tendsto_norm_charFun_pow hν hpt
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := exists_eventually_forall_lt_norm_charFun_pow h hν.isStableLaw 2
  obtain ⟨N, hN⟩ := eventually_atTop.1 <| hκ.and <|
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hreg.eventually_pos
  refine ⟨4 * -log κ, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0,
    hreg.eventually_forall_le_mul_rpow_mul_of_natCeil (a := fun n ↦ |a n|)
      (inv_strictAnti₀ hp hpα) one_lt_two]
    with n hn hn0 hpotter t ht
  have ht0 : 0 < t := ht.1
  -- For `k = ⌊t ^ (-p)⌋`, the frequency `t a (k n) / a n` is at most `2` in absolute value.
  set k := ⌊t ^ (-p)⌋₊
  have ht1 : 1 ≤ t ^ (-p) := one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht.2 (neg_nonpos.2 hp.le)
  have hk0 : 0 < k := Nat.floor_pos.2 ht1
  have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n hk0
  have han : 0 < |a n| := by simpa using (hN n hn).2
  have hakn : a (k * n) ≠ 0 := by
    simpa only [Nat.ceil_natCast, abs_pos] using (hN _ (hn.trans hkn)).2
  have hv : |t * a (k * n) / a n| ≤ 2 := by
    rw [abs_div, abs_mul, abs_of_pos ht0, div_le_iff₀ han]
    calc
      _ ≤ t * (2 * ((k * n : ℕ) / n : ℝ) ^ p⁻¹ * |a n|) := by
        gcongr
        exact hpotter _ hkn
      _ ≤ t * (2 * (t ^ (-p)) ^ p⁻¹ * |a n|) := by
        rw [Nat.cast_mul, mul_div_cancel_right₀ _ (by positivity)]
        gcongr
        exact Nat.floor_le (by positivity)
      _ = _ := by
        rw [← rpow_mul ht0.le, neg_mul, mul_inv_cancel₀ hp.ne', rpow_neg_one]
        field_simp
  -- So `‖φ(t / a n)‖ ^ (k n)` is bounded below, and `1 / k ≤ 2 t ^ p`.
  have hκx := (hN _ (hn.trans hkn)).1 _ hv
  have hfreq : t * a (k * n) / a n / a (k * n) = t / a n := by field_simp
  rw [hfreq, mul_comm k, pow_mul] at hκx
  have hx := one_sub_le_neg_log_div_of_le_pow (by positivity) hκ0 hk0.ne' hκx.le
  have hlog : 0 ≤ -log κ := neg_nonneg.2 (log_nonpos hκ0.le hκ1.le)
  have hkt : (k : ℝ)⁻¹ ≤ 2 * t ^ p := by
    refine (inv_anti₀ (by positivity) (Nat.div_two_lt_floor ht1).le).trans_eq ?_
    rw [rpow_neg ht0.le, inv_div, div_inv_eq_mul]
  calc
    _ ≤ 2 * (1 - ‖charFun μ (t / a n)‖ ^ n) := by
      nlinarith [sq_nonneg (1 - ‖charFun μ (t / a n)‖ ^ n)]
    _ ≤ 2 * (-log κ * (2 * t ^ p)) := by
      grw [hx, div_eq_mul_inv, hkt]
    _ = _ := by ring

end Modulus

section Sequence

/-! ### Moments of the normalized sums -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  {a b : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {α q : ℝ}

/-- For large `n`, the norming constants are nonzero and the moments of order `q < α` of the
normalized sums are bounded. -/
private theorem exists_eventually_eLpNorm_le (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hqα : q < α) :
    ∃ C : ℝ≥0, ∀ᶠ n in atTop, a n ≠ 0 ∧
      eLpNorm (fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) (.ofReal q) P ≤ C := by
  have hX (i : ℕ) := (hident i).aemeasurable_fst
  wlog hq : 0 < q generalizing q
  · obtain ⟨q', hq', hq'α⟩ := exists_between hν.index_pos
    obtain ⟨C, hC⟩ := this hq'α hq'
    exact ⟨C, hC.mono fun n hn ↦ ⟨hn.1, (eLpNorm_le_eLpNorm_of_exponent_le
      (ENNReal.ofReal_le_ofReal ((not_lt.1 hq).trans hq'.le))).trans hn.2⟩⟩
  have h := hindep.tendsto_norm_charFun_pow_prod_nhds hident hconv
  obtain ⟨p, hqp, hpα⟩ := exists_between hqα
  obtain ⟨C, hC⟩ := exists_eventually_one_sub_sq_norm_charFun_pow_le h hν (hq.trans hqp) hpα
  -- The laws give mass at least `1 / 2` to a fixed ball.
  obtain ⟨r, hr⟩ := hconv.exists_measure_nnnorm_ge_le (ε := 2⁻¹) (by simp)
  let K : ℝ≥0∞ := 2 ^ (max q 1 - 1) * (ENNReal.ofReal (2 * Gamma (q + 1) * sin (π * q / 2) / π *
    (C / (p - q) + 2 / q)) + r ^ q)
  have hK : (2 * K) ^ q⁻¹ ≠ ∞ := by finiteness
  refine ⟨((2 * K) ^ q⁻¹).toNNReal, ?_⟩
  filter_upwards [hC, hr, (tendsto_abs_atTop_of_tendsto_norm_charFun_pow hν.not_isDegenerate
    (hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv)).eventually_gt_atTop 0]
    with n hn hrn han
  refine ⟨abs_pos.1 han, ?_⟩
  rw [ENNReal.coe_toNNReal hK]
  have hW : AEMeasurable (fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) P := by fun_prop
  have hbound := measure_mul_lintegral_rpow_eNorm_le_of_sq_sub_sq_norm_charFun_le
    (μ := P.map fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) (C := C) hq
    (hqα.trans_le hν.index_le_two) hqp
    (fun t ht ↦ by
      simpa [hindep.norm_charFun_map_sum_range_sub_div hident] using hn t ht) r
  set ρ := P.map fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n
  have hmass : 2⁻¹ ≤ ρ {x | ‖x‖ₑ ≤ r} := by
    rw [Measure.map_apply_of_aemeasurable hW (measurableSet_le (by fun_prop) (by fun_prop)),
      ← ENNReal.one_sub_inv_two, tsub_le_iff_left, ← measure_univ (μ := P)]
    refine (measure_univ_le_add_compl _).trans (add_le_add hrn (measure_mono fun ω hω ↦ ?_))
    exact eNorm_le_coe.2 (not_le.1 hω).le
  have hle : ∫⁻ x, ‖x‖ₑ ^ q ∂ρ ≤ 2 * K := by
    rw [← ENNReal.inv_mul_le_iff two_ne_zero (by finiteness)]
    refine (mul_le_mul_left hmass _).trans (hbound.trans ?_)
    simp only [probReal_univ, measure_univ, one_pow, mul_one, K]
    gcongr
    exact mul_le_of_le_one_left zero_le prob_le_one
  refine eLpNorm_le_of_lintegral_rpow_le (by simpa) ENNReal.ofReal_ne_top
    hW.aestronglyMeasurable ?_
  rw [ENNReal.toReal_ofReal hq.le, ENNReal.rpow_inv_rpow hq.ne']
  rwa [lintegral_map' (by fun_prop) hW] at hle

end Sequence

end TauCeti

namespace ProbabilityTheory.iIndepFun

open TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  {a b : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {α q : ℝ}

/-- **Moments in a stable domain of attraction.** Let `X 0, X 1, …` be independent identically
distributed real random variables with sums `S n`. If `(S n - b n) / a n` converges in distribution
to a stable law with index `α`, then `X i` has a finite absolute moment of every order `q < α`.
There is no condition on the norming constants `a n`. For `q ≤ 0`, the order `.ofReal q` is `0` and
the statement only records that `X i` is almost everywhere strongly measurable. -/
theorem memLp_of_tendstoInDistribution (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hq : q < α) (i : ℕ) : MemLp (X i) (.ofReal q) P := by
  have hX (i : ℕ) := (hident i).aemeasurable_fst
  obtain ⟨C, hC⟩ := exists_eventually_eLpNorm_le hindep hident hν hconv hq
  obtain ⟨n, ⟨han, hn⟩, hn0⟩ := (hC.and (eventually_gt_atTop 0)).exists
  have hW : MemLp (fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) (.ofReal q) P :=
    memLp_iff_eLpNorm_of_isFiniteMeasure.2 (hn.trans_lt ENNReal.coe_lt_top)
  have hS : MemLp (fun ω ↦ ∑ i ∈ Finset.range n, X i ω) (.ofReal q) P := by
    refine ((hW.const_mul (a n)).add (memLp_const (b n))).ae_eq (.of_forall fun ω ↦ ?_)
    simp [mul_div_cancel₀ _ han]
  exact (hident i).symm.memLp_snd ((hindep.memLp_sum_iff _ fun i _ ↦
    (hX i).aestronglyMeasurable).1 hS 0 (Finset.mem_range.2 hn0))

/-- **Bounded moments of normalized sums.** Let `X 0, X 1, …` be independent identically distributed
real random variables with sums `S n`. If `(S n - b n) / a n` converges in distribution to a stable
law with index `α`, then for every `q < α` the `L^q` seminorms of `(S n - b n) / a n` are bounded by
one constant for all `n`. For `q ≤ 0` they all vanish. -/
theorem exists_eLpNorm_le_of_tendstoInDistribution (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hq : q < α) :
    ∃ C : ℝ≥0, ∀ n,
      eLpNorm (fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) (.ofReal q) P ≤ C := by
  have hfin (n : ℕ) : MemLp (fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) (.ofReal q) P := by
    simp_rw [div_eq_mul_inv]
    exact ((memLp_finsetSum _ fun i _ ↦ hindep.memLp_of_tendstoInDistribution hident hν hconv hq
      i).sub (memLp_const _)).mul_const _
  obtain ⟨C, hC⟩ := exists_eventually_eLpNorm_le hindep hident hν hconv hq
  obtain ⟨C', hC'⟩ := (isBoundedUnder_of_eventually_le (f := atTop) (a := C)
    (u := fun n ↦ (eLpNorm (fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n)
      (.ofReal q) P).toNNReal) (hC.mono fun n hn ↦ by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (hfin n).eLpNorm_ne_top]
        exact hn.2)).bddAbove_range
  refine ⟨C', fun n ↦ ?_⟩
  rw [← ENNReal.coe_toNNReal (hfin n).eLpNorm_ne_top, ENNReal.coe_le_coe]
  exact hC' (mem_range_self n)

/-- **Convergence of the normalized means.** Let `X 0, X 1, …` be independent
identically distributed real random variables with sums `S n`. If `(S n - b n) / a n` converges in
distribution to a stable law `ν` with index `α > 1`, then the expectation `(n E X 0 - b n) / a n` of
`(S n - b n) / a n` converges to the mean of `ν`. -/
theorem tendsto_mul_integral_sub_div_of_tendstoInDistribution (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hα : 1 < α) :
    Tendsto (fun n ↦ (n * P[X 0] - b n) / a n) atTop (𝓝 (∫ x, x ∂ν)) := by
  obtain ⟨p, hp1, hpα⟩ := exists_between hα
  obtain ⟨C, hC⟩ := hindep.exists_eLpNorm_le_of_tendstoInDistribution hident hν hconv hpα
  have hint (i : ℕ) : Integrable (X i) P := memLp_one_iff_integrable.1 <| by
    simpa using hindep.memLp_of_tendstoInDistribution hident hν hconv hα i
  refine (hconv.tendsto_integral_comp_of_bound continuous_id hp1 (.of_forall hC)).congr fun n ↦ ?_
  simp only [id_eq]
  rw [integral_div, integral_sub (integrable_finsetSum _ fun i _ ↦ hint i) (integrable_const _),
    integral_finsetSum _ fun i _ ↦ hint i]
  simp [fun i ↦ (hident i).integral_eq]

/-- **Centering at the mean.** Let `X 0, X 1, …` be independent identically distributed real random
variables with sums `S n`. If `(S n - b n) / a n` converges in distribution to a stable law `ν` with
index `α > 1`, for some centering constants `b n`, then `(S n - n E X 0) / a n` converges in
distribution, with the same norming constants, to `ν` translated by minus its mean. The condition
`α > 1` cannot be weakened to `α ≥ 1`. -/
theorem tendstoInDistribution_sum_range_sub_mul_integral_div (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hα : 1 < α) :
    TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - n * P[X 0]) / a n) atTop id
      (fun _ ↦ P) (ν.map fun x ↦ x - ∫ y, y ∂ν) := by
  have h := hconv.sub_div_of_tendsto_sub_div (b' := fun n : ℕ ↦ (n : ℝ) * P[X 0]) <| by
    simpa only [← neg_div, neg_sub] using
      (hindep.tendsto_mul_integral_sub_div_of_tendstoInDistribution hident hν hconv hα).neg
  exact h.congr_map h.forall_aemeasurable aemeasurable_id (.of_forall fun _ ↦ rfl)
    (by simp [sub_eq_add_neg])

/-! ### Integrable summands -/

/-- For pairwise independent identically distributed integrable summands and a limit that is not a
point mass, `|n / a n| → ∞`. In particular `a n ≠ 0` for large `n`. -/
private lemma _root_.Pairwise.tendsto_abs_natCast_div_norming_atTop
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hint : Integrable (X 0) P)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n : ℕ ↦ |n / a n|) atTop atTop := by
  have hX (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  -- Otherwise `n / a n` converges along a subsequence, and the limit law is a point mass.
  by_contra hnot
  obtain ⟨C, hC⟩ : ∃ C, ∃ᶠ n : ℕ in atTop, n / a n ∈ Metric.closedBall (0 : ℝ) C := by
    simp only [tendsto_atTop, not_forall, not_eventually, not_le] at hnot
    obtain ⟨C, hC⟩ := hnot
    refine ⟨C, hC.mono fun n hn ↦ ?_⟩
    simpa only [mem_closedBall_zero_iff, Real.norm_eq_abs] using hn.le
  obtain ⟨c, -, φ, hφ, hc⟩ := tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hC
  -- By the law of large numbers, `(S n - n E X 0) / a n` tends to `0` along this subsequence.
  have hlln : ∀ᵐ ω ∂P, Tendsto (fun k ↦
      -(((∑ i ∈ Finset.range (φ k), X i ω) / φ k - P[X 0]) * (φ k / a (φ k)))) atTop (𝓝 0) := by
    filter_upwards [strong_law_ae_real X hint hindep hident] with ω hω
    simpa using (((hω.comp hφ.tendsto_atTop).sub_const P[X 0]).mul hc).neg
  -- So the constants `(n E X 0 - b n) / a n` converge in distribution to `ν` along it.
  have h := (hconv.comp_tendsto hφ.tendsto_atTop).add_of_tendstoInMeasure_const
    (tendstoInMeasure_of_tendsto_ae (fun k ↦ by fun_prop) hlln) fun k ↦ by fun_prop
  have h' : TendstoInDistribution (fun k (_ : Ω) ↦ (φ k * P[X 0] - b (φ k)) / a (φ k)) atTop id
      (fun _ ↦ P) ν := by
    refine h.congr' (fun _ ↦ aemeasurable_const) ?_ (.of_forall fun _ ↦ by simp)
    filter_upwards [hφ.tendsto_atTop.eventually_ne_atTop 0] with k hk
    refine .of_forall fun ω ↦ ?_
    simp only [Pi.add_apply]
    field_simp
    ring
  refine hν (isDegenerate_of_forall_norm_charFun_eq_one ν fun t ↦ ?_)
  have hchar := (h'.tendsto_charFun t).norm
  simp only [Measure.map_id] at hchar
  exact tendsto_nhds_unique hchar (by simp [Measure.map_const, charFun_dirac, Complex.norm_exp])

/-- **The norming constants of integrable summands are `o(n)`.** Let `X 0, X 1, …` be pairwise
independent identically distributed integrable random variables with sums `S n`. If
`(S n - b n) / a n` converges in distribution to a law that is not a point mass, then `a n / n → 0`.
The signs of the `a n` play no role. Integrability and the condition on the limit are both needed:
for independent Cauchy variables one can take `a n = n`, and with `a n = n ^ 2` and `b n = 0`
integrable summands have the point mass at `0` as limit. -/
theorem _root_.Pairwise.tendsto_norming_div_natCast_of_integrable
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hint : Integrable (X 0) P)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ a n / n) atTop (𝓝 0) := by
  refine (tendsto_zero_iff_abs_tendsto_zero _).2
    ((hindep.tendsto_abs_natCast_div_norming_atTop hident hint hν
      hconv).inv_tendsto_atTop.congr fun n ↦ ?_)
  simp [← abs_inv]

/-- **The centering constants of integrable summands.** Let `X 0, X 1, …` be pairwise independent
identically distributed integrable random variables with sums `S n`. If `(S n - b n) / a n`
converges in distribution to a law that is not a point mass, then `b n / n → E X 0`. In particular,
if the sums are not centered, that is `b n = 0`, then `E X 0 = 0`. This can fail when the limit is a
point mass: for `X i = 1`, `a n = n ^ 2` and `b n = 0` the limit is the point mass at `0`. -/
theorem _root_.Pairwise.tendsto_centering_div_natCast_of_integrable
    (hindep : Pairwise fun i j ↦ IndepFun (X i) (X j) P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hint : Integrable (X 0) P)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    Tendsto (fun n ↦ b n / n) atTop (𝓝 P[X 0]) := by
  have hX (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  have ha := hindep.tendsto_norming_div_natCast_of_integrable hident hint hν hconv
  have ha0 : ∀ᶠ n in atTop, a n ≠ 0 := by
    filter_upwards [(hindep.tendsto_abs_natCast_div_norming_atTop hident hint hν
      hconv).eventually_gt_atTop 0] with n hn hn0
    simp [hn0] at hn
  -- `b n / n` is the sum of `-(S n - b n) / n`, which tends to `0`, and `S n / n`.
  have h0 : TendstoInDistribution
      (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n * -(a n / n)) atTop (fun x ↦ id x * -0)
      (fun _ ↦ P) ν :=
    hconv.continuous_comp_prodMk_of_tendstoInMeasure_const (g := fun x : ℝ × ℝ ↦ x.1 * x.2)
      (by fun_prop) (tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
        (.of_forall fun _ ↦ ha.neg)) fun _ ↦ aemeasurable_const
  have h := h0.add_of_tendstoInMeasure_const (tendstoInMeasure_of_tendsto_ae (fun n ↦ by fun_prop)
    (strong_law_ae_real X hint hindep hident)) fun n ↦ by fun_prop
  refine (tendstoInDistribution_const_iff (μ := fun _ : ℕ ↦ P) (μ' := ν)).1
    (h.congr' (fun _ ↦ aemeasurable_const) ?_ (.of_forall fun _ ↦ by simp))
  filter_upwards [ha0] with n hn
  refine .of_forall fun ω ↦ ?_
  simp only [Pi.add_apply]
  field_simp
  ring

/-- **The index of the limit of integrable summands is at least one.** Let `X 0, X 1, …` be
independent identically distributed integrable random variables with sums `S n`. If
`(S n - b n) / a n` converges in distribution to a stable law with index `α`, then `α ≥ 1`. This is
a partial converse of `memLp_of_tendstoInDistribution` for the first moment: summands with `α > 1`
are integrable, and for `α = 1` both cases occur. -/
theorem one_le_index_of_integrable (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hint : Integrable (X 0) P)
    (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) : 1 ≤ α := by
  by_contra! hα
  -- `|a n| / n` is regularly varying with index `1 / α - 1 > 0`, so it cannot tend to `0`.
  have hreg := (isRegularlyVarying_abs_of_tendsto_norm_charFun_pow hν
    (hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv)).mul
      (isRegularlyVarying_rpow (-1))
  have hmeas : Measurable fun x : ℝ ↦ |a ⌈x⌉₊| * x ^ (-1 : ℝ) :=
    ((measurable_from_nat (f := fun n ↦ |a n|)).comp Nat.measurable_ceil).mul
      (measurable_id.pow_const _)
  have htop := (hreg.tendsto_atTop hmeas (by linarith [(one_lt_inv₀ hν.index_pos).2 hα])).comp
    tendsto_natCast_atTop_atTop
  refine not_tendsto_nhds_of_tendsto_atTop htop _
    ((Pairwise.tendsto_norming_div_natCast_of_integrable (fun _ _ hij ↦ hindep.indepFun hij) hident
      hint hν.not_isDegenerate hconv).abs.congr fun n ↦ ?_)
  simp [Real.rpow_neg_one, div_eq_mul_inv]

/-- A lower bound on the powers of the modulus of the characteristic function `φ` of a probability
law `μ`: for `0 ≤ p ≤ 2`, every `u` and every `n`, `1 - 2 n |u| ^ p ∫ |x| ^ p dμ ≤ ‖φ(u)‖ ^ n`. This
follows from `1 - cos y ≤ 2 |y| ^ p` and Bernoulli's inequality. -/
private theorem one_sub_le_norm_charFun_pow {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : ℝ}
    (hp : 0 ≤ p) (hp2 : p ≤ 2) (hint : Integrable (fun x ↦ |x| ^ p) μ) (u : ℝ) (n : ℕ) :
    1 - 2 * n * |u| ^ p * ∫ x, |x| ^ p ∂μ ≤ ‖charFun μ u‖ ^ n := by
  have hcos (y : ℝ) : 1 - cos y ≤ 2 * |y| ^ p := by
    rcases le_total |y| 1 with hy | hy
    · have h2 : y ^ 2 ≤ |y| ^ p := by
        simpa [rpow_two] using rpow_le_rpow_of_exponent_ge' (abs_nonneg y) hy hp hp2
      linarith [one_sub_sq_div_two_le_cos (x := y), sq_nonneg y]
    · linarith [neg_one_le_cos y, one_le_rpow hy hp]
  have hre := measureReal_univ_sub_re_charFun (μ := μ) u
  rw [probReal_univ] at hre
  have hw : 1 - ‖charFun μ u‖ ≤ 2 * |u| ^ p * ∫ x, |x| ^ p ∂μ := calc
    _ ≤ 1 - (charFun μ u).re := by linarith [Complex.re_le_norm (charFun μ u)]
    _ ≤ ∫ x, 2 * |u| ^ p * |x| ^ p ∂μ := by
      rw [hre]
      refine integral_mono_of_nonneg (.of_forall fun x ↦ sub_nonneg.2 (cos_le_one _))
        (hint.const_mul _) (.of_forall fun x ↦ ?_)
      simpa [abs_mul, mul_rpow (abs_nonneg u) (abs_nonneg x), mul_assoc] using hcos (u * x)
    _ = _ := integral_const_mul _ _
  have hber := one_add_mul_le_pow (a := ‖charFun μ u‖ - 1)
    (by linarith [norm_nonneg (charFun μ u)]) n
  rw [add_sub_cancel] at hber
  nlinarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg (α := ℝ) n)]

/-- **Infinite moments above the index.** Let `X 0, X 1, …` be independent identically distributed
real random variables with sums `S n`. If `(S n - b n) / a n` converges in distribution to a stable
law with index `α < 2`, then `X i` has an infinite absolute moment of every order `q > α`. There is
no condition on the norming constants `a n`. The condition `α < 2` cannot be dropped: normal
summands have a normal limit, of index `2`, and finite moments of every order. -/
theorem not_memLp_of_tendstoInDistribution (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLawWithIndex α ν) (hα : α < 2)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) (hq : α < q) (i : ℕ) : ¬ MemLp (X i) (.ofReal q) P := by
  intro hXi
  have hα0 := hν.index_pos
  set p := min q 2
  have hαp : α < p := lt_min hq hα
  have hp0 : 0 < p := hα0.trans hαp
  -- The moment `M = E |X 0| ^ p` of order `p = min q 2` is finite.
  have hint : Integrable (fun x ↦ |x| ^ p) (P.map (X 0)) := by
    have hX0 : MemLp id (.ofReal p) (P.map (X 0)) := by
      rw [memLp_map_measure_iff aestronglyMeasurable_id (hident 0).aemeasurable_fst]
      exact ((hident i).memLp_snd hXi).mono_exponent (ENNReal.ofReal_le_ofReal (min_le_left _ _))
    simpa [ENNReal.toReal_ofReal hp0.le] using
      hX0.integrable_norm_rpow (by simpa using hp0) ENNReal.ofReal_ne_top
  set M := ∫ x, |x| ^ p ∂(P.map (X 0))
  -- `|a n| ≥ n ^ (1 / α - ε)` with `(1 / α - ε) p = 1 + δ`.
  set ε := (α⁻¹ - p⁻¹) / 2
  have hε : 0 < ε := half_pos (sub_pos.2 (inv_strictAnti₀ hα0 hαp))
  set δ := (α⁻¹ - ε) * p - 1
  have hδ : 0 < δ := by
    have : p⁻¹ * p = 1 := inv_mul_cancel₀ hp0.ne'
    have : p⁻¹ < α⁻¹ - ε := by simp only [ε]; linarith [inv_strictAnti₀ hα0 hαp]
    simp only [δ]
    nlinarith
  -- So `1 - ‖φ(t / a n)‖ ^ n ≤ 2 M |t| ^ p n ^ (-δ) → 0`: the limit law would be degenerate.
  refine hν.not_isDegenerate (isDegenerate_of_forall_norm_charFun_eq_one ν fun t ↦
    le_antisymm (norm_charFun_le_one t) ?_)
  have hlow : ∀ᶠ n : ℕ in atTop,
      1 - 2 * M * |t| ^ p * (n : ℝ) ^ (-δ) ≤ ‖charFun (P.map (X 0)) (t / a n)‖ ^ n := by
    filter_upwards [hindep.eventually_rpow_le_and_le_rpow_abs_norming hident hν hconv hε,
      eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
    have hpow : (n : ℝ) * (n : ℝ) ^ δ ≤ |a n| ^ p := by
      rw [← rpow_one_add' hn0'.le (by linarith : (0 : ℝ) < 1 + δ).ne',
        show 1 + δ = (α⁻¹ - ε) * p by simp only [δ]; ring, rpow_mul hn0'.le]
      exact rpow_le_rpow (by positivity) hn.1 hp0.le
    have hfreq : (n : ℝ) * |t / a n| ^ p ≤ |t| ^ p * (n : ℝ) ^ (-δ) := calc
      _ = |t| ^ p * (n / |a n| ^ p) := by
        rw [abs_div, div_rpow (abs_nonneg _) (abs_nonneg _)]
        ring
      _ ≤ |t| ^ p * (n / (n * (n : ℝ) ^ δ)) := by gcongr
      _ = _ := by
        rw [rpow_neg hn0'.le]
        field_simp
    nlinarith [one_sub_le_norm_charFun_pow hp0.le (min_le_right _ _) hint (t / a n) n,
      mul_le_mul_of_nonneg_left hfreq (by positivity : (0 : ℝ) ≤ 2 * M)]
  have hlim : Tendsto (fun n : ℕ ↦ 1 - 2 * M * |t| ^ p * (n : ℝ) ^ (-δ)) atTop (𝓝 1) := by
    simpa using (((tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop).const_mul
      (2 * M * |t| ^ p)).const_sub 1
  exact le_of_tendsto_of_tendsto hlim
    (hindep.tendsto_norm_charFun_pow_of_tendstoInDistribution hident hconv t) hlow

end ProbabilityTheory.iIndepFun

namespace TauCeti

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {α q : ℝ}

/-- **Moments in a stable domain of attraction, for laws.** A law in the domain of attraction of a
stable law with index `α` has a finite absolute moment of every order `q < α`. For `q ≤ 0` the
statement has no content. -/
theorem IsInDomainOfAttraction.memLp_id (h : IsInDomainOfAttraction μ ν)
    (hν : IsStableLawWithIndex α ν) (hq : q < α) : MemLp id (.ofReal q) μ := by
  obtain ⟨a, b, -, hconv⟩ := isInDomainOfAttraction_iff.1 h
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  rw [← hiid.map_eq 0, memLp_map_measure_iff aestronglyMeasurable_id
    (hiid.measurable 0).aemeasurable]
  exact hiid.iIndepFun.memLp_of_tendstoInDistribution (fun i ↦ hiid.identDistrib i 0) hν
    ((hiid.iIndepFun.tendstoInDistribution_pi_sum_sub_div_iff hiid.hasLaw).1 hconv) hq 0

/-- **Infinite moments in a stable domain of attraction, for laws.** A law in the domain of
attraction of a stable law with index `α < 2` has an infinite absolute moment of every order
`q > α`. Together with `TauCeti.IsInDomainOfAttraction.memLp_id`, the index is the supremum of the
orders of the finite moments. For `α = 2` the statement fails, as a normal law lies in its own
domain of attraction. -/
theorem IsInDomainOfAttraction.not_memLp_id (h : IsInDomainOfAttraction μ ν)
    (hν : IsStableLawWithIndex α ν) (hα : α < 2) (hq : α < q) : ¬ MemLp id (.ofReal q) μ := by
  obtain ⟨a, b, -, hconv⟩ := isInDomainOfAttraction_iff.1 h
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  rw [← hiid.map_eq 0, memLp_map_measure_iff aestronglyMeasurable_id
    (hiid.measurable 0).aemeasurable]
  exact hiid.iIndepFun.not_memLp_of_tendstoInDistribution (fun i ↦ hiid.identDistrib i 0) hν
    hα ((hiid.iIndepFun.tendstoInDistribution_pi_sum_sub_div_iff hiid.hasLaw).1 hconv) hq 0

/-- **Centering at the mean, for laws.** If `μ` lies in the domain of attraction of a stable law `ν`
with index `α > 1`, then there are norming constants `a n > 0` such that `(S n - n m) / a n`
converges in distribution to `ν` translated by minus its mean, where `S n` is the sum of `n`
independent draws from `μ` and `m` is the mean of `μ`. If `m = 0`, then `S n / a n` converges
without centering. -/
theorem IsInDomainOfAttraction.exists_tendstoInDistribution_sub_mul_integral
    (h : IsInDomainOfAttraction μ ν) (hν : IsStableLawWithIndex α ν) (hα : 1 < α) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧
      TendstoInDistribution (fun n (x : Fin n → ℝ) ↦ (∑ i, x i - n * ∫ y, y ∂μ) / a n) atTop id
        (fun n ↦ Measure.pi fun _ : Fin n ↦ μ) (ν.map fun x ↦ x - ∫ y, y ∂ν) := by
  obtain ⟨a, b, ha, hconv⟩ := isInDomainOfAttraction_iff.1 h
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  have hiff {b : ℕ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ] :=
    hiid.iIndepFun.tendstoInDistribution_pi_sum_sub_div_iff (ν := ρ) (a := a) (b := b) hiid.hasLaw
  refine ⟨a, ha, hiff.2 ?_⟩
  simpa only [(hiid.hasLaw 0).integral_eq] using
    hiid.iIndepFun.tendstoInDistribution_sum_range_sub_mul_integral_div
      (fun i ↦ hiid.identDistrib i 0) hν (hiff.1 hconv) hα

end TauCeti
