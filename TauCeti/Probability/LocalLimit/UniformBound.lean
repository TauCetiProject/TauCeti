/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Analysis.Bochner.CharFun.Basic
import TauCeti.Analysis.SpecificLimits.DoublingGrowth
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.ConvergenceOfTypes
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.LocallyUniform
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Modulus
import TauCeti.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.LocalLimit.Analytic
import TauCeti.Topology.Compactness.Compact
import TauCeti.Topology.MetricSpace.Annulus

/-!
# The uniform bound for sums in a domain of attraction

Let `X 0, X 1, …` be independent identically distributed real random variables with sums `S n`, and
suppose that `(S n - b n) / a n` converges in distribution to a law that is not a point mass. This
file proves that no interval carries more mass under the law of `S n` than its length and the scale
`a n` allow: there is `C` with

  `|a n| P(x ≤ S n ≤ x + h) ≤ C (1 + h)` for all `n`, all real `x` and all `h ≥ 0`.

In particular `|a n|` times the mass of any point is at most `C`. The law of `X 0` may be lattice or
not, and neither the signs of the `a n` nor the centering constants `b n` matter. For intervals of
bounded length this is the upper bound that the local limit theorems of Gnedenko and Stone give,
without the distinction between lattice and nonlattice laws that those theorems need. The factor
`1 + h` cannot be replaced by `h`, since `S n` may have atoms.

## Proof

By Esseen's concentration inequality it is enough to find `δ > 0` such that
`|a n| ∫_{-δ}^{δ} ‖φ(u)‖ ^ n du` is bounded in `n`, where `φ` is the characteristic function of
`X 0`. Let `ψ` be that of the limit law. Then `‖φ(t / a n)‖ ^ n → ‖ψ(t)‖`, uniformly for `t` in a
compact set, and this has two consequences.

* For large `m`, the norming constants satisfy `|a n| ≤ K |a m|` for `m ≤ n ≤ 2 m`: if `a n / a m`
  were large for such `m` and `n`, then `‖φ(t / a n)‖ ^ m` would be close to `‖ψ(0)‖ = 1`, and so
  would `‖φ(t / a n)‖ ^ n`, although it is close to `‖ψ(t)‖`, which is less than one for some `t`.
* There are `s`, `δ` and `q < 1` with `‖φ(u)‖ ^ n ≤ q` for large `n`, `|u| ≤ δ` and `|u a n| > s`.
  Indeed `‖ψ(t)‖ < 1` for `0 < |t| ≤ s`, and by the first point some `m ≤ n` has `|u a m|` in a
  fixed compact subset of `(0, s]`.

Let `m` be about `n / 2 ^ j`. Where `|u a m| ≤ s`, bound `‖φ(u)‖ ^ n` by `1`; elsewhere bound it by
`q ^ (2 ^ j) ‖φ(u)‖ ^ m`, up to replacing `2 ^ j` by a comparable number. The first part contributes
a constant, since `a n / a m` is at most exponential in `j`. In the second the factor
`q ^ (2 ^ j)` outweighs `a n / a m`, so for a suitable `j` the quantity at `n` is at most a constant
plus half the quantity at `m < n`, and it is bounded.

The argument uses neither the stability of the limit law nor the regular variation of `a`.

## Main results

* `ProbabilityTheory.iIndepFun.exists_abs_mul_integral_norm_charFun_pow_le`: the bound for the
  integral of `‖φ‖ ^ n` near the origin.
* `ProbabilityTheory.iIndepFun.exists_abs_mul_measureReal_Icc_le`: the uniform bound.

## References

* F. Caravenna and R. Doney, *Local large deviations and the strong renewal theorem*,
  arXiv:1612.07635, (2.7), where the bound is deduced from the local limit theorems.
* C.-G. Esseen, *On the Kolmogorov–Rogozin inequality for the concentration function*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 5 (1966), 210–216.
-/

public section

open MeasureTheory ProbabilityTheory Filter Metric Set
open scoped Topology

namespace TauCeti

section Modulus

/-! ### Powers of the modulus that converge locally uniformly

The hypothesis `h` says that `‖charFun μ (t / a n)‖ ^ n → ‖charFun ν t‖` as `n → ∞`, locally
uniformly in `t`. In the docstrings, `φ` is the characteristic function of `μ`. -/

variable {μ ν : Measure ℝ} [IsProbabilityMeasure μ] {a : ℕ → ℝ}
  (h : ∀ t, Tendsto (fun x : ℕ × ℝ ↦ ‖charFun μ (x.2 / a x.1)‖ ^ x.1) (atTop ×ˢ 𝓝 t)
    (𝓝 ‖charFun ν t‖))

include h

omit [IsProbabilityMeasure μ] in
/-- The pointwise form of the hypothesis `h`. -/
private theorem tendsto_norm_charFun_div_pow (t : ℝ) :
    Tendsto (fun n ↦ ‖charFun μ (t / a n)‖ ^ n) atTop (𝓝 ‖charFun ν t‖) :=
  (h t).comp (tendsto_id.prodMk tendsto_const_nhds)

/-- The hypothesis `h` at `t = 0` forces `ν` to be a probability measure. -/
private theorem isProbabilityMeasure_of_tendsto : IsProbabilityMeasure ν := by
  have h0 : ‖charFun ν 0‖ = 1 :=
    tendsto_nhds_unique (tendsto_norm_charFun_div_pow h 0) (by simp)
  rw [charFun_zero, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg] at h0
  exact ⟨(ENNReal.toReal_eq_one_iff _).1 h0⟩

/-- The norming constants are eventually nonzero. -/
private theorem eventually_ne_zero {t₀ : ℝ} (ht₀ : ‖charFun ν t₀‖ < 1) :
    ∀ᶠ n in atTop, a n ≠ 0 := by
  filter_upwards [(tendsto_norm_charFun_div_pow h t₀).eventually_ne ht₀.ne] with n hn h0
  simp [h0] at hn

/-- For large `m` the norming constants satisfy `|a n| ≤ K |a m|` for all `m ≤ n ≤ 2 m`. -/
private theorem exists_eventually_abs_le_mul_abs {t₀ : ℝ} (ht₀ : ‖charFun ν t₀‖ < 1) :
    ∃ K ≥ 1, ∀ᶠ m in atTop, ∀ n ≥ m, n ≤ 2 * m → |a n| ≤ K * |a m| := by
  have := isProbabilityMeasure_of_tendsto h
  obtain ⟨c, hc, hc1⟩ := exists_between ((Real.sqrt_lt' one_pos).2 (by simpa using ht₀))
  have hc0 : 0 < c := (Real.sqrt_nonneg _).trans_lt hc
  -- `‖φ(s / a m)‖ ^ m > c` for `|s| < ε` and large `m`, while `‖φ(t₀ / a n)‖ ^ n < c ^ 2`.
  obtain ⟨p, hp, r, hr, hpr⟩ := eventually_prod_iff.1
    ((h 0).eventually (lt_mem_nhds (a := c) (by simpa using hc1)))
  obtain ⟨ε, hε, hεr⟩ := Metric.eventually_nhds_iff_ball.1 hr
  have h1 : ∀ᶠ n in atTop, ‖charFun μ (t₀ / a n)‖ ^ n < c ^ 2 :=
    (tendsto_norm_charFun_div_pow h t₀).eventually (gt_mem_nhds ((Real.sqrt_lt' hc0).1 hc))
  refine ⟨|t₀| / ε + 1, le_add_of_nonneg_left (by positivity), ?_⟩
  filter_upwards [hp, eventually_ne_zero h ht₀, eventually_forall_ge_atTop.2 h1] with m hm ham hm1
    n hmn hn2
  by_contra! hlt
  have han : 0 < |a n| := (by positivity : 0 ≤ (|t₀| / ε + 1) * |a m|).trans_lt hlt
  -- The frequency `t₀ / a n` is `s / a m` for `s = t₀ (a m / a n)`, and `|s| < ε`.
  have hs : t₀ * (a m / a n) ∈ ball (0 : ℝ) ε := by
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_mul, abs_div, mul_div_assoc', div_lt_iff₀ han]
    calc |t₀| * |a m| < ε * ((|t₀| / ε + 1) * |a m|) := by
          have : 0 < ε * |a m| := by positivity
          field_simp
          linarith
      _ < ε * |a n| := by gcongr
  have hcm := hpr hm (hεr _ hs)
  have hfreq : t₀ * (a m / a n) / a m = t₀ / a n := by field_simp
  rw [hfreq] at hcm
  refine ((hm1 n hmn).trans (pow_lt_pow_left₀ hcm hc0.le two_ne_zero)).not_ge ?_
  rw [← pow_mul]
  exact pow_le_pow_of_le_one (norm_nonneg _) (norm_charFun_le_one _) (by omega)

omit [IsProbabilityMeasure μ] in
/-- If the modulus of the characteristic function `ψ` of `ν` is less than one for `0 < |t| ≤ s`,
then `‖φ(t / a n)‖ ^ n` is bounded by some `q < 1` on every annulus `r ≤ |t| ≤ s`, for large `n`. -/
private theorem exists_eventually_norm_charFun_div_pow_le {r s : ℝ} (hr : 0 < r)
    (hlt : ∀ t ≠ 0, |t| ≤ s → ‖charFun ν t‖ < 1) :
    ∃ q, 0 < q ∧ q < 1 ∧ ∀ᶠ n in atTop, ∀ t, r ≤ |t| → |t| ≤ s →
      ‖charFun μ (t / a n)‖ ^ n ≤ q := by
  have hcomp := isCompact_annulus (0 : ℝ) r s
  obtain ⟨ε, hε, hle⟩ := hcomp.exists_forall_le' (f := fun t ↦ 1 - ‖charFun ν t‖) (a := 0)
    (by fun_prop) fun t ht ↦ by
      simp only [mem_ofPred_eq, Real.dist_0_eq_abs] at ht
      exact sub_pos.2 (hlt t (abs_pos.1 (hr.trans_le ht.1)) ht.2)
  refine ⟨max (1 / 2) (1 - ε / 2), by positivity, max_lt (by norm_num) (by linarith), ?_⟩
  filter_upwards [hcomp.eventually_forall_mem_of_tendsto_prod_nhds
    (f := fun n t ↦ ‖charFun μ (t / a n)‖ ^ n) (t := Iio (1 - ε / 2)) isOpen_Iio (fun t _ ↦ h t)
    fun t ht ↦ mem_Iio.2 (by linarith [hle t ht])] with n hn t h1 h2
  exact (mem_Iio.1 (hn t (by simpa using ⟨h1, h2⟩))).le.trans (le_max_right _ _)

/-- There are `s`, `q < 1` and `δ > 0` such that, for large `n`, `‖φ(u)‖ ^ n ≤ q` whenever
`|u| ≤ δ` and `|u a n| > s`. -/
private theorem exists_eventually_norm_charFun_pow_le (hν : ¬ IsDegenerate ν) :
    ∃ s > 0, ∃ q, 0 < q ∧ q < 1 ∧ ∃ δ > 0, ∀ᶠ n in atTop, ∀ u, |u| ≤ δ → s < |u * a n| →
      ‖charFun μ u‖ ^ n ≤ q := by
  have := isProbabilityMeasure_of_tendsto h
  obtain ⟨c, hc, s₀, hs₀, hψ⟩ := exists_pos_mul_sq_le_one_sub_norm_charFun_sq hν
  set s := s₀ / 2
  have hs0 : 0 < s := by positivity
  have hlt (t : ℝ) (ht0 : t ≠ 0) (ht : |t| ≤ s) : ‖charFun ν t‖ < 1 := by
    have := hψ t (ht.trans_lt (half_lt_self hs₀))
    have : 0 < c * t ^ 2 := by positivity
    exact (sq_lt_one_iff₀ (norm_nonneg _)).1 (by linarith)
  have hs1 := hlt s hs0.ne' (abs_of_pos hs0).le
  obtain ⟨K, hK, hgrowth⟩ := exists_eventually_abs_le_mul_abs h hs1
  have hK0 : 0 < K := one_pos.trans_le hK
  obtain ⟨q, hq0, hq1, hbase⟩ :=
    exists_eventually_norm_charFun_div_pow_le h (by positivity : 0 < s / K) hlt
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hgrowth.and (eventually_ne_zero h hs1)).and (hbase.and (eventually_ge_atTop 1)))
  refine ⟨s, hs0, q, hq0, hq1, s / (|a N| + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn u hu
  -- Go up from `N`, where `|u a N| ≤ s`, to the first index at which `|u a n|` exceeds `s`.
  induction n, hn using Nat.le_induction with
  | base =>
    intro hlt'
    rw [le_div_iff₀ (by positivity)] at hu
    rw [abs_mul] at hlt'
    nlinarith [abs_nonneg u]
  | succ n hn ih =>
    intro hsn
    obtain ⟨⟨hgr, han⟩, hbs, hn1⟩ := hN n hn
    refine (pow_le_pow_of_le_one (norm_nonneg _) (norm_charFun_le_one _) n.le_succ).trans ?_
    rcases lt_or_ge s |u * a n| with hlt' | hle'
    · exact ih hlt'
    · have hlow : s / K ≤ |u * a n| := by
        rw [div_le_iff₀ hK0]
        calc s ≤ |u| * |a (n + 1)| := by rw [← abs_mul]; exact hsn.le
          _ ≤ |u| * (K * |a n|) := by gcongr; exact hgr (n + 1) n.le_succ (by omega)
          _ = |u * a n| * K := by rw [abs_mul]; ring
      simpa [han] using hbs (u * a n) hlow hle'

/-- If `ν` is not a point mass, then `|a n|` times the integral of `‖φ‖ ^ n` over some neighbourhood
of `0` is bounded. -/
private theorem exists_abs_mul_integral_norm_charFun_pow_le_of_tendsto (hν : ¬ IsDegenerate ν) :
    ∃ δ > 0, ∃ C, ∀ n, |a n| * ∫ u in -δ..δ, ‖charFun μ u‖ ^ n ≤ C := by
  have := isProbabilityMeasure_of_tendsto h
  obtain ⟨s, hs, q, hq0, hq1, δ, hδ, hsmall⟩ := exists_eventually_norm_charFun_pow_le h hν
  obtain ⟨t₀, ht₀⟩ : ∃ t, ‖charFun ν t‖ < 1 := by
    by_contra! H
    exact hν (isDegenerate_of_forall_norm_charFun_eq_one ν fun t ↦
      (norm_charFun_le_one t).antisymm (H t))
  obtain ⟨K, hK, hgrowth⟩ := exists_eventually_abs_le_mul_abs h ht₀
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hsmall.and (hgrowth.and ((eventually_ne_zero h ht₀).and (eventually_ge_atTop 1))))
  obtain ⟨j, hj⟩ : ∃ j, K ^ 2 * (K ^ j * q ^ 2 ^ j) ≤ 1 / 2 :=
    (((tendsto_pow_mul_pow_pow_atTop_nhds_zero K (by rwa [abs_of_pos hq0])
      one_lt_two).const_mul (K ^ 2)).eventually (ge_mem_nhds (by norm_num))).exists
  -- With `m = n / 2 ^ (j + 1)` one has `|a n| ≤ K ^ (j + 2) |a m|`, and the product at `n` is at
  -- most a constant plus half the product at `m`.
  obtain ⟨C, hC⟩ := bddAbove_range_of_forall_exists_le_add_mul (N := 2 ^ (j + 1) * N)
    (u := fun n ↦ |a n| * ∫ u in -δ..δ, ‖charFun μ u‖ ^ n) (B := K ^ (j + 2) * (2 * s))
    (c := 1 / 2) (by norm_num) (by norm_num) fun n hn ↦ by
      set m := n / 2 ^ (j + 1)
      have hmN : N ≤ m := (Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [mul_comm])
      obtain ⟨hm, -, ham, hm1⟩ := hN m hmN
      have hdiv : 2 ^ (j + 1) * m ≤ n := Nat.mul_div_le n _
      have hlt : n < 2 ^ (j + 1) * (m + 1) := Nat.lt_mul_div_succ n (by positivity)
      have hone : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      rw [pow_succ] at hdiv
      have han : |a n| ≤ K ^ (j + 2) * |a m| :=
        le_pow_mul_of_forall_le_mul (u := fun n ↦ |a n|) hK0 (fun m hm ↦ (hN m hm).2.1) (j + 2)
          hmN (Nat.div_le_self _ _) (by rw [pow_succ]; nlinarith)
      have hKq : K ^ (j + 2) * q ^ 2 ^ j ≤ 1 / 2 := by rw [pow_add]; linarith
      have hI (n : ℕ) : 0 ≤ ∫ u in -δ..δ, ‖charFun μ u‖ ^ n :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
      have hkn : (2 ^ j + 1) * m ≤ n := by nlinarith
      have hJ := Probability.integral_norm_pow_le_two_mul_add_pow_mul (χ := charFun μ)
        (ρ := s / |a m|) (fun u _ ↦ norm_charFun_le_one u) (by positivity) hq0.le hδ.le hkn
        fun u hu hsu ↦ hm u hu (by rwa [abs_mul, ← div_lt_iff₀ (abs_pos.2 ham)])
      refine ⟨m, by nlinarith, ?_⟩
      calc |a n| * ∫ u in -δ..δ, ‖charFun μ u‖ ^ n
          ≤ K ^ (j + 2) * |a m| *
              (2 * (s / |a m|) + q ^ 2 ^ j * ∫ u in -δ..δ, ‖charFun μ u‖ ^ m) :=
            mul_le_mul han hJ (hI n) (by positivity)
        _ = K ^ (j + 2) * (2 * s) +
              K ^ (j + 2) * q ^ 2 ^ j * (|a m| * ∫ u in -δ..δ, ‖charFun μ u‖ ^ m) := by
            field_simp
        _ ≤ K ^ (j + 2) * (2 * s) + 1 / 2 * (|a m| * ∫ u in -δ..δ, ‖charFun μ u‖ ^ m) := by
            gcongr
            exact mul_nonneg (abs_nonneg _) (hI m)
  exact ⟨δ, hδ, C, fun n ↦ hC (mem_range_self n)⟩

end Modulus

/-! ### Sums of independent identically distributed variables -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
  {a b : ℕ → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- **The characteristic function of a sum near the origin.** Let `X 0, X 1, …` be independent
identically distributed real random variables with characteristic function `φ` and sums `S n`, such
that `(S n - b n) / a n` converges in distribution to a law that is not a point mass. Then for some
`δ > 0` the integral of `‖φ‖ ^ n`, the modulus of the characteristic function of `S n`, over
`[-δ, δ]` is at most a constant times `1 / |a n|`; the statement for all `n` is
`|a n| ∫_{-δ}^{δ} ‖φ‖ ^ n ≤ C`. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_abs_mul_integral_norm_charFun_pow_le
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    ∃ δ > 0, ∃ C, ∀ n, |a n| * ∫ t in -δ..δ, ‖charFun (P.map (X 0)) t‖ ^ n ≤ C := by
  have hX (i : ℕ) : AEMeasurable (X i) P := (hident i).aemeasurable_fst
  have hφ (n : ℕ) (t : ℝ) :
      ‖charFun (P.map fun ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) t‖ =
        ‖charFun (P.map (X 0)) (t / a n)‖ ^ n := by
    simp_rw [div_eq_inv_mul _ (a n)]
    rw [charFun_map_mul_comp (by fun_prop), Measure.norm_charFun_map_sub_const,
      (hindep.restrict _).charFun_map_fun_finsetSum_eq_prod fun i _ ↦ hX i]
    simp [fun i ↦ (hident i).map_eq]
  have : IsProbabilityMeasure (P.map (X 0)) := (Measure.isProbabilityMeasure_map_iff (hX 0)).2 ‹_›
  refine exists_abs_mul_integral_norm_charFun_pow_le_of_tendsto (fun t ↦ ?_) hν
  simpa [hφ] using (tendsto_charFun_apply_of_tendsto (hconv.tendsto.comp tendsto_fst)
    (tendsto_snd (f := atTop) (g := 𝓝 t))).norm

/-- **The uniform bound at the scale of the norming constants.** Let `X 0, X 1, …` be independent
identically distributed real random variables with sums `S n`, such that `(S n - b n) / a n`
converges in distribution to a law that is not a point mass. Then there is `C` with
`|a n| P(x ≤ S n ≤ x + h) ≤ C (1 + h)` for every `n`, every real `x` and every `h ≥ 0`. The law of
`X 0` may be lattice or not. For `h = 0` this bounds the mass of a point. -/
theorem _root_.ProbabilityTheory.iIndepFun.exists_abs_mul_measureReal_Icc_le
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    ∃ C, ∀ n x h, 0 ≤ h →
      |a n| * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)} ≤ C * (1 + h) := by
  obtain ⟨δ, hδ, C, hC⟩ := hindep.exists_abs_mul_integral_norm_charFun_pow_le hident hν hconv
  refine ⟨(24 / 23) ^ 2 * (1 + δ⁻¹) * C, fun n x h hh ↦ ?_⟩
  -- Esseen's inequality at radius `h + δ⁻¹` about `x`; the frequencies are at most `δ`.
  have hε : 0 < h + δ⁻¹ := by positivity
  have hεδ : (h + δ⁻¹)⁻¹ ≤ δ := inv_le_of_inv_le₀ hδ (le_add_of_nonneg_left hh)
  have hE := (hindep.restrict (Finset.range n)
    |>.measureReal_abs_finsetSum_sub_le_le_integral_prod_norm_charFun
      (fun i _ ↦ (hident i).aemeasurable_fst) x hε)
  simp only [(hident _).map_eq, Finset.prod_const, Finset.card_range] at hE
  have hcont : Continuous fun t ↦ ‖charFun (P.map (X 0)) t‖ ^ n := by fun_prop
  calc |a n| * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Icc x (x + h)}
      ≤ |a n| * P.real {ω | |∑ i ∈ Finset.range n, X i ω - x| ≤ h + δ⁻¹} := by
        refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (abs_nonneg _)
        rintro ω ⟨h1, h2⟩
        have : 0 < δ⁻¹ := by positivity
        rw [mem_ofPred_eq, abs_le]
        constructor <;> linarith
    _ ≤ |a n| * ((24 / 23) ^ 2 * (h + δ⁻¹) *
          ∫ t in -δ..δ, ‖charFun (P.map (X 0)) t‖ ^ n) := by
        refine mul_le_mul_of_nonneg_left (hE.trans ?_) (abs_nonneg _)
        gcongr
        exact intervalIntegral.integral_mono_interval (by linarith) (by linarith [inv_pos.2 hε])
          hεδ (ae_of_all _ fun _ ↦ by positivity) (hcont.intervalIntegrable _ _)
    _ = (24 / 23) ^ 2 * (h + δ⁻¹) * (|a n| * ∫ t in -δ..δ, ‖charFun (P.map (X 0)) t‖ ^ n) := by
        ring
    _ ≤ (24 / 23) ^ 2 * ((1 + δ⁻¹) * (1 + h)) * C := by
        have : 0 < δ⁻¹ := by positivity
        refine mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) (hC n) ?_
          (by positivity)
        exact mul_nonneg (abs_nonneg _)
          (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity)
    _ = (24 / 23) ^ 2 * (1 + δ⁻¹) * C * (1 + h) := by ring

end TauCeti
