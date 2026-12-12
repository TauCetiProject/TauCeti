/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.IndependentSeries.PartialSum
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.CentralLimitTheorem.Lindeberg
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.IndependentSeries.TwoSeries

/-!
# Kolmogorov's three-series theorem

Let `X i` be independent real random variables and `c > 0`. Write `truncate c x` for `x` when
`|x| ≤ c` and `0` otherwise. Kolmogorov's three-series theorem says that the series `∑ X i`
converges almost surely if and only if the three numerical series

* `∑ P(|X i| > c)`,
* `∑ E[truncate c (X i)]`,
* `∑ Var(truncate c (X i))`

converge (`TauCeti.Probability.ThreeSeries X c μ`). Since the left side does not mention `c`, the
three series converge at one positive level exactly when they converge at every positive level.
Nothing is assumed about the integrability of the `X i`.

Sufficiency combines the first Borel–Cantelli lemma, which shows that almost surely
`X i = truncate c (X i)` for all large `i`, with the two-series theorem for the bounded truncated
variables. For necessity, the terms of an almost surely convergent series tend to `0`, so by the
second Borel–Cantelli lemma the first series converges, and the truncated series converges almost
surely. For independent summands within a common distance of their means, almost sure
convergence of the series forces the variance series to converge
(`TauCeti.Probability.summable_variance_of_ae_exists_tendsto_partialSum`): the modulus of the
characteristic function of a partial sum is a product of factors at most
`exp (-(t² Var(X i) / 6))` for small `t`, so a divergent variance series would make the
characteristic function of the almost sure limit vanish near `0`, against its continuity. Finally
the two-series theorem for the centred truncations makes the series of means converge.

## Main definitions

* `TauCeti.Probability.truncate`: `truncate c x` is `x` if `|x| ≤ c` and `0` otherwise.
* `TauCeti.Probability.ThreeSeries`: the three series of Kolmogorov's criterion at level `c`.

## Main results

* `TauCeti.Probability.summable_variance_of_ae_exists_tendsto_partialSum`: if independent random
  variables stay within a common distance of their means and their series converges almost
  surely, the series of their variances converges.
* `TauCeti.Probability.ae_exists_tendsto_partialSum_iff_threeSeries`: **Kolmogorov's
  three-series theorem**; for independent `X i` and `c > 0`, the series `∑ X i` converges almost
  surely if and only if `ThreeSeries X c μ`.
* `TauCeti.Probability.threeSeries_iff_threeSeries`: for independent `X i`, the three series
  converge at one positive level if and only if they converge at another.

## References

* R. Durrett, *Probability: Theory and Examples*, 5th edition, Theorem 2.5.8 and Example 3.4.12.
* N. Moshayedi, *Lectures on Probability Theory*, arXiv:2010.16280, Lemma 8.13 and
  Theorem 8.14.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset Topology

namespace TauCeti.Probability

/-! ### Truncation -/

/-- Truncation at level `c`: `truncate c x` is `x` when `|x| ≤ c` and `0` otherwise. Both
endpoints `-c` and `c` are kept, unlike `ProbabilityTheory.truncation`, which keeps the half-open
interval `(-c, c]`. -/
noncomputable def truncate (c x : ℝ) : ℝ :=
  if |x| ≤ c then x else 0

/-- The defining formula of `truncate`. -/
theorem truncate_def (c x : ℝ) : truncate c x = if |x| ≤ c then x else 0 := (rfl)

/-- Truncation keeps values of absolute value at most the level. -/
@[simp]
theorem truncate_of_abs_le {c x : ℝ} (h : |x| ≤ c) : truncate c x = x := by
  simp [truncate_def, h]

/-- Truncation sends values of absolute value above the level to `0`. -/
@[simp]
theorem truncate_of_lt_abs {c x : ℝ} (h : c < |x|) : truncate c x = 0 := by
  simp [truncate_def, h.not_ge]

/-- A truncated value is at most `|c|` in absolute value. -/
theorem abs_truncate_le (c x : ℝ) : |truncate c x| ≤ |c| := by
  rcases le_or_gt |x| c with h | h
  · rw [truncate_of_abs_le h]
    exact h.trans (le_abs_self c)
  · simp [truncate_of_lt_abs h]

/-- Truncation at a fixed level is measurable. -/
@[fun_prop]
theorem measurable_truncate (c : ℝ) : Measurable (truncate c) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_id
    measurable_const

/-! ### The three series -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The three series of Kolmogorov's criterion at level `c`: `∑ P(|X i| > c)` is finite, the
series of the means of the truncations `truncate c (X i)` converges, and the series of their
variances is finite. -/
def ThreeSeries (X : ℕ → Ω → ℝ) (c : ℝ) (μ : Measure Ω) : Prop :=
  Summable (fun i ↦ μ.real {ω | c < |X i ω|}) ∧
    (∃ m, Tendsto (fun n ↦ ∑ i ∈ range n, ∫ ω, truncate c (X i ω) ∂μ) atTop (𝓝 m)) ∧
    Summable (fun i ↦ variance (fun ω ↦ truncate c (X i ω)) μ)

/-- The three conditions that make up `ThreeSeries X c μ`. -/
theorem threeSeries_iff {X : ℕ → Ω → ℝ} {c : ℝ} :
    ThreeSeries X c μ ↔ Summable (fun i ↦ μ.real {ω | c < |X i ω|}) ∧
      (∃ m, Tendsto (fun n ↦ ∑ i ∈ range n, ∫ ω, truncate c (X i ω) ∂μ) atTop (𝓝 m)) ∧
      Summable (fun i ↦ variance (fun ω ↦ truncate c (X i ω)) μ) := Iff.rfl

/-- The three series only depend on the `X i` up to almost everywhere equality. -/
theorem threeSeries_congr {X Y : ℕ → Ω → ℝ} {c : ℝ} (h : ∀ i, X i =ᵐ[μ] Y i) :
    ThreeSeries X c μ ↔ ThreeSeries Y c μ := by
  have hP (i : ℕ) : μ.real {ω | c < |X i ω|} = μ.real {ω | c < |Y i ω|} :=
    measureReal_congr <| (h i).mono fun ω hω ↦ by simp [hω]
  have hT (i : ℕ) : (fun ω ↦ truncate c (X i ω)) =ᵐ[μ] fun ω ↦ truncate c (Y i ω) :=
    (h i).mono fun ω hω ↦ by simp [hω]
  simp only [threeSeries_iff, hP, integral_congr_ae (hT _), variance_congr (hT _)]

/-! ### Bounded summands -/

/-- If independent random variables stay within a common distance `K` of their means and their
series converges almost surely, the series of their variances converges. -/
theorem summable_variance_of_ae_exists_tendsto_partialSum (X : ℕ → Ω → ℝ)
    (hind : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ) {K : ℝ}
    (hK : ∀ i, ∀ᵐ ω ∂μ, |X i ω - μ[X i]| ≤ K)
    (hconv : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l)) :
    Summable fun i ↦ variance (X i) μ := by
  have := hind.isProbabilityMeasure
  -- The partial sums converge almost surely, hence in distribution, to a limit `T`.
  set T : Ω → ℝ := fun ω ↦ limUnder atTop fun n ↦ partialSum X n ω
  have hT : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 (T ω)) :=
    hconv.mono fun _ hω ↦ tendsto_nhds_limUnder hω
  have hS (n : ℕ) : AEMeasurable (partialSum X n) μ :=
    (aestronglyMeasurable_partialSum fun i _ ↦ (hX i).aestronglyMeasurable).aemeasurable
  have hdist : TendstoInDistribution (partialSum X) atTop T (fun _ ↦ μ) μ :=
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ (hS n).aestronglyMeasurable) hT).tendstoInDistribution
      hS
  by_contra hns
  have htop : Tendsto (fun n ↦ ∑ i ∈ range n, variance (X i) μ) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun i ↦ variance_nonneg _ _).1 hns
  -- The characteristic function of `T` vanishes at every `t ≠ 0` with `|t| K ≤ 1`.
  have hzero (t : ℝ) (ht0 : t ≠ 0) (htK : |t| * K ≤ 1) : charFun (μ.map T) t = 0 := by
    have hbound (n : ℕ) : ‖charFun (μ.map (partialSum X n)) t‖ ≤
        Real.exp (-(t ^ 2 / 6 * ∑ i ∈ range n, variance (X i) μ)) := by
      rw [show partialSum X n = fun ω ↦ ∑ i ∈ range n, X i ω from funext (partialSum_apply X n),
        (hind.restrict _).charFun_map_fun_finsetSum_eq_prod fun i _ ↦ hX i]
      simp only [Finset.prod_apply, norm_prod]
      rw [mul_sum, ← sum_neg_distrib, Real.exp_sum]
      refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ ?_
      refine (norm_charFun_le_exp_neg_sq_mul_variance_div_six (hX i) (hK i) htK).trans_eq ?_
      rw [mul_div_right_comm]
    have hexp : Tendsto (fun n ↦ Real.exp (-(t ^ 2 / 6 * ∑ i ∈ range n, variance (X i) μ)))
        atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| tendsto_neg_atTop_atBot.comp <|
        htop.const_mul_atTop (by positivity)
    exact tendsto_nhds_unique (hdist.tendsto_charFun t) (squeeze_zero_norm hbound hexp)
  -- This contradicts the continuity of the characteristic function at `0`, where it is `1`.
  have hcont : Tendsto (charFun (μ.map T)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using ((continuous_charFun (μ := μ.map T)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t in 𝓝[≠] (0 : ℝ), charFun (μ.map T) t = 0 := by
    have hlt : ∀ᶠ t in 𝓝 (0 : ℝ), |t| * K < 1 :=
      ((continuous_abs.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).eventually_lt_const
        one_pos
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt] with t ht htK
    exact hzero t ht htK.le
  exact one_ne_zero (tendsto_nhds_unique hcont (tendsto_const_nhds.congr' (hsmall.mono
    fun _ h ↦ h.symm)))

/-! ### The three-series theorem -/

/-- Sufficiency in the three-series theorem: if the three series converge, the series `∑ X i`
converges almost surely. -/
private theorem ae_exists_tendsto_partialSum_of_threeSeries (X : ℕ → Ω → ℝ)
    (hind : iIndepFun X μ) (hX : ∀ i, Measurable (X i)) {c : ℝ} (h : ThreeSeries X c μ) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l) := by
  have := hind.isProbabilityMeasure
  obtain ⟨h1, h2, h3⟩ := h
  let Y : ℕ → Ω → ℝ := fun i ω ↦ truncate c (X i ω)
  have hYind : iIndepFun Y μ := hind.comp (fun _ ↦ truncate c) fun _ ↦ measurable_truncate c
  have hL2 (i : ℕ) : MemLp (Y i) 2 μ :=
    MemLp.of_bound ((measurable_truncate c).comp (hX i)).aestronglyMeasurable |c|
      (ae_of_all _ fun ω ↦ abs_truncate_le c (X i ω))
  -- By the first Borel–Cantelli lemma, almost surely `|X i| ≤ c` for all large `i`.
  have hev : ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, ω ∉ {ω | c < |X i ω|} :=
    TauCeti.MeasureTheory.ae_eventually_notMem_of_eventually_measureReal_le h1
      (Eventually.of_forall fun _ ↦ le_rfl)
  filter_upwards [ae_exists_tendsto_partialSum_of_summable_variance Y hYind hL2 h2 h3, hev]
    with ω hω hevω
  refine (exists_tendsto_partialSum_iff_of_eventually_eq (hevω.mono fun i hi ↦ ?_)).2 hω
  exact (truncate_of_abs_le (not_lt.1 hi)).symm

/-- The terms of an almost surely convergent series are almost surely eventually at most `c > 0`
in absolute value. -/
private theorem ae_eventually_abs_le_of_ae_exists_tendsto_partialSum {X : ℕ → Ω → ℝ} {c : ℝ}
    (hc : 0 < c) (h : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l)) :
    ∀ᵐ ω ∂μ, ∀ᶠ i in atTop, |X i ω| ≤ c := by
  filter_upwards [h] with ω ⟨l, hl⟩
  have h0 : Tendsto (fun i ↦ X i ω) atTop (𝓝 0) := by
    simpa [partialSum_succ] using (hl.comp (tendsto_add_atTop_nat 1)).sub hl
  filter_upwards [Metric.tendsto_nhds.1 h0 c hc] with i hi
  simpa [Real.dist_eq] using hi.le

/-- Necessity in the three-series theorem: if the series `∑ X i` converges almost surely, the
three series converge at every level `c > 0`. -/
private theorem threeSeries_of_ae_exists_tendsto_partialSum (X : ℕ → Ω → ℝ)
    (hind : iIndepFun X μ) (hX : ∀ i, Measurable (X i)) {c : ℝ} (hc : 0 < c)
    (h : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l)) :
    ThreeSeries X c μ := by
  have := hind.isProbabilityMeasure
  have hev := ae_eventually_abs_le_of_ae_exists_tendsto_partialSum hc h
  -- By the second Borel–Cantelli lemma, the first series converges.
  have h1 : Summable fun i ↦ μ.real {ω | c < |X i ω|} := by
    by_contra hns
    have htop : ∑' i, μ {ω | c < |X i ω|} = ⊤ := by
      by_contra h'
      exact hns (ENNReal.summable_toReal h')
    have hone := measure_limsup_eq_one (fun i ↦ measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (hX i)))
      (hind.iIndepSet_preimage (s := fun _ ↦ {x : ℝ | c < |x|})
        fun _ ↦ measurableSet_lt measurable_const continuous_abs.measurable) htop
    have hzero : μ (limsup (fun i ↦ {ω | c < |X i ω|}) atTop) = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hev] with ω hω
      rw [mem_limsup_iff_frequently_mem, not_frequently]
      exact hω.mono fun _ hi ↦ hi.not_gt
    exact zero_ne_one (hzero.symm.trans hone)
  -- The truncated series converges almost surely.
  let Y : ℕ → Ω → ℝ := fun i ω ↦ truncate c (X i ω)
  have hYind : iIndepFun Y μ := hind.comp (fun _ ↦ truncate c) fun _ ↦ measurable_truncate c
  have hYm (i : ℕ) : Measurable (Y i) := (measurable_truncate c).comp (hX i)
  have hYb (i : ℕ) : ∀ᵐ ω ∂μ, |Y i ω| ≤ c :=
    ae_of_all _ fun ω ↦ (abs_truncate_le c (X i ω)).trans_eq (abs_of_pos hc)
  have hYconv : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum Y n ω) atTop (𝓝 l) := by
    filter_upwards [h, hev] with ω hω hevω
    exact (exists_tendsto_partialSum_iff_of_eventually_eq
      (hevω.mono fun i hi ↦ (truncate_of_abs_le hi).symm)).1 hω
  -- The truncations stay within `2 c` of their means, so their variances are summable.
  have hYc (i : ℕ) : ∀ᵐ ω ∂μ, |Y i ω - μ[Y i]| ≤ 2 * c := by
    have hm : |μ[Y i]| ≤ c := by
      simpa using norm_integral_le_of_norm_le_const (f := Y i) (C := c)
        ((hYb i).mono fun ω h ↦ by rwa [Real.norm_eq_abs])
    filter_upwards [hYb i] with ω hω
    linarith [abs_sub (Y i ω) μ[Y i]]
  have h3 : Summable fun i ↦ variance (Y i) μ :=
    summable_variance_of_ae_exists_tendsto_partialSum Y hYind (fun i ↦ (hYm i).aemeasurable) hYc
      hYconv
  -- The centred truncated series converges almost surely, hence so does the series of means.
  have hL2 (i : ℕ) : MemLp (Y i) 2 μ := MemLp.of_bound (hYm i).aestronglyMeasurable c (hYb i)
  obtain ⟨ω, ⟨l₁, h₁⟩, ⟨l₂, h₂⟩⟩ := (hYconv.and
    (ae_exists_tendsto_partialSum_sub_integral_of_summable_variance Y hYind hL2 h3)).exists
  refine ⟨h1, ⟨l₁ - l₂, (h₁.sub h₂).congr fun n ↦ ?_⟩, h3⟩
  simp [Y, partialSum_apply, sum_sub_distrib]

/-- **Kolmogorov's three-series theorem.** For independent real random variables `X i` and a
level `c > 0`, the series `∑ X i` converges almost surely if and only if `∑ P(|X i| > c)` is
finite, the series of the means of the truncations `truncate c (X i)` converges, and the series
of their variances is finite. -/
theorem ae_exists_tendsto_partialSum_iff_threeSeries (X : ℕ → Ω → ℝ) (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ) {c : ℝ} (hc : 0 < c) :
    (∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l)) ↔ ThreeSeries X c μ := by
  -- Pass to a measurable modification, which has the same partial sums almost surely.
  obtain ⟨X', hX'm, hXX', -, hind'⟩ :=
    hind.exists_measurable_ae_eq (s := Set.univ) (fun i _ ↦ hX i) 0
  have hae : ∀ᵐ ω ∂μ, ∀ i, X i ω = X' i ω := ae_all_iff.2 fun i ↦ hXX' i (Set.mem_univ i)
  have hconv : (∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l)) ↔
      ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ partialSum X' n ω) atTop (𝓝 l) := by
    refine eventually_congr ?_
    filter_upwards [hae] with ω hω
    exact exists_tendsto_partialSum_iff_of_eventually_eq (.of_forall hω)
  rw [hconv, threeSeries_congr fun i ↦ hXX' i (Set.mem_univ i)]
  exact ⟨threeSeries_of_ae_exists_tendsto_partialSum X' hind' hX'm hc,
    ae_exists_tendsto_partialSum_of_threeSeries X' hind' hX'm⟩

/-- For independent real random variables, the three series of Kolmogorov's criterion converge at
one positive level if and only if they converge at any other positive level. -/
theorem threeSeries_iff_threeSeries (X : ℕ → Ω → ℝ) (hind : iIndepFun X μ)
    (hX : ∀ i, AEMeasurable (X i) μ) {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ThreeSeries X c μ ↔ ThreeSeries X d μ :=
  (ae_exists_tendsto_partialSum_iff_threeSeries X hind hX hc).symm.trans
    (ae_exists_tendsto_partialSum_iff_threeSeries X hind hX hd)

end TauCeti.Probability
