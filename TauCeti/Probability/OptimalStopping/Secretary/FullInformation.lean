/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.HittingTime
import TauCeti.Algebra.BigOperators.Finset.Erase
import TauCeti.Algebra.Order.Field.OneAddInvPow
import TauCeti.Analysis.MeanInequalities.ProdOneAdd
import TauCeti.Probability.Cdf
import TauCeti.Probability.Independence.Filtration
import TauCeti.Probability.OptimalStopping.Odds.Optimality
import TauCeti.Probability.Process.StoppedValue

/-!
# Choosing the maximum of independent observations with full information

A gambler observes real numbers `X 0, …, X n` one at a time and may stop once, irrevocably,
using everything seen so far; the gambler wins when the observation at the stopping time is the
largest of all `n + 1`. The laws of the observations are known and may differ from one another.

For independent observations whose laws, except possibly that of `X 0`, have no atoms, some
stopping time of the natural filtration wins with probability at least `(n / (n + 1)) ^ n`. The
proof uses a single-level rule: for a well-chosen level `z`, stop at the first observation above
`z`, or at the last one if there is none. Such a rule wins whenever exactly one observation
exceeds `z`. With `F i z = P(X i ≤ z)`, the level is chosen so that the
odds `(1 - F i z) / F i z` of the observations `X 1, …, X n` sum to one. The probability that
exactly one of them exceeds `z` then equals the probability `A = ∏ F i z` that none of them does,
so whatever `X 0` does, exactly one observation of all `n + 1` exceeds `z` with probability `A`.
Since the odds sum to one, the inequality of arithmetic and geometric means
(`Real.prod_one_add_le_one_add_div_card_pow`) gives `A ≥ (n / (n + 1)) ^ n`.

The bound is sharp. Let `X 0` be uniform on `(0, 1)` and, for `1 ≤ i ≤ n`, let `X i` be uniform on
`(i + 1, i + 2)` with probability `1 / (n + 1)` and uniform on `(-i - 1, -i)` otherwise. Almost
surely the positive values among `X 0, …, X n` then increase with the index, so the largest
observation is the last positive one. Selecting it is the odds problem for the trials `X i > 0`,
with success probabilities `1, 1 / (n + 1), …, 1 / (n + 1)`, and Bruss's odds theorem
(`TauCeti.integral_stoppedValue_lastSuccessReward_le`) bounds its value by `(n / (n + 1)) ^ n`: the
odds threshold is trial `1`, from which the `n` odds `1 / n` sum to one.

## Main results

* `TauCeti.exists_stoppingTime_pow_le_bestChoice`: for independent strongly measurable real
  observations `X 0, …, X n` such that `X 1, …, X n` have no atoms, some stopping time `τ ≤ n` of
  the natural filtration selects the largest observation with probability at least
  `(n / (n + 1)) ^ n`.
* `TauCeti.bestChoice_le_pow_of_extremal`: for the extremal laws above, no stopping time `τ ≤ n`
  of the natural filtration does better than `(n / (n + 1)) ^ n`.
* `TauCeti.isGreatest_bestChoice_of_extremal`: for the extremal laws, `(n / (n + 1)) ^ n` is the
  optimal probability of selecting the largest observation.

## References

* P. C. Allaart and J. A. Islas, *A sharp lower bound for choosing the maximum of an independent
  sequence*, arXiv:1511.02211v2 (2016), Theorem 1.1, its proof and Lemma 3.2, for the bound and
  the extremal laws. The proof of the bound here does not reduce to two-point
  laws as theirs does: it uses one level, at which the odds of the later observations sum to one,
  as in Bruss's odds theorem.
* F. T. Bruss, *Sum the odds to one and stop*, Ann. Probab. 28 (2000), 1384–1391.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal

namespace TauCeti

/-- When `G i ≤ 1 / 2` for one index `i`, the probability that exactly one of independent events
of probabilities `1 - G j` occurs is at least the probability that none occurs. -/
private lemma prod_le_sum_prod_ite {ι : Type*} [Fintype ι] [DecidableEq ι] {G : ι → ℝ}
    (h0 : ∀ j, 0 ≤ G j) (h1 : ∀ j, G j ≤ 1) {i : ι} (hi : G i ≤ 1 / 2) :
    ∏ j, G j ≤ ∑ k, ∏ j, (if j = k then 1 - G j else G j) := by
  have hnonneg (k : ι) : 0 ≤ ∏ j, (if j = k then 1 - G j else G j) :=
    Finset.prod_nonneg fun j _ ↦ by split_ifs <;> linarith [h0 j, h1 j]
  refine le_trans ?_ (Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ i))
  rw [Finset.prod_ite_eq_mul_prod_erase (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_mul_of_nonneg_right (by linarith) (Finset.prod_nonneg fun j _ ↦ h0 j)

/-- **The level.** For continuous functions `G i` with values in `[0, 1]`, all tending to `1` at
`+∞` and one of them tending to `0` at `-∞`, there is a level `z` at which every `G i z` is at
least `1 / 2` and
`∑ k, ∏ j, (if j = k then 1 - G j z else G j z) = ∏ j, G j z`. For distribution functions this
says that exactly one observation exceeds `z` as often as none does. The level is the largest zero
of the difference of the two sides. -/
private lemma exists_level {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : ι → ℝ → ℝ} (hc : ∀ i, Continuous (G i)) (h0 : ∀ i z, 0 ≤ G i z)
    (h1 : ∀ i z, G i z ≤ 1) {i₀ : ι} (hbot : Tendsto (G i₀) atBot (𝓝 0))
    (htop : ∀ i, Tendsto (G i) atTop (𝓝 1)) :
    ∃ z, (∀ i, 1 / 2 ≤ G i z) ∧
      ∑ k, ∏ j, (if j = k then 1 - G j z else G j z) = ∏ j, G j z := by
  set h : ℝ → ℝ := fun z ↦ ∑ k, ∏ j, (if j = k then 1 - G j z else G j z) - ∏ j, G j z
  have hcont : Continuous h := by
    refine (continuous_finsetSum _ fun k _ ↦ continuous_finsetProd _ fun j _ ↦ ?_).sub
      (continuous_finsetProd _ fun j _ ↦ hc j)
    split_ifs
    exacts [continuous_const.sub (hc j), hc j]
  -- `h` is nonnegative wherever some `G i` is at most `1 / 2`.
  have hpos (z : ℝ) (i : ι) (hi : G i z ≤ 1 / 2) : 0 ≤ h z :=
    sub_nonneg.2 (prod_le_sum_prod_ite (h0 · z) (h1 · z) hi)
  -- Each factor of each term of the sum tends to its value at `G j = 1`.
  have hfac (k j : ι) : Tendsto (fun z ↦ if j = k then 1 - G j z else G j z) atTop
      (𝓝 (if j = k then 1 - 1 else 1)) := by
    split_ifs
    exacts [tendsto_const_nhds.sub (htop j), htop j]
  -- `h` tends to `-1` at `+∞`.
  have hlim : Tendsto h atTop (𝓝 (-1)) := by
    have := (tendsto_finsetSum Finset.univ fun k _ ↦ tendsto_finsetProd Finset.univ
      fun j _ ↦ hfac k j).sub (tendsto_finsetProd Finset.univ fun j _ ↦ htop j)
    simpa using this
  set S := {z | 0 ≤ h z}
  obtain ⟨z₀, hz₀⟩ :=
    (hbot.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hne : S.Nonempty := ⟨z₀, hpos z₀ i₀ hz₀⟩
  obtain ⟨b, hb⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)))
  have hbdd : BddAbove S :=
    ⟨b, fun z hz ↦ le_of_not_gt fun hbz ↦ (not_le.2 (hb z hbz.le)) hz⟩
  have hclosed : IsClosed S := isClosed_le continuous_const hcont
  set z := sSup S
  -- Above `z` the function `h` is negative, so every `G i` exceeds `1 / 2` there.
  have habove (y : ℝ) (hy : y ∈ Ioi z) : h y < 0 :=
    lt_of_not_ge fun hy' ↦ (not_le.2 hy) (le_csSup hbdd hy')
  have hG (y : ℝ) (hy : y ∈ Ioi z) (i : ι) : 1 / 2 ≤ G i y :=
    le_of_not_ge fun hi ↦ (not_le.2 (habove y hy)) (hpos y i hi)
  refine ⟨z, fun i ↦ ?_, ?_⟩
  · exact ge_of_tendsto ((hc i).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y hy ↦ hG y hy i)
  · have hle : h z ≤ 0 := le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun y hy ↦ (habove y hy).le)
    have hge : 0 ≤ h z := hclosed.csSup_mem hne hbdd
    exact sub_eq_zero.1 (le_antisymm hle hge)

/-- **The arithmetic–geometric mean step.** If the positive numbers `g i` satisfy
`∑ k, ∏ j, (if j = k then 1 - g j else g j) = ∏ j, g j`, that is if the odds `(1 - g i) / g i`
sum to one, then their product is at least `(m / (m + 1)) ^ m`, `m` the number of indices. -/
private lemma pow_le_prod_of_sum_prod_ite_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : ι → ℝ} (hg : ∀ i, 0 < g i)
    (h : ∑ k, ∏ j, (if j = k then 1 - g j else g j) = ∏ j, g j) :
    ((Fintype.card ι : ℝ) / (Fintype.card ι + 1)) ^ Fintype.card ι ≤ ∏ j, g j := by
  have hP : 0 < ∏ j, g j := Finset.prod_pos fun j _ ↦ hg j
  -- Each term of the sum is the odds of `k` times the product.
  have hterm (k : ι) : ∏ j, (if j = k then 1 - g j else g j) = (1 / g k - 1) * ∏ j, g j := by
    rw [Finset.prod_ite_eq_mul_prod_erase (Finset.mem_univ k),
      ← Finset.mul_prod_erase _ g (Finset.mem_univ k), ← mul_assoc]
    congr 1
    field_simp [(hg k).ne']
  simp_rw [hterm, ← Finset.sum_mul] at h
  -- The odds `1 / g k - 1` sum to one.
  have hamgm := Real.prod_one_add_le_one_add_div_card_pow (s := Finset.univ)
    (fun k _ ↦ by linarith [one_div_pos.2 (hg k)])
    (mul_right_cancel₀ hP.ne' (h.trans (one_mul _).symm)).le
  simp only [add_sub_cancel, Finset.card_univ, Finset.prod_div_distrib,
    Finset.prod_const_one] at hamgm
  calc ((Fintype.card ι : ℝ) / (Fintype.card ι + 1)) ^ Fintype.card ι
      = ((1 + 1 / (Fintype.card ι : ℝ)) ^ Fintype.card ι)⁻¹ := by
        rw [div_add_one_pow_eq_inv, one_div]
    _ ≤ (1 / ∏ j, g j)⁻¹ := inv_anti₀ (by positivity) hamgm
    _ = ∏ j, g j := by rw [one_div, inv_inv]

/-- The probability that exactly one of independent `X 0, …, X n` exceeds `z`, split according to
whether `X 0` does. With `F i = P(X i ≤ z)` it is `(1 - F 0) * ∏ k, F (k + 1)` plus `F 0` times the
probability that exactly one of `X 1, …, X n` exceeds `z`. -/
private lemma measureReal_iUnion_iInter_preimage_ite {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun (fun i : Fin (n + 1) ↦ X i) μ) (z : ℝ) :
    μ.real (⋃ j : Fin (n + 1), ⋂ i : Fin (n + 1), X i ⁻¹' (if i = j then Ioi z else Iic z)) =
      (1 - μ.real (X 0 ⁻¹' Iic z)) * ∏ k : Fin n, μ.real (X (k + 1) ⁻¹' Iic z) +
        μ.real (X 0 ⁻¹' Iic z) * ∑ m : Fin n, ∏ k : Fin n,
          (if k = m then 1 - μ.real (X (k + 1) ⁻¹' Iic z) else μ.real (X (k + 1) ⁻¹' Iic z)) := by
  set E : Fin (n + 1) → Set Ω := fun j ↦ ⋂ i : Fin (n + 1), X i ⁻¹' (if i = j then Ioi z else Iic z)
  -- The events `E j` are disjoint: `X j` exceeds `z` on `E j` and not on `E k` for `k ≠ j`.
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro j k hjk
    refine Set.disjoint_left.2 fun ω hj hk ↦ ?_
    have h1 : z < X j ω := by simpa using mem_iInter.1 hj j
    have h2 : X j ω ≤ z := by simpa [hjk] using mem_iInter.1 hk j
    exact (not_le.2 h1) h2
  have hmeas (j : Fin (n + 1)) : MeasurableSet (E j) :=
    MeasurableSet.iInter fun i ↦ (hX i) (by split_ifs <;> measurability)
  -- By independence, `E j` has probability `∏ i, (if i = j then 1 - F i else F i)`.
  have hE (j : Fin (n + 1)) : μ.real (E j) = ∏ i : Fin (n + 1),
      (if i = j then 1 - μ.real (X i ⁻¹' Iic z) else μ.real (X i ⁻¹' Iic z)) := by
    rw [measureReal_def, hindep.meas_iInter fun i ↦ ⟨_, by split_ifs <;> measurability, rfl⟩,
      ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs
    · rw [← compl_Iic, preimage_compl, ← measureReal_def,
        probReal_compl_eq_one_sub ((hX i) measurableSet_Iic)]
    · rfl
  rw [measureReal_iUnion_fintype hdisj hmeas, Fin.sum_univ_succ]
  simp only [hE, Fin.prod_univ_succ, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm, ↓reduceIte,
    Fin.succ_inj, Fin.val_zero, Fin.val_succ, Finset.mul_sum]

/-- The rule that stops at the first of `X 0, …, X n` above `z` selects the largest of them when
exactly one of them exceeds `z`. -/
private lemma stoppedValue_hittingBtwn_eq_sup' {Ω : Type*} {n : ℕ} {X : ℕ → Ω → ℝ} {z : ℝ}
    {ω : Ω} {j : Fin (n + 1)}
    (hω : ω ∈ ⋂ i : Fin (n + 1), X i ⁻¹' (if i = j then Ioi z else Iic z)) :
    stoppedValue X (fun ω ↦ ((Function.hittingBtwn (X · ω) (Ioi z) 0 n : ℕ) : WithTop ℕ)) ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦ X i ω := by
  simp only [mem_iInter, mem_preimage] at hω
  have hj : z < X j ω := by simpa using hω j
  -- Every other observation up to `n` is at most `z`.
  have hother (i : ℕ) (hi : i ≤ n) (hij : i ≠ j) : X i ω ≤ z := by
    have := hω ⟨i, Nat.lt_succ_of_le hi⟩
    rwa [ite_eq_right (fun h ↦ hij (congrArg Fin.val h)), mem_Iic] at this
  have hjn : (j : ℕ) ≤ n := Nat.lt_succ_iff.1 j.isLt
  have hhit : Function.hittingBtwn (X · ω) (Ioi z) 0 n = j := by
    have hmem := Function.hittingBtwn_mem (f := (X · ω)) (A := Ioi z) (t₀ := 0) (t₁ := n)
      ⟨j, ⟨Nat.zero_le _, hjn⟩, hj⟩
    by_contra hne
    exact (not_le.2 (mem_Ioi.1 hmem)) (hother _ (Function.hittingBtwn_le _ _ _ _) hne)
  rw [stoppedValue_of_eq (ω := ω) (Nat.cast_withTop (Function.hittingBtwn (X · ω) (Ioi z) 0 n)),
    hhit]
  refine le_antisymm (Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_range.2 j.isLt))
    (Finset.sup'_le _ _ fun i hi ↦ ?_)
  by_cases hij : i = j
  · rw [hij]
  · exact (hother i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)) hij).trans hj.le

/-- **A lower bound for choosing the maximum with full information** (Allaart and Islas,
Theorem 1.1). Let `X 0, …, X n` be independent strongly measurable real random variables such that
`X 1, …, X n` have no atoms. Then some stopping time `τ ≤ n` of the natural filtration of `X`
selects the largest of `X 0, …, X n` with probability at least `(n / (n + 1)) ^ n`.

The proof takes the rule that stops at the first observation above a suitable level `z`, or at
`n`. -/
theorem exists_stoppingTime_pow_le_bestChoice {Ω : Type*} {m0 : MeasurableSpace Ω}
    {μ : Measure Ω} {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ i, StronglyMeasurable (X i))
    (hindep : iIndepFun (fun i : Fin (n + 1) ↦ X i) μ)
    (hatom : ∀ i ∈ Finset.Icc 1 n, ∀ x, μ {ω | X i ω = x} = 0) :
    ∃ τ : Ω → WithTop ℕ, IsStoppingTime (Filtration.natural X hX) τ ∧ (∀ ω, τ ω ≤ n) ∧
      ((n : ℝ) / (n + 1)) ^ n ≤ μ.real {ω | stoppedValue X τ ω =
        (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦ X i ω} := by
  have := hindep.isProbabilityMeasure
  have hXm (i : ℕ) : Measurable (X i) := (hX i).measurable
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- With one observation, stopping at once always wins.
    refine ⟨fun _ ↦ 0, isStoppingTime_const _ 0, fun _ ↦ le_rfl, ?_⟩
    simp [stoppedValue]
  -- The distribution functions of `X 1, …, X n` are continuous.
  have hcont (k : Fin n) : Continuous (cdf (μ.map (X (k + 1)))) := by
    have : NullSingletonClass (μ.map (X (k + 1))) := ⟨fun x ↦ by
      rw [Measure.map_apply (hXm _) (measurableSet_singleton x)]
      exact hatom (k + 1) (Finset.mem_Icc.2 ⟨by omega, by omega⟩) x⟩
    exact Measure.continuous_cdf_of_noAtoms _
  -- The level `z` at which the odds of `X 1, …, X n` exceeding it sum to one.
  obtain ⟨z, hhalf, hlevel⟩ := exists_level (G := fun k : Fin n ↦ cdf (μ.map (X (k + 1)))) hcont
    (fun _ _ ↦ cdf_nonneg _ _) (fun _ _ ↦ cdf_le_one _ _) (i₀ := ⟨0, hn⟩) (tendsto_cdf_atBot _)
    (fun _ ↦ tendsto_cdf_atTop _)
  simp only [Measure.cdf_map μ _ (hXm _).aemeasurable z] at hhalf hlevel
  refine ⟨fun ω ↦ ((Function.hittingBtwn (X · ω) (Ioi z) 0 n : ℕ) : WithTop ℕ),
    (Filtration.stronglyAdapted_natural hX).adapted.isStoppingTime_hittingBtwn measurableSet_Ioi,
    fun ω ↦ WithTop.coe_le_coe.2 (Function.hittingBtwn_le _ _ _ _), ?_⟩
  -- The rule wins when exactly one observation exceeds `z`, which has probability
  -- `∏ k, P(X (k + 1) ≤ z)` whatever the law of `X 0`.
  refine le_trans ?_ (measureReal_mono (iUnion_subset fun j ω hω ↦
    stoppedValue_hittingBtwn_eq_sup' (j := j) hω))
  rw [measureReal_iUnion_iInter_preimage_ite hXm hindep z, hlevel, ← add_mul, sub_add_cancel,
    one_mul]
  -- The arithmetic–geometric mean inequality bounds that probability below.
  simpa using pow_le_prod_of_sum_prod_ite_eq (g := fun k : Fin n ↦ μ.real (X (k + 1) ⁻¹' Iic z))
    (fun k ↦ by linarith [hhalf k]) hlevel

/-! ### Sharpness: the extremal laws -/

/-- In the extremal family, almost surely `X 0` lies in `(0, 1)` and each `X i`, `1 ≤ i ≤ n`, in
one of the two intervals carrying its law. -/
private lemma ae_mem_of_extremal {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} {n : ℕ}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hlaw₀ : μ.map (X 0) = volume.restrict (Ioo 0 1))
    (hlaw : ∀ i ∈ Finset.Icc 1 n, μ.map (X i) =
      ((n : ℝ≥0∞) + 1)⁻¹ • volume.restrict (Ioo ((i : ℝ) + 1) (i + 2)) +
        ((n : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹) • volume.restrict (Ioo (-(i : ℝ) - 1) (-i))) :
    ∀ᵐ ω ∂μ, X 0 ω ∈ Ioo 0 1 ∧ ∀ i ∈ Finset.Icc 1 n,
      X i ω ∈ Ioo ((i : ℝ) + 1) (i + 2) ∪ Ioo (-(i : ℝ) - 1) (-i) := by
  refine (ae_of_ae_map (hX 0).aemeasurable ?_).and
    ((Filter.eventually_all_finset _).2 fun i hi ↦ ae_of_ae_map (hX i).aemeasurable ?_)
  · rw [hlaw₀]
    exact ae_restrict_mem measurableSet_Ioo
  · rw [hlaw i hi, ae_add_measure_iff]
    exact ⟨Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioo).mono fun _ ↦ Or.inl) _,
      Measure.ae_smul_measure ((ae_restrict_mem measurableSet_Ioo).mono fun _ ↦ Or.inr) _⟩

/-- In the extremal family, `X 0` is positive almost surely and `X i`, `1 ≤ i ≤ n`, is positive
with probability `1 / (n + 1)`. -/
private lemma measureReal_pos_of_extremal {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ i, Measurable (X i))
    (hlaw₀ : μ.map (X 0) = volume.restrict (Ioo 0 1))
    (hlaw : ∀ i ∈ Finset.Icc 1 n, μ.map (X i) =
      ((n : ℝ≥0∞) + 1)⁻¹ • volume.restrict (Ioo ((i : ℝ) + 1) (i + 2)) +
        ((n : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹) • volume.restrict (Ioo (-(i : ℝ) - 1) (-i)))
    {j : ℕ} (hj : j < n + 1) :
    (if j = 0 then 1 else 1 / ((n : ℝ) + 1)) = μ.real {ω | X j ω ∈ Ioi (0 : ℝ)} := by
  have hmap : μ.real {ω | X j ω ∈ Ioi (0 : ℝ)} = (μ.map (X j)).real (Ioi 0) :=
    (map_measureReal_apply (hX j) measurableSet_Ioi).symm
  have hj₀ : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  rw [hmap]
  rcases Nat.eq_zero_or_pos j with rfl | hj₁
  · rw [hlaw₀, measureReal_def, Measure.restrict_apply measurableSet_Ioi,
      inter_eq_right.2 Ioo_subset_Ioi_self, Real.volume_Ioo]
    simp
  -- The upper interval lies in `(0, ∞)` and the lower one does not meet it.
  have hI : Ioi (0 : ℝ) ∩ Ioo ((j : ℝ) + 1) (j + 2) = Ioo ((j : ℝ) + 1) (j + 2) :=
    inter_eq_right.2 fun x hx ↦ mem_Ioi.2 (by linarith [hx.1])
  have hJ : Ioi (0 : ℝ) ∩ Ioo (-(j : ℝ) - 1) (-j) = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ by linarith [hx.2.2, mem_Ioi.1 hx.1]
  have hn₁ : ((n : ℝ≥0∞) + 1).toReal = n + 1 := by
    rw [← Nat.cast_add_one, ENNReal.toReal_natCast, Nat.cast_add_one]
  rw [hlaw j (Finset.mem_Icc.2 ⟨hj₁, by omega⟩)]
  simp [hj₁.ne', measureReal_def, Measure.restrict_apply measurableSet_Ioi, hI, hJ,
    ENNReal.toReal_inv, hn₁]
  norm_num

/-- In the extremal family, an observation `X k` that is the largest of `X 0, …, X n` is positive,
and every later observation is not: the positive values of `X 0, …, X n` increase with the
index. -/
private lemma pos_and_forall_le_zero_of_extremal {n : ℕ} {x : ℕ → ℝ} (h₀ : x 0 ∈ Ioo 0 1)
    (h : ∀ i ∈ Finset.Icc 1 n, x i ∈ Ioo ((i : ℝ) + 1) (i + 2) ∪ Ioo (-(i : ℝ) - 1) (-i))
    {k : ℕ} (hk : k ≤ n) (hmax : ∀ j ≤ n, x j ≤ x k) :
    0 < x k ∧ ∀ l ∈ Finset.Ioo k (n + 1), ¬0 < x l := by
  have hpos : 0 < x k := h₀.1.trans_le (hmax 0 (Nat.zero_le _))
  -- The largest observation lies below `k + 2`.
  have hub : x k < k + 2 := by
    rcases Nat.eq_zero_or_pos k with rfl | hk₀
    · simpa using h₀.2.trans one_lt_two
    · rcases h k (Finset.mem_Icc.2 ⟨hk₀, hk⟩) with h' | h'
      · exact h'.2
      · linarith [h'.2, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨hpos, fun l hl hpos' ↦ ?_⟩
  obtain ⟨hkl, hln⟩ := Finset.mem_Ioo.1 hl
  -- A later positive observation lies above `l + 1 ≥ k + 2`.
  rcases h l (Finset.mem_Icc.2 ⟨by omega, by omega⟩) with h' | h'
  · have hkl' : (k : ℝ) + 2 ≤ l + 1 := by exact_mod_cast (by omega : k + 2 ≤ l + 1)
    linarith [h'.1, hmax l (by omega)]
  · linarith [h'.2, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]

/-- The odds problem behind the extremal family: a sure success followed by `n ≥ 1` trials of
success probability `1 / (n + 1)` has odds threshold `1` and value `(n / (n + 1)) ^ n`. -/
private lemma oneSuccessProb_oddsThreshold_extremal {n : ℕ} (hn : n ≠ 0) :
    oneSuccessProb (fun j ↦ if j = 0 then 1 else 1 / ((n : ℝ) + 1))
      (oddsThreshold (fun j ↦ if j = 0 then 1 else 1 / ((n : ℝ) + 1)) (n + 1)) (n + 1) =
      ((n : ℝ) / (n + 1)) ^ n := by
  set p : ℕ → ℝ := fun j ↦ if j = 0 then 1 else 1 / ((n : ℝ) + 1)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have hn₀ : (n : ℝ) ≠ 0 := hn'.ne'
  have hpj {j k : ℕ} (hk : 1 ≤ k) (hj : j ∈ Finset.Ico k (n + 1)) :
      p j = 1 / ((n : ℝ) + 1) := by
    simp only [p, ite_eq_right_iff]
    have := (Finset.mem_Ico.1 hj).1
    omega
  have hp₁ {j k : ℕ} (hk : 1 ≤ k) (hj : j ∈ Finset.Ico k (n + 1)) : p j < 1 := by
    rw [hpj hk hj, div_lt_one (by positivity)]
    linarith
  -- From trial `k ≥ 1` on, every odds is `1 / n`.
  have hsum {k : ℕ} (hk : 1 ≤ k) :
      ∑ j ∈ Finset.Ico k (n + 1), p j / (1 - p j) = ((n + 1 - k : ℕ) : ℝ) / n := by
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hpj hk hj], Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul]
    field_simp
    rw [add_sub_cancel_right, mul_div_cancel_right₀ _ hn₀]
  have hs : oddsThreshold p (n + 1) = 1 := by
    refine le_antisymm (le_of_not_gt fun h ↦ ?_) (le_oddsThreshold ?_)
    · have h2 := (le_oddsThreshold_iff (fun j _ ↦ ?_) two_ne_zero).1 h
      · rw [prod_le_oneSuccessProb_iff_one_le_sum_div fun j hj ↦ hp₁ one_le_two hj,
          hsum one_le_two, one_le_div hn', Nat.cast_le] at h2
        omega
      · simp only [p]
        split_ifs
        · norm_num
        · exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    · rw [prod_le_oneSuccessProb_iff_one_le_sum_div fun j hj ↦ hp₁ le_rfl hj, hsum le_rfl,
        Nat.add_sub_cancel, div_self hn'.ne']
  rw [hs, oneSuccessProb_eq_prod_mul_sum_div fun j hj ↦ (hp₁ le_rfl hj).ne, hsum le_rfl,
    Nat.add_sub_cancel, div_self hn'.ne', mul_one,
    Finset.prod_congr rfl fun j hj ↦ by rw [hpj le_rfl hj], Finset.prod_const, Nat.card_Ico,
    Nat.add_sub_cancel]
  congr 1
  field_simp
  ring

/-- **The lower bound for full information is sharp** (Allaart and Islas, proof of Theorem 1.1).
Let `X 0, …, X n` be independent strongly measurable real random variables, `X 0` uniform on
`(0, 1)` and, for `1 ≤ i ≤ n`, `X i` uniform on `(i + 1, i + 2)` with probability `1 / (n + 1)` and
uniform on `(-i - 1, -i)` otherwise. Then no stopping time `τ ≤ n` of the natural filtration of `X`
selects the largest of `X 0, …, X n` with probability above `(n / (n + 1)) ^ n`, the bound of
`TauCeti.exists_stoppingTime_pow_le_bestChoice`. -/
theorem bestChoice_le_pow_of_extremal {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ i, StronglyMeasurable (X i))
    (hindep : iIndepFun (fun i : Fin (n + 1) ↦ X i) μ)
    (hlaw₀ : μ.map (X 0) = volume.restrict (Ioo 0 1))
    (hlaw : ∀ i ∈ Finset.Icc 1 n, μ.map (X i) =
      ((n : ℝ≥0∞) + 1)⁻¹ • volume.restrict (Ioo ((i : ℝ) + 1) (i + 2)) +
        ((n : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹) • volume.restrict (Ioo (-(i : ℝ) - 1) (-i)))
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime (Filtration.natural X hX) τ)
    (hτn : ∀ ω, τ ω ≤ n) :
    μ.real {ω | stoppedValue X τ ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦ X i ω} ≤
      ((n : ℝ) / (n + 1)) ^ n := by
  have := hindep.isProbabilityMeasure
  have hXm (i : ℕ) : Measurable (X i) := (hX i).measurable
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  set R := lastSuccessReward (n + 1) fun j ↦ {ω | X j ω ∈ Ioi (0 : ℝ)}
  -- Bruss's odds theorem for these trials.
  have hodds := integral_stoppedValue_lastSuccessReward_le
    (Filtration.stronglyAdapted_natural hX).adapted measurableSet_Ioi
    (fun i hi ↦ hindep.indep_comap_natural_of_lt_of_lt hX i.lt_succ_self hi)
    (fun j hj ↦ measureReal_pos_of_extremal hXm hlaw₀ hlaw hj) hτ
    (fun ω ↦ (hτn ω).trans_lt (Nat.cast_lt.2 n.lt_succ_self))
  rw [oneSuccessProb_oddsThreshold_extremal hn.ne'] at hodds
  refine le_trans ?_ hodds
  -- The reward is the indicator of the event `W` of stopping on the last success.
  set W := {ω | stoppedValue R τ ω = 1}
  have hW : MeasurableSet W :=
    measurable_stoppedValue_of_countable
      (fun i ↦ measurable_lastSuccessReward fun l _ ↦ hXm l measurableSet_Ioi)
      hτ.measurable' (measurableSet_singleton 1)
  rw [stoppedValue_lastSuccessReward_eq_indicator, integral_indicator_one hW]
  -- Almost surely, selecting the largest observation is stopping on the last positive one.
  refine ENNReal.toReal_mono (measure_ne_top μ W) (measure_mono_ae ?_)
  filter_upwards [ae_mem_of_extremal hXm hlaw₀ hlaw] with ω ⟨h₀, h⟩ hwin
  obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top (WithTop.natCast_ne_top n)
    (hτn ω))
  have hkn : k ≤ n := by simpa [← hk] using hτn ω
  replace hk : τ ω = k := by rw [← hk, Nat.cast_withTop]
  have hwin' : X k ω = _ := (stoppedValue_of_eq_natCast hk).symm.trans hwin
  obtain ⟨hpos, hlater⟩ := pos_and_forall_le_zero_of_extremal (x := (X · ω)) h₀ h hkn
    fun j hj ↦ hwin' ▸ Finset.le_sup' (fun i ↦ X i ω) (Finset.mem_range.2 (by omega))
  -- Membership in `W` is the equation defining it.
  change stoppedValue R τ ω = 1
  rw [stoppedValue_of_eq_natCast hk, lastSuccessReward_apply_eq_one_iff]
  exact ⟨by omega, hpos, fun l hl ↦ hlater l hl⟩

/-- **The full-information problem for the extremal laws** (Allaart and Islas, Theorem 1.1 and
its proof). For the independent laws of `TauCeti.bestChoice_le_pow_of_extremal`, the largest
probability with which a stopping time `τ ≤ n` of the natural filtration selects the largest of
`X 0, …, X n` is exactly `(n / (n + 1)) ^ n`. -/
theorem isGreatest_bestChoice_of_extremal {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    {n : ℕ} {X : ℕ → Ω → ℝ} (hX : ∀ i, StronglyMeasurable (X i))
    (hindep : iIndepFun (fun i : Fin (n + 1) ↦ X i) μ)
    (hlaw₀ : μ.map (X 0) = volume.restrict (Ioo 0 1))
    (hlaw : ∀ i ∈ Finset.Icc 1 n, μ.map (X i) =
      ((n : ℝ≥0∞) + 1)⁻¹ • volume.restrict (Ioo ((i : ℝ) + 1) (i + 2)) +
        ((n : ℝ≥0∞) * ((n : ℝ≥0∞) + 1)⁻¹) • volume.restrict (Ioo (-(i : ℝ) - 1) (-i))) :
    IsGreatest {x | ∃ τ : Ω → WithTop ℕ, IsStoppingTime (Filtration.natural X hX) τ ∧
        (∀ ω, τ ω ≤ n) ∧ μ.real {ω | stoppedValue X τ ω =
          (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun i ↦ X i ω} = x}
      (((n : ℝ) / (n + 1)) ^ n) := by
  -- The laws of `X 1, …, X n` have no atoms.
  have hatom (i : ℕ) (hi : i ∈ Finset.Icc 1 n) (x : ℝ) : μ {ω | X i ω = x} = 0 := by
    have hmap : μ {ω | X i ω = x} = μ.map (X i) {x} :=
      (Measure.map_apply (hX i).measurable (measurableSet_singleton x)).symm
    rw [hmap, hlaw i hi, add_apply, smul_apply, smul_apply,
      Measure.restrict_apply (measurableSet_singleton x),
      Measure.restrict_apply (measurableSet_singleton x),
      measure_mono_null inter_subset_left (Real.volume_singleton (a := x)),
      measure_mono_null inter_subset_left (Real.volume_singleton (a := x))]
    simp
  obtain ⟨τ, hτ, hτn, hle⟩ := exists_stoppingTime_pow_le_bestChoice hX hindep hatom
  refine ⟨⟨τ, hτ, hτn, le_antisymm (bestChoice_le_pow_of_extremal hX hindep hlaw₀ hlaw hτ hτn)
    hle⟩, ?_⟩
  rintro _ ⟨σ, hσ, hσn, rfl⟩
  exact bestChoice_le_pow_of_extremal hX hindep hlaw₀ hlaw hσ hσn

end TauCeti
