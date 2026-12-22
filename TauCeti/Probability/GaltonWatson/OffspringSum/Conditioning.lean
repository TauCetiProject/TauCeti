/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.GaltonWatson.Kernel
import TauCeti.MeasureTheory.Measure.Dirac
import TauCeti.Probability.Concentration.ConditionalFrequency
import TauCeti.Probability.GaltonWatson.OffspringSum.LowerBound
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.ProductMeasure

/-!
# Critical offspring numbers conditioned on their sum

Let `ν` be an offspring law of mean one other than the point mass at `1`, let `d` be its span and
let `x 0, x 1, …` be independent offspring numbers of law `ν`. Condition the first `n` of them on
adding up to `n - 1`. The Vervaat rotation of the conditioned word is the list of numbers of
children of the Bienaymé–Galton–Watson tree with `n` vertices, so these conditioned numbers carry
the local structure of that tree.

As `n → ∞` along `n ≡ 1` modulo `d`, this file proves that the conditioning is not felt locally:

* the proportion of the `n` conditioned numbers that lie in a set `A` converges to `ν A` in
  probability;
* the first `ℓ` conditioned numbers converge jointly in law to independent numbers of law `ν`.

No moment of `ν` beyond the mean is assumed. Criticality matters: for the law `½ δ₀ + ½ δ₁`, exactly
one of the `n` conditioned numbers is `0`.

Both results come from the same comparison. The conditioning event has probability at least
`exp (-ε n)` for every `ε > 0` and all large `n`
(`MeasureTheory.Measure.eventually_exp_neg_le_convolutionPower`), while by Hoeffding's inequality a
frequency deviates from its mean with probability exponentially small in `n`. For the first `ℓ`
numbers, the frequency is that of the disjoint blocks of `ℓ` successive numbers equal to a given
word; all these blocks have the same conditional law.

## Main results

* `MeasureTheory.Measure.cond_offspring_setOf_forall_eq`: the exact conditional probability that the
  numbers at given places take prescribed values.
* `MeasureTheory.Measure.tendsto_cond_offspring_frequency`: the occupation frequencies.
* `MeasureTheory.Measure.tendsto_cond_offspring_prefix`: the first conditioned numbers.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Theorem 10.4, p. 33, and Theorem 10.7, p. 35, with
  `λ = 1`; proofs pp. 57 and 61.
-/

public section

open Filter Finset ProbabilityTheory
open scoped ENNReal Topology

namespace MeasureTheory.Measure

/-! ### Exact formulas for the conditioned offspring numbers -/

/-- The conditioning event has the probability that `n + 1` independent offspring numbers add up to
`n`. -/
theorem infinitePi_setOf_sum_add_one_eq (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    infinitePi (fun _ : ℕ ↦ ν) {x | ∑ i ∈ range (n + 1), x i + 1 = n + 1} =
      ν.convolutionPower (n + 1) {n} := by
  simpa using infinitePi_setOf_sum_mem ν (range (n + 1)) (measurableSet_singleton n)

/-- **Conditioned offspring numbers at prescribed places.** Given that `n + 1` independent offspring
numbers add up to `n`, the probability that those at the distinct places `e a ≤ n` take the values
`y a`, in terms of the laws of the sums of offspring numbers. It does not depend on the places. -/
theorem cond_offspring_setOf_forall_eq (ν : Measure ℕ) [IsProbabilityMeasure ν] {n : ℕ}
    {κ : Type*} [Fintype κ] {e : κ → ℕ} (he : Function.Injective e) (hen : ∀ a, e a < n + 1)
    (y : κ → ℕ) :
    (infinitePi fun _ : ℕ ↦ ν)[|{x : ℕ → ℕ | ∑ i ∈ range (n + 1), x i + 1 = n + 1}]
        {x : ℕ → ℕ | ∀ a, x (e a) = y a} =
      (ν.convolutionPower (n + 1) {n})⁻¹ * ((∏ a, ν {y a}) *
        ν.convolutionPower (n + 1 - Fintype.card κ) {r | r + ∑ a, y a = n}) := by
  have h := infinitePi_setOf_sum_mem_inter_setOf_forall_eq ν he (s := range (n + 1))
    (fun a ↦ mem_range.2 (hen a)) y (measurableSet_singleton n)
  simp only [Set.mem_singleton_iff, card_range] at h
  rw [cond_apply (measurableSet_eq_fun (by fun_prop) measurable_const),
    infinitePi_setOf_sum_add_one_eq, ← h]
  simp only [Nat.add_right_cancel_iff]

/-- The conditional probability that the first of `n + 1` offspring numbers is `0`, given that they
add up to `n`, in terms of the laws of the sums of `n` and of `n + 1` offspring numbers. -/
theorem cond_offspring_zero_eq (ν : Measure ℕ) [IsProbabilityMeasure ν] (n : ℕ) :
    (infinitePi fun _ : ℕ ↦ ν)[|{x : ℕ → ℕ | ∑ i ∈ range (n + 1), x i + 1 = n + 1}]
        {x : ℕ → ℕ | x 0 = 0} =
      (ν.convolutionPower (n + 1) {n})⁻¹ * (ν {0} * ν.convolutionPower n {n}) := by
  simpa using cond_offspring_setOf_forall_eq ν (n := n) (e := fun _ : Unit ↦ 0)
    (Function.injective_of_subsingleton _) (fun _ ↦ n.succ_pos) fun _ ↦ 0

/-- The disjoint blocks of `ℓ` successive places starting at the multiples of `ℓ + 1` carry a given
word `y` independently of each other. -/
private theorem iIndepSet_setOf_block_eq (ν : Measure ℕ) [IsProbabilityMeasure ν] {ℓ : ℕ}
    (y : Fin ℓ → ℕ) :
    iIndepSet (fun i : ℕ ↦ {x : ℕ → ℕ | ∀ a : Fin ℓ, x (i * (ℓ + 1) + a) = y a})
      (infinitePi fun _ : ℕ ↦ ν) := by
  refine TauCeti.Probability.iIndepSet_setOf_forall_eq_infinitePi (fun _ : ℕ ↦ ν)
    (e := fun i (a : Fin ℓ) ↦ i * (ℓ + 1) + a) (fun i j hij ↦ ?_) fun _ ↦ y
  -- The block of index `i` lies in the fiber over `i` of the division by `ℓ + 1`.
  refine (pairwise_disjoint_fiber (· / (ℓ + 1)) hij).mono ?_ ?_ <;>
  · rintro _ ⟨a, rfl⟩
    simp [mul_comm _ (ℓ + 1), Nat.mul_add_div, Nat.div_eq_of_lt (a.isLt.trans ℓ.lt_succ_self)]

/-! ### The conditioning event is not exponentially unlikely -/

/-- The sizes `d j + 1` tend to infinity: the span of an offspring law of nonzero mean is
positive. -/
private theorem tendsto_offspringSpan_mul_add_one {ν : Measure ℕ} (hm : ν.offspringMean ≠ 0) :
    Tendsto (fun j : ℕ ↦ ν.offspringSpan * j + 1) atTop atTop :=
  (tendsto_add_atTop_nat 1).comp
    (tendsto_id.const_mul_atTop' (offspringSpan_pos_of_offspringMean_ne_zero hm))

/-- The conditioning event compared with Hoeffding's bound: if `m j` grows at least linearly, then
`exp (-2 ε² m j)` is negligible with respect to the probability that `n = d j + 1` offspring numbers
add up to `n - 1`. -/
private theorem tendsto_exp_div_measureReal_sum (ν : Measure ℕ) (hcrit : ν.offspringMean = 1)
    {m : ℕ → ℕ} {K : ℕ} (hK : ∀ j, ν.offspringSpan * j + 1 ≤ K * (m j + 1)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j : ℕ ↦ 2 * Real.exp (-(2 * ε ^ 2 * m j)) /
      (infinitePi fun _ : ℕ ↦ ν).real {x : ℕ → ℕ |
        ∑ i ∈ range (ν.offspringSpan * j + 1), x i + 1 = ν.offspringSpan * j + 1})
      atTop (𝓝 0) := by
  -- In the two degenerate cases the conditioning event is null and the quotient is `0`.
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0)]
  obtain h1 | h1 := eq_or_ne (ν {1}) 1
  · simp only [measureReal_def, infinitePi_setOf_sum_add_one_eq]
    simp [eq_dirac_of_measure_singleton_eq_one h1, convolutionPower_dirac]
  have hK0 : (0 : ℝ) < K := by
    refine Nat.cast_pos.2 (Nat.pos_of_ne_zero ?_)
    rintro rfl
    simpa using hK 0
  have hm : Tendsto m atTop atTop := tendsto_atTop.2 fun b ↦
    ((tendsto_offspringSpan_mul_add_one (by simp [hcrit])).eventually_gt_atTop
      (K * (b + 1))).mono fun j hj ↦
        Nat.le_of_succ_le_succ (Nat.lt_of_mul_lt_mul_left (hj.trans_le (hK j))).le
  have hlim : Tendsto (fun j ↦ 2 * Real.exp (ε ^ 2) * Real.exp (-(ε ^ 2 * m j))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((tendsto_natCast_atTop_atTop.comp hm).const_mul_atTop
        (pow_pos hε 2))).const_mul (2 * Real.exp (ε ^ 2))
  refine squeeze_zero' (.of_forall fun j ↦ by positivity) ?_ hlim
  filter_upwards [eventually_exp_neg_le_convolutionPower ν hcrit h1
    (div_pos (pow_pos hε 2) hK0)] with j hj
  rw [← infinitePi_setOf_sum_add_one_eq, ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    ← measureReal_def] at hj
  rw [div_le_iff₀ ((Real.exp_pos _).trans_le hj)]
  have hKj : ((ν.offspringSpan * j + 1 : ℕ) : ℝ) ≤ K * (m j + 1) := by exact_mod_cast hK j
  calc 2 * Real.exp (-(2 * ε ^ 2 * m j))
      = 2 * Real.exp (ε ^ 2) * Real.exp (-(ε ^ 2 * m j)) * Real.exp (-(ε ^ 2 * (m j + 1))) := by
        rw [mul_assoc (2 * _), mul_assoc 2 (Real.exp _), ← Real.exp_add, ← Real.exp_add]
        ring_nf
    _ ≤ _ := by
        gcongr
        refine le_trans (Real.exp_le_exp.2 ?_) hj
        rw [neg_mul, neg_le_neg_iff, div_mul_eq_mul_div, div_le_iff₀ hK0]
        nlinarith [mul_le_mul_of_nonneg_left hKj (sq_nonneg ε)]

/-! ### Limits of the conditioned offspring numbers -/

open Classical in
/-- **Occupation frequencies of conditioned offspring numbers** (Janson, Theorem 10.4 with `λ = 1`).
Let `ν` be a critical offspring law, of span `d`, and let `A` be a set of natural numbers. Given
that `n` independent offspring numbers add up to `n - 1`, the number of them in `A` differs from
`n ν(A)` by at least `ε n` with probability tending to `0`, as `n → ∞` along `n ≡ 1` modulo `d`.
For `A = {k}` this is the number of offspring numbers equal to `k`. If `ν` is the point mass at `1`
or not a probability measure, the conditioning event is null and the conditional measure is `0` by
convention. -/
theorem tendsto_cond_offspring_frequency (ν : Measure ℕ) (hcrit : ν.offspringMean = 1)
    (A : Set ℕ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun j : ℕ ↦ (infinitePi fun _ : ℕ ↦ ν)[|{x : ℕ → ℕ |
        ∑ i ∈ range (ν.offspringSpan * j + 1), x i + 1 = ν.offspringSpan * j + 1}]
          {x : ℕ → ℕ | ε * (ν.offspringSpan * j + 1 : ℕ) ≤
            |(#{i ∈ range (ν.offspringSpan * j + 1) | x i ∈ A} : ℝ) -
              (ν.offspringSpan * j + 1 : ℕ) * ν.real A|}) atTop (𝓝 0) := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0), ProbabilityTheory.cond]
  have hind := (TauCeti.Probability.iIndepFun_eval_infinitePi fun _ : ℕ ↦ ν).iIndepSet_preimage
    (s := fun _ ↦ A) fun _ ↦ .of_discrete
  rw [← ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _) ENNReal.zero_ne_top]
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun j ↦ ?_)
    (tendsto_exp_div_measureReal_sum ν hcrit (m := fun j ↦ ν.offspringSpan * j + 1) (K := 1)
      (fun j ↦ by omega) hε)
  have h := hind.cond_real_le_abs_card_filter_sub_le (s := range (ν.offspringSpan * j + 1))
    (fun i _ ↦ measurable_pi_apply i .of_discrete)
    (fun i _ ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).measureReal_preimage
      MeasurableSet.of_discrete.nullMeasurableSet) hε.le
    {x : ℕ → ℕ | ∑ i ∈ range (ν.offspringSpan * j + 1), x i + 1 = ν.offspringSpan * j + 1}
  simpa only [card_range, Set.mem_preimage, measureReal_def] using h

/-- Given that the first `n` offspring numbers add up to `n - 1`, all the blocks of `ℓ` successive
places starting at a multiple of `ℓ + 1` and contained in `[0, n)` carry the word `y` with the same
probability. -/
private theorem cond_real_setOf_block_eq (ν : Measure ℕ) {ℓ : ℕ}
    (y : Fin ℓ → ℕ) {n i : ℕ} (hi : i < n / (ℓ + 1)) :
    (infinitePi fun _ : ℕ ↦ ν)[|{x : ℕ → ℕ | ∑ i ∈ range n, x i + 1 = n}].real
        {x | ∀ a : Fin ℓ, x (i * (ℓ + 1) + a) = y a} =
      (infinitePi fun _ : ℕ ↦ ν)[|{x : ℕ → ℕ | ∑ i ∈ range n, x i + 1 = n}].real
        {x | ∀ a : Fin ℓ, x a = y a} := by
  by_cases hν : IsProbabilityMeasure ν
  swap
  · simp [TauCeti.MeasureTheory.Measure.infinitePi_of_not_isProbabilityMeasure
      (μ := fun _ : ℕ ↦ ν) fun h ↦ hν (h 0), ProbabilityTheory.cond]
  have hlt : (i + 1) * (ℓ + 1) ≤ n := (Nat.le_div_iff_mul_le ℓ.succ_pos).1 hi
  rw [Nat.succ_mul] at hlt
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  rw [measureReal_def, measureReal_def,
    cond_offspring_setOf_forall_eq ν (fun a b h ↦ Fin.ext (Nat.add_left_cancel h))
      (fun a ↦ by omega) y,
    cond_offspring_setOf_forall_eq ν Fin.val_injective (fun a ↦ by omega) y]

/-- **The first conditioned offspring numbers** (Janson, Theorem 10.7 with `λ = 1`). Let `ν` be a
critical offspring law other than the point mass at `1`, of span `d`. The first `ℓ` of `n`
independent offspring numbers conditioned on adding up to `n - 1` converge jointly in law to `ℓ`
independent offspring numbers, as `n → ∞` along `n ≡ 1` modulo `d`. No moment beyond the mean is
assumed. -/
theorem tendsto_cond_offspring_prefix (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) {ℓ : ℕ} (y : Fin ℓ → ℕ) :
    Tendsto (fun j : ℕ ↦ (infinitePi fun _ : ℕ ↦ ν)[|{x : ℕ → ℕ |
        ∑ i ∈ range (ν.offspringSpan * j + 1), x i + 1 = ν.offspringSpan * j + 1}]
          {x : ℕ → ℕ | ∀ i : Fin ℓ, x i = y i}) atTop (𝓝 (∏ i, ν {y i})) := by
  have hm : Tendsto (fun j : ℕ ↦ (ν.offspringSpan * j + 1) / (ℓ + 1)) atTop atTop :=
    (Nat.tendsto_div_const_atTop ℓ.succ_ne_zero).comp (tendsto_offspringSpan_mul_add_one
      (by simp [hcrit]))
  have herr (ε : ℝ) (hε : 0 < ε) := tendsto_exp_div_measureReal_sum ν hcrit
    (K := ℓ + 1) (fun j ↦ (Nat.lt_mul_div_succ _ ℓ.succ_pos).le) hε
  rw [← ENNReal.tendsto_toReal_iff (fun _ ↦ measure_ne_top _ _)
    (ENNReal.prod_ne_top fun _ _ ↦ measure_ne_top _ _), ENNReal.toReal_prod]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [(herr (ε / 2) (half_pos hε)).eventually_lt_const (half_pos hε),
    eventually_exp_neg_le_convolutionPower ν hcrit h1 one_pos, hm.eventually_ge_atTop 1]
    with j hj hpos hmj
  rw [← infinitePi_setOf_sum_add_one_eq] at hpos
  -- Compare the frequency of `y` among the disjoint blocks with its mean.
  have h := (iIndepSet_setOf_block_eq ν y).abs_cond_real_sub_le
    (nonempty_range_iff.2 (Nat.one_le_iff_ne_zero.1 hmj))
    (fun i _ ↦ TauCeti.measurableSet_setOf_forall_eq (X := fun _ : ℕ ↦ ℕ) _ y)
    (p := ∏ a, (ν {y a}).toReal)
    (fun i _ ↦ by
      rw [measureReal_def, TauCeti.infinitePi_setOf_forall_eq (fun _ : ℕ ↦ ν)
        (e := fun a : Fin ℓ ↦ i * (ℓ + 1) + a) (fun a b h ↦ Fin.ext (Nat.add_left_cancel h)) y,
        ENNReal.toReal_prod])
    (half_pos hε).le
    ((ENNReal.ofReal_pos.2 (Real.exp_pos _)).trans_le hpos).ne'
    fun i hi ↦ cond_real_setOf_block_eq ν y (mem_range.1 hi)
  rw [card_range] at h
  rw [Real.dist_eq, ← measureReal_def]
  linarith

end MeasureTheory.Measure
