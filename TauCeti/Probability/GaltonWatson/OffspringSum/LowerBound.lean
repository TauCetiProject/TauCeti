/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Kernel
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.Subadditive
import TauCeti.MeasureTheory.Group.Convolution.Nat
import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi

/-!
# Sums of critical offspring numbers are not exponentially unlikely to be `n - 1`

Let `ν` be an offspring law of mean one other than the point mass at `1`, let `d` be its span and
let `S n` be the sum of `n` independent offspring numbers of law `ν`, whose law is
`ν.convolutionPower n`. The event `S n = n - 1` has positive probability only for `n ≡ 1` modulo
`d`. This file proves that along these `n` its probability is eventually at least `exp (-ε n)`, for
every `ε > 0`. By Kemperman's formula, `S n = n - 1` has `n` times the probability that the
Bienaymé–Galton–Watson tree of `ν` has `n` vertices, so this is a lower bound for the probability
of the events on which size-conditioned trees are conditioned. No moment of `ν` beyond the mean is
assumed: for a finite variance the local limit theorem gives the order `n ^ (-1/2)`, but for heavy
tails the decay may be faster.

The proof does not use a local limit theorem. By the law of large numbers, for each large `n` some
value `s` with `|s - n| ≤ δ n` has probability at least `1 / (4 n + 2)` under `S n`. A few further
offspring numbers equal to `0` or to a fixed charged `k ≥ 2` bring the sum back to the number of
summands, at a cost `exp (-O(δ n))`. So `P(S n = n) ≥ exp (-ε n)` for some `n`, and since
`n ↦ P(S n = n)` is supermultiplicative this propagates to all large multiples of `d`.

## Main results

* `MeasureTheory.Measure.offspringSpan_dvd_of_convolutionPower_ne_zero`: the span divides every
  value charged by a sum of independent offspring numbers.
* `MeasureTheory.Measure.eventually_convolutionPower_offspringSpan_mul_ne_zero`: if `ν` charges `0`,
  then `S n = n` has positive probability for every large multiple `n` of the span.
* `MeasureTheory.Measure.eventually_exp_neg_le_convolutionPower`: the subexponential lower bound.

## References

* S. Janson, *Simply generated trees, conditioned Galton–Watson trees, random allocations and
  condensation*, arXiv:1112.0510v1 (2011), Lemmas 13.3 and 13.4, pp. 54–56 (case `λ = 1`), where the
  bound is proved by exponential tilting, truncation and a local limit theorem.
-/

public section

open Filter Finset ProbabilityTheory TauCeti.Probability
open scoped ENNReal Topology

namespace MeasureTheory.Measure

variable {ν : Measure ℕ}

/-! ### The values of a sum of offspring numbers -/

/-- The span of `ν` divides every value charged by the sum of `n` independent offspring numbers of
law `ν`. -/
theorem offspringSpan_dvd_of_convolutionPower_ne_zero [SFinite ν] {n s : ℕ}
    (h : ν.convolutionPower n {s} ≠ 0) : ν.offspringSpan ∣ s := by
  induction n generalizing s with
  | zero =>
    obtain rfl : 0 = s := by simpa using h
    exact dvd_zero _
  | succ n ih =>
    rw [convolutionPower_succ, conv_apply_singleton_nat] at h
    obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hjs : j ≤ s := Nat.le_of_lt_succ (Finset.mem_range.1 hj)
    exact (Nat.dvd_sub_iff_left hjs (ih (left_ne_zero_of_mul hne))).1
      (offspringSpan_dvd (right_ne_zero_of_mul hne))

/-- If `ν` charges `0`, then for every large multiple `n` of the span of `ν` the sum of `n`
independent offspring numbers of law `ν` is `n` with positive probability. -/
theorem eventually_convolutionPower_offspringSpan_mul_ne_zero [SFinite ν] (h0 : ν {0} ≠ 0) :
    ∀ᶠ j : ℕ in atTop, ν.convolutionPower (ν.offspringSpan * j) {ν.offspringSpan * j} ≠ 0 := by
  obtain hd | hd := eq_or_ne ν.offspringSpan 0
  · simp [hd]
  -- The `n` with `P(S n = n) > 0` form a submonoid that contains the values charged by `ν`.
  let H : AddSubmonoid ℕ :=
    { carrier := {n | ν.convolutionPower n {n} ≠ 0}
      zero_mem' := by simp
      add_mem' := fun {m n} hm hn ↦ ((pos_iff_ne_zero.2 (mul_ne_zero hm hn)).trans_le
        (convolutionPower_apply_singleton_mul_le ν m n m n)).ne' }
  have hH : AddSubmonoid.closure {k : ℕ | ν {k} ≠ 0} ≤ H := by
    refine AddSubmonoid.closure_le.2 fun k hk ↦ ?_
    obtain rfl | hk0 := Nat.eq_zero_or_pos k
    · exact H.zero_mem
    -- One offspring number equal to `k` and `k - 1` equal to `0` add up to `k`.
    have hz := apply_singleton_pow_le_convolutionPower ν (k - 1) 0
    have h := convolutionPower_apply_singleton_mul_le ν 1 (k - 1) k 0
    rw [convolutionPower_one, add_zero, Nat.add_sub_cancel' hk0] at h
    rw [smul_zero] at hz
    exact ((pos_iff_ne_zero.2 (mul_ne_zero hk (pow_ne_zero _ h0))).trans_le
      ((mul_le_mul_right hz _).trans h)).ne'
  obtain ⟨N, hN⟩ := Nat.exists_mem_closure_of_ge {k : ℕ | ν {k} ≠ 0}
  filter_upwards [eventually_ge_atTop N] with j hj
  refine hH (hN _ (hj.trans (Nat.le_mul_of_pos_left j (Nat.pos_of_ne_zero hd))) ?_)
  rw [← offspringSpan_eq_setGcd]
  exact dvd_mul_right _ _

/-! ### Critical offspring laws -/

/-- A critical offspring law other than the point mass at `1` charges `0`: its tree dies out. -/
private theorem apply_zero_ne_zero_of_offspringMean_eq_one [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) : ν {0} ≠ 0 := by
  intro h0
  have hfix : pgf id ν 0 = 0 := by rw [pgf_zero, measureReal_def, h0, ENNReal.toReal_zero]
  have hle := (isLeast_extinctionProb (ν := ν)).2 ⟨le_rfl, zero_le_one, hfix⟩
  rw [extinctionProb_eq_one_iff.2 ⟨hcrit.le, h1⟩] at hle
  exact absurd hle (by norm_num)

/-- A critical offspring law other than the point mass at `1` charges some `k ≥ 2`. -/
private theorem exists_two_le_of_offspringMean_eq_one (hcrit : ν.offspringMean = 1)
    (h1 : ν {1} ≠ 1) : ∃ k, 2 ≤ k ∧ ν {k} ≠ 0 := by
  by_contra! h
  refine h1 ?_
  rw [offspringMean_eq_tsum, tsum_eq_single 1 fun k hk ↦ ?_] at hcrit
  · simpa using hcrit
  · obtain rfl | hk2 : k = 0 ∨ 2 ≤ k := by omega
    · simp
    · rw [h k hk2, mul_zero]

/-- The weak law of large numbers for the sum of `n` critical offspring numbers. -/
private theorem eventually_half_le_convolutionPower [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ (ν.convolutionPower n).real {s : ℕ | |(s : ℝ) - n| ≤ δ * n} := by
  set P := infinitePi fun _ : ℕ ↦ ν
  let X (i : ℕ) (x : ℕ → ℕ) : ℝ := x i
  have hX (i : ℕ) : Measurable (X i) := (measurable_of_countable _).comp (measurable_pi_apply i)
  have hν : Integrable (fun k : ℕ ↦ (k : ℝ)) ν := offspringMean_lt_top_iff.1 (by simp [hcrit])
  have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) 0
  have hint : Integrable (X 0) P := hmp.integrable_comp_of_integrable hν
  have hmean : ∫ x, X 0 x ∂P = 1 := by
    rw [← integral_map (φ := fun x : ℕ → ℕ ↦ x 0) (f := fun k : ℕ ↦ (k : ℝ))
      (measurable_pi_apply 0).aemeasurable (measurable_of_countable _).aestronglyMeasurable,
      hmp.map_eq, integral_natCast_eq_toReal_lintegral, ← offspringMean_def, hcrit,
      ENNReal.toReal_one]
  have hindep : iIndepFun X P := iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν)
    (X := fun _ (k : ℕ) ↦ (k : ℝ)) fun _ ↦ measurable_of_countable _
  have hlln := strong_law_ae_real X hint (fun i j hij ↦ hindep.indepFun hij) fun i ↦
    (Measure.identDistrib_eval_infinitePi ν i 0).comp (measurable_of_countable fun k : ℕ ↦ (k : ℝ))
  rw [hmean] at hlln
  have hmeas := tendstoInMeasure_of_tendsto_ae (fun n ↦
    ((Finset.measurable_fun_sum (range n) fun i _ ↦ hX i).div_const
      (n : ℝ)).aestronglyMeasurable) hlln
  rw [tendstoInMeasure_iff_measureReal_dist] at hmeas
  filter_upwards [(hmeas δ hδ).eventually (ge_mem_nhds one_half_pos), eventually_gt_atTop 0]
    with n hn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hlaw := hasLaw_finset_sum_infinitePi_convolutionPower ν (range n)
  rw [card_range] at hlaw
  rw [← hlaw.measureReal_eq (p := fun s ↦ |(s : ℝ) - n| ≤ δ * n) .of_discrete]
  -- The two events, of a deviation at most `δ n` and at least `δ n`, cover the space.
  have hcover : Set.univ ⊆ {x : ℕ → ℕ | |((∑ i ∈ range n, x i : ℕ) : ℝ) - n| ≤ δ * n} ∪
      {x | δ ≤ dist ((∑ i ∈ range n, X i x) / n) 1} := fun x _ ↦ by
    refine (le_total |((∑ i ∈ range n, x i : ℕ) : ℝ) - n| (δ * n)).imp id fun h ↦ ?_
    rw [Set.mem_ofPred_eq, Real.dist_eq, div_sub_one hn0'.ne', abs_div, abs_of_pos hn0',
      le_div_iff₀ hn0']
    simpa [X] using h
  have h := (measureReal_mono (μ := P) hcover).trans (measureReal_union_le _ _)
  rw [probReal_univ] at h
  linarith

/-- For large `n`, some value `s` with `|s - n| ≤ δ n` has probability at least `1 / (4 n + 2)`
under the law of the sum of `n` critical offspring numbers. -/
private theorem eventually_exists_le_convolutionPower [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ s : ℕ, |(s : ℝ) - n| ≤ δ * n ∧
      1 / (4 * n + 2) ≤ (ν.convolutionPower n).real {s} := by
  filter_upwards [eventually_half_le_convolutionPower hcrit hδ] with n hn
  by_contra! hlt
  classical
  let F : Finset ℕ := {s ∈ range (2 * n + 1) | |(s : ℝ) - n| ≤ δ * n}
  have hF : {s : ℕ | |(s : ℝ) - n| ≤ δ * n} = F := by
    ext s
    simp only [F, coe_filter, mem_range, Set.mem_ofPred_eq, iff_and_self]
    intro hs
    have hle : (s : ℝ) ≤ 2 * n := by
      have := (abs_le.1 hs).2
      nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact Nat.lt_succ_of_le (by exact_mod_cast hle)
  have hne : F.Nonempty := by
    by_contra hF0
    rw [hF, not_nonempty_iff_eq_empty.1 hF0] at hn
    norm_num at hn
  have hpos : (0 : ℝ) < 4 * n + 2 := by positivity
  rw [hF, ← sum_measureReal_singleton] at hn
  refine absurd hn (not_le.2 ?_)
  calc ∑ s ∈ F, (ν.convolutionPower n).real {s} < ∑ _s ∈ F, 1 / (4 * (n : ℝ) + 2) :=
        sum_lt_sum_of_nonempty hne fun s hs ↦ hlt s (mem_filter.1 hs).2
    _ = #F * (1 / (4 * (n : ℝ) + 2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * n + 1) * (1 / (4 * (n : ℝ) + 2)) := by
        gcongr
        exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)
    _ = 1 / 2 := by
        field_simp
        ring

/-- **Returning to the mean.** Let `c ≤ 1` be a lower bound for the masses of `0` and of some
`k ≥ 2`. From `n` offspring numbers of sum `s`, at most `(k - 1) |s - n|` further ones give a sum
equal to the number of summands, with probability at least `c` for each of them. -/
private theorem exists_pow_mul_le_convolutionPower [IsProbabilityMeasure ν] {c : ℝ} (hc : 0 ≤ c)
    {k : ℕ} (hk : 2 ≤ k) (hc0 : c ≤ ν.real {0}) (hck : c ≤ ν.real {k}) (n s : ℕ) :
    ∃ m : ℕ, (m : ℝ) ≤ (k - 1) * |(s : ℝ) - n| ∧
      c ^ m * (ν.convolutionPower n).real {s} ≤ (ν.convolutionPower (n + m)).real {n + m} := by
  -- Adding `a` summands equal to `k` and `b` equal to `0`.
  have hadd (a b : ℕ) : c ^ (a + b) * (ν.convolutionPower n).real {s} ≤
      (ν.convolutionPower (n + (a + b))).real {s + a * k} := by
    have ha := apply_singleton_pow_le_convolutionPower ν a k
    have hb := apply_singleton_pow_le_convolutionPower ν b 0
    have h := ((mul_le_mul_left ((mul_le_mul' ha hb).trans
      (convolutionPower_apply_singleton_mul_le ν a b _ _)) _).trans
      (convolutionPower_apply_singleton_mul_le ν (a + b) n _ s))
    rw [smul_zero, add_zero, smul_eq_mul, add_comm (a + b), add_comm (a * k)] at h
    have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
    simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ← measureReal_def] at h'
    refine le_trans ?_ h'
    rw [pow_add]
    gcongr
  have hk1 : (1 : ℝ) ≤ k - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  obtain hns | hsn := le_total n s
  · refine ⟨s - n, ?_, ?_⟩
    · rw [Nat.cast_sub hns, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 hns))]
      exact le_mul_of_one_le_left (sub_nonneg.2 (Nat.cast_le.2 hns)) hk1
    · simpa [Nat.add_sub_cancel' hns] using hadd 0 (s - n)
  · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hsn
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hk
    refine ⟨x + x * l, le_of_eq ?_, ?_⟩
    · push_cast
      rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (Nat.cast_nonneg x)]
      ring
    · have h := hadd x (x * l)
      rwa [show s + x * (2 + l) = s + x + (x + x * l) by ring] at h

/-- For every `ε > 0` there is `n ≥ 1` such that the sum of `n` critical offspring numbers is `n`
with probability at least `exp (-ε n)`. -/
private theorem exists_exp_neg_le_convolutionPower [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, n ≠ 0 ∧ Real.exp (-ε * n) ≤ (ν.convolutionPower n).real {n} := by
  obtain ⟨k, hk, hνk⟩ := exists_two_le_of_offspringMean_eq_one hcrit h1
  have hν0 := apply_zero_ne_zero_of_offspringMean_eq_one hcrit h1
  have hreal {i : ℕ} (hi : ν {i} ≠ 0) : 0 < ν.real {i} :=
    ENNReal.toReal_pos hi (measure_ne_top _ _)
  -- `exp (-L)` is a lower bound for the masses of `0` and `k`.
  obtain ⟨L, hL, hL0, hLk⟩ : ∃ L : ℝ, 0 < L ∧ Real.exp (-L) ≤ ν.real {0} ∧
      Real.exp (-L) ≤ ν.real {k} := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero
    exact ((eventually_gt_atTop 0).and ((h.eventually (ge_mem_nhds (hreal hν0))).and
      (h.eventually (ge_mem_nhds (hreal hνk))))).exists
  have hk1 : (0 : ℝ) < k - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  let δ : ℝ := min 1 (ε / (2 * (k - 1) * L))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδL : (k - 1) * δ * L ≤ ε / 2 := by
    calc (k - 1) * δ * L ≤ (k - 1) * (ε / (2 * (k - 1) * L)) * L := by
          gcongr
          exact min_le_right _ _
      _ = ε / 2 := by field_simp
  -- `1 / (4 n + 2)` is subexponential.
  have hlin : ∀ᶠ n : ℕ in atTop, Real.exp (-(ε / 2) * n) ≤ 1 / (4 * n + 2) := by
    filter_upwards [((TauCeti.tendsto_mul_add_mul_exp_neg_mul_atTop_nhds_zero
      (half_pos hε) 4 2).comp tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds one_pos)]
      with n hn
    rw [le_div_iff₀ (by positivity), mul_comm, neg_mul]
    exact hn
  obtain ⟨n, ⟨s, hs, hsn⟩, hn, hn0⟩ :=
    ((eventually_exists_le_convolutionPower hcrit hδ (min_le_left _ _)).and
      (hlin.and (eventually_ge_atTop 1))).exists
  obtain ⟨m, hm, hmn⟩ :=
    exists_pow_mul_le_convolutionPower (Real.exp_pos (-L)).le hk hL0 hLk n s
  refine ⟨n + m, by omega, le_trans ?_ hmn⟩
  have hmL : (m : ℝ) * L ≤ ε / 2 * n := by
    calc (m : ℝ) * L ≤ (k - 1) * (δ * n) * L := by gcongr; exact hm.trans (by gcongr)
      _ = (k - 1) * δ * L * n := by ring
      _ ≤ ε / 2 * n := by gcongr
  calc Real.exp (-ε * (n + m : ℕ)) ≤ Real.exp (m * -L) * Real.exp (-(ε / 2) * n) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        push_cast
        nlinarith [mul_nonneg hε.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    _ ≤ Real.exp (-L) ^ m * (ν.convolutionPower n).real {s} := by
        rw [Real.exp_natCast_mul]
        gcongr
        exact hn.trans hsn

/-- **Subexponential lower bound for critical offspring sums** (Janson, Lemmas 13.3 and 13.4). For a
critical offspring law other than the point mass at `1`, of span `d`, and for every `ε > 0`, the
sum of `n` independent offspring numbers is `n - 1` with probability at least `exp (-ε n)`, for all
large `n ≡ 1` modulo `d`. No moment beyond the mean is assumed. -/
theorem eventually_exp_neg_le_convolutionPower (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) (h1 : ν {1} ≠ 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ENNReal.ofReal (Real.exp (-ε * (ν.offspringSpan * j + 1 : ℕ))) ≤
      ν.convolutionPower (ν.offspringSpan * j + 1) {ν.offspringSpan * j} := by
  set d := ν.offspringSpan
  have hν0 := apply_zero_ne_zero_of_offspringMean_eq_one hcrit h1
  let q (j : ℕ) : ℝ := (ν.convolutionPower (d * j)).real {d * j}
  have hmul (i j : ℕ) : q i * q j ≤ q (i + j) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _)
      (convolutionPower_apply_singleton_mul_le ν (d * i) (d * j) (d * i) (d * j))
    rwa [ENNReal.toReal_mul, ← mul_add] at h
  have hpos : ∀ᶠ j in atTop, 0 < q j :=
    (eventually_convolutionPower_offspringSpan_mul_ne_zero hν0).mono fun j hj ↦
      ENNReal.toReal_pos hj (measure_ne_top _ _)
  obtain ⟨n, hn0, hn⟩ := exists_exp_neg_le_convolutionPower hcrit h1 (half_pos hε)
  obtain ⟨k, rfl⟩ : d ∣ n := offspringSpan_dvd_of_convolutionPower_ne_zero fun h ↦ by
    rw [measureReal_def, h, ENNReal.toReal_zero] at hn
    exact (Real.exp_pos _).not_ge hn
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (left_ne_zero_of_mul hn0))
  have hq := TauCeti.eventually_pow_le_of_supermultiplicative (q := q)
    (r := Real.exp (-(ε / 2) * d)) (s := Real.exp (-(3 / 4 * ε) * d))
    (fun _ ↦ measureReal_nonneg) hpos hmul (Real.exp_pos _).le
    (Real.exp_lt_exp.2 (by nlinarith)) (right_ne_zero_of_mul hn0)
    (by rw [← Real.exp_natCast_mul]; refine hn.trans' (le_of_eq ?_); push_cast; ring_nf)
  -- The last offspring number is `0`.
  have hν0' : 0 < ν.real {0} := ENNReal.toReal_pos hν0 (measure_ne_top _ _)
  have hlast : ∀ᶠ j : ℕ in atTop, Real.exp (-(ε / 4 * d) * j) ≤ ν.real {0} := by
    have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : 0 < ε / 4 * d)))
    simp only [neg_mul]
    exact hlim.eventually (ge_mem_nhds hν0')
  filter_upwards [hq, hlast] with j hj hj0
  rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
  have h := ENNReal.toReal_mono (measure_ne_top _ _)
    (apply_singleton_mul_apply_singleton_le_conv (ν.convolutionPower (d * j)) ν (d * j) 0)
  rw [ENNReal.toReal_mul, add_zero, ← convolutionPower_succ] at h
  refine le_trans ?_ h
  calc Real.exp (-ε * (d * j + 1 : ℕ))
      ≤ Real.exp (-(3 / 4 * ε) * d) ^ j * Real.exp (-(ε / 4 * d) * j) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add, Real.exp_le_exp]
        push_cast
        nlinarith
    _ ≤ q j * ν.real {0} := by gcongr

end MeasureTheory.Measure
