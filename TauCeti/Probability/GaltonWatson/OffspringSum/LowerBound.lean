/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.GaltonWatson.Kernel
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.Subadditive
import TauCeti.Probability.GaltonWatson.Extinction
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.StrongLaw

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

## Main result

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

/-- The weak law of large numbers for the sum of `n` critical offspring numbers. -/
private theorem eventually_half_le_convolutionPower [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, 1 / 2 ≤ (ν.convolutionPower n).real {s : ℕ | |(s : ℝ) - n| ≤ δ * n} := by
  have hmean : ∫ k, (k : ℝ) ∂ν = 1 := by
    rw [integral_natCast_eq_toReal_lintegral, ← offspringMean_def, hcrit, ENNReal.toReal_one]
  have hmeas := TauCeti.tendstoInMeasure_sampleMean_of_iid _ ν _
    ν.isIndependentIdenticallyDistributed_eval_infinitePi (fun k : ℕ ↦ (k : ℝ))
    (offspringMean_lt_top_iff.1 (by simp [hcrit]))
  simp only [hmean, smul_eq_mul, inv_mul_eq_div, tendstoInMeasure_iff_measureReal_dist] at hmeas
  filter_upwards [(hmeas δ hδ).eventually (ge_mem_nhds one_half_pos), eventually_gt_atTop 0]
    with n hn hn0
  have hn0' : (0 : ℝ) < n := Nat.cast_pos.2 hn0
  have hlaw := hasLaw_finset_sum_infinitePi_convolutionPower ν (range n)
  rw [card_range] at hlaw
  rw [← hlaw.measureReal_eq (p := fun s ↦ |(s : ℝ) - n| ≤ δ * n) .of_discrete]
  -- The two events, of a deviation at most `δ n` and at least `δ n`, cover the space.
  have hcover : Set.univ ⊆ {x : ℕ → ℕ | |((∑ i ∈ range n, x i : ℕ) : ℝ) - n| ≤ δ * n} ∪
      {x | δ ≤ dist ((∑ i ∈ range n, (x i : ℝ)) / n) 1} := fun x _ ↦ by
    refine (le_total |((∑ i ∈ range n, x i : ℕ) : ℝ) - n| (δ * n)).imp id fun h ↦ ?_
    rw [Set.mem_ofPred_eq, Real.dist_eq, div_sub_one hn0'.ne', abs_div, abs_of_pos hn0',
      le_div_iff₀ hn0']
    simpa using h
  have h := (measureReal_mono (μ := infinitePi fun _ : ℕ ↦ ν) hcover).trans
    (measureReal_union_le _ _)
  rw [probReal_univ] at h
  linarith

/-- For large `n`, some value `s` with `|s - n| ≤ δ n` has probability at least `1 / (4 n + 2)`
under the law of the sum of `n` critical offspring numbers. -/
private theorem eventually_exists_le_convolutionPower [IsProbabilityMeasure ν]
    (hcrit : ν.offspringMean = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ s : ℕ, |(s : ℝ) - n| ≤ δ * n ∧
      1 / (4 * n + 2) ≤ (ν.convolutionPower n).real {s} := by
  wlog hδ1 : δ ≤ 1 generalizing δ
  · refine (this one_pos le_rfl).mono fun n ⟨s, hs, h⟩ ↦ ⟨s, hs.trans ?_, h⟩
    gcongr
    exact (not_le.1 hδ1).le
  filter_upwards [eventually_half_le_convolutionPower hcrit hδ] with n hn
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
  rw [hF] at hn
  have hne : F.Nonempty :=
    coe_nonempty.1 (nonempty_of_measureReal_ne_zero (one_half_pos.trans_le hn).ne')
  rw [← sum_measureReal_singleton] at hn
  have hcard : ∑ _s ∈ F, 1 / (4 * (n : ℝ) + 2) ≤ 1 / 2 := calc
    _ = #F * (1 / (4 * (n : ℝ) + 2)) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 * n + 1) * (1 / (4 * (n : ℝ) + 2)) := by
        gcongr
        exact_mod_cast (card_filter_le _ _).trans_eq (card_range _)
    _ = 1 / 2 := by
        field_simp
        ring
  obtain ⟨s, hs, h⟩ := exists_le_of_sum_le hne (hcard.trans hn)
  exact ⟨s, (mem_filter.1 hs).2, h⟩

/-- **Returning to the mean.** Let `c` be the smaller of the masses of `0` and of some `k ≥ 2`.
From `n` offspring numbers of sum `s`, at most `(k - 1) |s - n|` further ones give a sum equal to
the number of summands, with probability at least `c` for each of them. -/
private theorem exists_pow_mul_le_convolutionPower [IsFiniteMeasure ν] {k : ℕ} (hk : 2 ≤ k)
    (n s : ℕ) :
    ∃ m : ℕ, (m : ℝ) ≤ (k - 1) * |(s : ℝ) - n| ∧
      min (ν.real {0}) (ν.real {k}) ^ m * (ν.convolutionPower n).real {s} ≤
        (ν.convolutionPower (n + m)).real {n + m} := by
  set c := min (ν.real {0}) (ν.real {k})
  have hc : 0 ≤ c := le_min measureReal_nonneg measureReal_nonneg
  have hc0 : c ≤ ν.real {0} := min_le_left _ _
  have hck : c ≤ ν.real {k} := min_le_right _ _
  -- Adding `a` summands equal to `k` and `b` equal to `0`.
  have hadd (a b : ℕ) : c ^ (a + b) * (ν.convolutionPower n).real {s} ≤
      (ν.convolutionPower (n + (a + b))).real {s + a * k} := by
    have ha := apply_singleton_pow_le_convolutionPower ν a k
    have hb := apply_singleton_pow_le_convolutionPower ν b 0
    have h := ((mul_le_mul_left ((mul_le_mul' ha hb).trans
      (convolutionPower_apply_singleton_mul_convolutionPower_apply_singleton_le ν a b _ _)) _).trans
      (convolutionPower_apply_singleton_mul_convolutionPower_apply_singleton_le ν (a + b) n _ s))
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
    (hcrit : ν.offspringMean = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, n ≠ 0 ∧ Real.exp (-ε * n) ≤ (ν.convolutionPower n).real {n} := by
  obtain h1 | h1 := eq_or_ne (ν {1}) 1
  · exact ⟨1, one_ne_zero, by simp [measureReal_def, h1, hε.le]⟩
  obtain ⟨k, hk, hνk⟩ := exists_two_le_of_offspringMean_eq_one hcrit h1
  have hν0 := apply_singleton_zero_ne_zero_of_offspringMean_le_one hcrit.le h1
  have hreal {i : ℕ} (hi : ν {i} ≠ 0) : 0 < ν.real {i} :=
    ENNReal.toReal_pos hi (measure_ne_top _ _)
  -- `exp (-L)` is a lower bound for the masses of `0` and `k`.
  obtain ⟨L, hL, hLc⟩ : ∃ L : ℝ, 0 < L ∧ Real.exp (-L) ≤ min (ν.real {0}) (ν.real {k}) := by
    have h := Real.tendsto_exp_neg_atTop_nhds_zero
    exact ((eventually_gt_atTop 0).and
      (h.eventually (ge_mem_nhds (lt_min (hreal hν0) (hreal hνk))))).exists
  have hk1 : (0 : ℝ) < k - 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  let δ : ℝ := ε / (2 * (k - 1) * L)
  have hδ : 0 < δ := by positivity
  have hδL : (k - 1) * δ * L = ε / 2 := by
    simp only [δ]
    field_simp
  -- `1 / (4 n + 2)` is subexponential.
  have hlin : ∀ᶠ n : ℕ in atTop, Real.exp (-(ε / 2) * n) ≤ 1 / (4 * n + 2) := by
    filter_upwards [((TauCeti.tendsto_mul_add_mul_exp_neg_mul_atTop_nhds_zero
      (half_pos hε) 4 2).comp tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds one_pos)]
      with n hn
    rw [le_div_iff₀ (by positivity), mul_comm, neg_mul]
    exact hn
  obtain ⟨n, ⟨s, hs, hsn⟩, hn, hn0⟩ :=
    ((eventually_exists_le_convolutionPower hcrit hδ).and
      (hlin.and (eventually_ge_atTop 1))).exists
  obtain ⟨m, hm, hmn⟩ := exists_pow_mul_le_convolutionPower (ν := ν) hk n s
  refine ⟨n + m, by omega, le_trans ?_ hmn⟩
  have hmL : (m : ℝ) * L ≤ ε / 2 * n := by
    calc (m : ℝ) * L ≤ (k - 1) * (δ * n) * L := by gcongr; exact hm.trans (by gcongr)
      _ = (k - 1) * δ * L * n := by ring
      _ = ε / 2 * n := by rw [hδL]
  calc Real.exp (-ε * (n + m : ℕ)) ≤ Real.exp (m * -L) * Real.exp (-(ε / 2) * n) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        push_cast
        nlinarith [mul_nonneg hε.le (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    _ ≤ min (ν.real {0}) (ν.real {k}) ^ m * (ν.convolutionPower n).real {s} := by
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
  have hν0 := apply_singleton_zero_ne_zero_of_offspringMean_le_one hcrit.le h1
  let q (j : ℕ) : ℝ := (ν.convolutionPower (d * j)).real {d * j}
  have hmul (i j : ℕ) : q i * q j ≤ q (i + j) := by
    have h := ENNReal.toReal_mono (measure_ne_top _ _)
      (convolutionPower_apply_singleton_mul_convolutionPower_apply_singleton_le ν (d * i) (d * j)
        (d * i) (d * j))
    rwa [ENNReal.toReal_mul, ← mul_add] at h
  have hpos : ∀ᶠ j in atTop, 0 < q j :=
    (eventually_convolutionPower_offspringSpan_mul_ne_zero hν0).mono fun j hj ↦
      ENNReal.toReal_pos hj (measure_ne_top _ _)
  obtain ⟨n, hn0, hn⟩ := exists_exp_neg_le_convolutionPower hcrit (half_pos hε)
  obtain ⟨k, rfl⟩ : d ∣ n := offspringSpan_dvd_of_convolutionPower_ne_zero fun h ↦ by
    rw [measureReal_def, h, ENNReal.toReal_zero] at hn
    exact (Real.exp_pos _).not_ge hn
  have hd0 : (0 : ℝ) < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero (left_ne_zero_of_mul hn0))
  have hq := TauCeti.eventually_pow_le_of_supermultiplicative (q := q)
    (r := Real.exp (-(ε / 2) * d)) (s := Real.exp (-(3 / 4 * ε) * d))
    hpos hmul (Real.exp_pos _).le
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
