/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Discrepancy.DenjoyKoksma
public import Mathlib.NumberTheory.Real.GoldenRatio
import TauCeti.Analysis.Real.Sqrt.DecimalBounds
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Indicator
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# The hypotheses of the Denjoy–Koksma inequality are needed

The Denjoy–Koksma inequality `TauCeti.denjoyKoksma` says that if `p / q` is in lowest terms with
`|α - p / q| ≤ 1 / q ^ 2`, and `f` has period `1` and bounded variation, then for every `x`

`|∑_{j < q} f (x + j α) - q ∫₀¹ f| ≤ Var(f, [0, 1])`.

This file shows by explicit examples that neither hypothesis on `p / q` can be dropped, and that
the variation cannot be replaced by half of it.

* `not_forall_abs_sum_sub_integral_le_of_abs_sub_le`: the fraction must be in lowest terms. For
  `α = 1 / 3 + 10⁻⁷` and `p / q = 3 / 9`, the nine points `j α` fall into three clusters of three,
  and a tent of height `1` and half-width `1 / 100` at the integers is summed to about `3`.
* `not_forall_abs_sum_sub_integral_le_of_isCoprime`: the approximation hypothesis is needed. For
  `α = φ` and the reduced fraction `161 / 100`, ten of the hundred points `j φ` fall modulo `1`
  in an interval of length `0.077015`.
* `not_forall_abs_sum_sub_integral_le_half_eVariationOn`: the constant is sharp up to a factor
  less than `2`. For `α = φ` and its convergent `21 / 13`, five of the thirteen points
  `3 / 50 + j φ` fall modulo `1` in `[0, 3 / 10)`, against an expected `3.9`.

A last example checks the boundary case `α = 3 / 4`, `p / q = 1 / 2` of the closed approximation
hypothesis, `|α - p / q| = 1 / q ^ 2`.

The inequality is due to M. Herman, *Sur la conjugaison différentiable des difféomorphismes du
cercle à des rotations*, Publ. Math. IHÉS 49 (1979), VI.3; the closed approximation hypothesis
follows F. Huveneers, arXiv:0712.2731, (4).
-/

public section

namespace TauCeti.DenjoyKoksmaExamples

open Finset Real
open Set (Icc Ico)
open scoped goldenRatio

/-! ### Variation and integrals of the examples -/

/-- A function monotone on `[a, b]` with `f b - f a ≤ 1` has variation at most `1` there. -/
private lemma eVariationOn_le_one_of_monotoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : MonotoneOn f (Icc a b)) (h : f b - f a ≤ 1) : eVariationOn f (Icc a b) ≤ 1 := by
  rcases le_or_gt a b with hab | hab
  · have he := hf.eVariationOn_eq (Set.left_mem_Icc.2 hab) (Set.right_mem_Icc.2 hab)
    rw [Set.inter_self] at he
    rw [he]
    exact ENNReal.ofReal_le_one.2 h
  · simp [Set.Icc_eq_empty_of_lt hab]

/-- A function antitone on `[a, b]` with `f a - f b ≤ 1` has variation at most `1` there. -/
private lemma eVariationOn_le_one_of_antitoneOn {f : ℝ → ℝ} {a b : ℝ}
    (hf : AntitoneOn f (Icc a b)) (h : f a - f b ≤ 1) : eVariationOn f (Icc a b) ≤ 1 := by
  rw [← eVariationOn.neg]
  exact eVariationOn_le_one_of_monotoneOn hf.neg (by simpa [sub_eq_add_neg, add_comm] using h)

/-- If `f` has variation at most `1` on `[0, c]` and on `[c, 1]`, then it has variation at most
`2` on `[0, 1]`. -/
private lemma eVariationOn_Icc_zero_one_le_two {f : ℝ → ℝ} {c : ℝ}
    (h₁ : eVariationOn f (Icc 0 c) ≤ 1) (h₂ : eVariationOn f (Icc c 1) ≤ 1) :
    eVariationOn f (Icc 0 1) ≤ 2 := by
  rcases lt_or_ge c 0 with hc₀ | hc₀
  · exact (eVariationOn.mono f (Set.Icc_subset_Icc_left hc₀.le)).trans (h₂.trans one_le_two)
  rcases le_or_gt c 1 with hc₁ | hc₁
  · have h := eVariationOn.Icc_add_Icc f hc₀ hc₁ (Set.mem_univ c)
    simp only [Set.univ_inter] at h
    rw [← h, ← one_add_one_eq_two]
    exact add_le_add h₁ h₂
  · exact (eVariationOn.mono f (Set.Icc_subset_Icc_right hc₁.le)).trans (h₁.trans one_le_two)

private lemma boundedVariationOn_of_le_two {f : ℝ → ℝ} (h : eVariationOn f (Icc 0 1) ≤ 2) :
    BoundedVariationOn f (Icc 0 1) :=
  ne_top_of_le_ne_top ENNReal.ofNat_ne_top h

private lemma toReal_le_two {f : ℝ → ℝ} (h : eVariationOn f (Icc 0 1) ≤ 2) :
    (eVariationOn f (Icc 0 1)).toReal ≤ 2 := by
  simpa using ENNReal.toReal_mono ENNReal.ofNat_ne_top h

private lemma indicator_sub_indicator_le_one (s : Set ℝ) (x y : ℝ) :
    s.indicator (1 : ℝ → ℝ) x - s.indicator 1 y ≤ 1 := by
  have := Set.indicator_le_self' (s := s) (f := (1 : ℝ → ℝ)) (fun _ _ ↦ zero_le_one) x
  have := Set.indicator_nonneg (s := s) (f := (1 : ℝ → ℝ)) (fun _ _ ↦ zero_le_one) y
  simp only [Pi.one_apply] at *
  linarith

/-- The indicator of an order-connected set `s` has variation at most `2` on `[0, 1]`, and so has
the indicator of its complement: both are monotone on one side of any point of `s` and antitone on
the other. -/
private lemma eVariationOn_indicator_le_two {s : Set ℝ} (hs : s.OrdConnected) :
    eVariationOn (s.indicator (1 : ℝ → ℝ)) (Icc 0 1) ≤ 2 ∧
      eVariationOn (sᶜ.indicator (1 : ℝ → ℝ)) (Icc 0 1) ≤ 2 := by
  obtain rfl | ⟨c, hc⟩ := s.eq_empty_or_nonempty
  · have h (b : ℝ) : eVariationOn (fun _ : ℝ ↦ b) (Icc 0 1) ≤ 2 := by
      rw [eVariationOn.constant_on (Set.subsingleton_singleton.anti
        ((Set.image_subset_range _ _).trans Set.range_const_subset))]
      exact zero_le
    rw [Set.indicator_empty, Set.compl_empty, Set.indicator_univ]
    exact ⟨h 0, h 1⟩
  have h₀ (u : Set ℝ) (t : ℝ) : 0 ≤ u.indicator (1 : ℝ → ℝ) t :=
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one) t
  have hl {a b : ℝ} (hb : b ≤ c) (hab : a ≤ b) (ha : a ∈ s) : b ∈ s := hs.out ha hc ⟨hab, hb⟩
  have hr {a b : ℝ} (ha : c ≤ a) (hab : a ≤ b) (hb : b ∈ s) : a ∈ s := hs.out hc hb ⟨ha, hab⟩
  constructor
  · refine eVariationOn_Icc_zero_one_le_two (c := c)
      (eVariationOn_le_one_of_monotoneOn (fun a _ b hb hab ↦ ?_)
        (indicator_sub_indicator_le_one _ _ _))
      (eVariationOn_le_one_of_antitoneOn (fun a ha b _ hab ↦ ?_)
        (indicator_sub_indicator_le_one _ _ _))
    · by_cases h : a ∈ s
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hl hb.2 hab h),
          Pi.one_apply, Pi.one_apply]
      · exact (Set.indicator_of_notMem h _).trans_le (h₀ s b)
    · by_cases h : b ∈ s
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (hr ha.1 hab h),
          Pi.one_apply, Pi.one_apply]
      · exact (Set.indicator_of_notMem h _).trans_le (h₀ s a)
  · refine eVariationOn_Icc_zero_one_le_two (c := c)
      (eVariationOn_le_one_of_antitoneOn (fun a _ b hb hab ↦ ?_)
        (indicator_sub_indicator_le_one _ _ _))
      (eVariationOn_le_one_of_monotoneOn (fun a ha b _ hab ↦ ?_)
        (indicator_sub_indicator_le_one _ _ _))
    · by_cases h : b ∈ sᶜ
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem fun ha ↦ h (hl hb.2 hab ha),
          Pi.one_apply, Pi.one_apply]
      · exact (Set.indicator_of_notMem h _).trans_le (h₀ sᶜ a)
    · by_cases h : a ∈ sᶜ
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem fun hb ↦ h (hr ha.1 hab hb),
          Pi.one_apply, Pi.one_apply]
      · exact (Set.indicator_of_notMem h _).trans_le (h₀ sᶜ b)

/-- A sum of nonnegative terms is at least the number of terms that are at least `1`. -/
private lemma card_le_sum_of_one_le {f : ℕ → ℝ} {S T : Finset ℕ} (hST : S ⊆ T)
    (h₀ : ∀ j, 0 ≤ f j) (h₁ : ∀ j ∈ S, 1 ≤ f j) : (#S : ℝ) ≤ ∑ j ∈ T, f j := by
  calc (#S : ℝ) ≤ ∑ j ∈ S, f j := by simpa using S.card_nsmul_le_sum f 1 h₁
    _ ≤ ∑ j ∈ T, f j := sum_le_sum_of_subset_of_nonneg hST fun j _ _ ↦ h₀ j

/-- If for each of the `m` indices `j ∈ S ⊆ [0, q)` some `x + j α - n` with `n : ℤ` lies in
`s ⊆ [0, 1)`, then at least `m` of the points `x + j α`, `j < q`, lie in `s` modulo `1`. -/
private lemma le_sum_indicator_fract {s : Set ℝ} (hs : s ⊆ Ico 0 1) {x α : ℝ} {q m : ℕ}
    {S : Finset ℕ} (hS : S ⊆ range q) (hm : #S = m) (h : ∀ j ∈ S, ∃ n : ℤ, x + j * α - n ∈ s) :
    (m : ℝ) ≤ ∑ j ∈ range q, s.indicator (1 : ℝ → ℝ) (Int.fract (x + j * α)) := by
  rw [← hm]
  refine card_le_sum_of_one_le hS (fun j ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    fun j hj ↦ ?_
  obtain ⟨n, hn⟩ := h j hj
  rw [← Int.fract_sub_intCast, Int.fract_eq_self.2 (hs hn), Set.indicator_of_mem hn,
    Pi.one_apply]

/-! ### The fraction must be in lowest terms -/

/-- The tent of height `1` and half-width `1 / 100` at the integers. -/
private noncomputable def tent (t : ℝ) : ℝ := max 0 (1 - 100 * |t - round t|)

private lemma tent_nonneg (t : ℝ) : 0 ≤ tent t := le_max_left _ _

private lemma tent_le_one (t : ℝ) : tent t ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg (t - round t)])

private lemma tent_periodic : Function.Periodic tent 1 := fun t ↦ by
  simp only [tent, round_add_one, Int.cast_add, Int.cast_one, add_sub_add_right_eq_sub]

/-- Near an integer `z`, the tent is at least `1 - 100 |t - z|`. -/
private lemma one_sub_le_tent (t : ℝ) (z : ℤ) : 1 - 100 * |t - z| ≤ tent t :=
  le_max_of_le_right (by linarith [round_le t z])

private lemma tent_of_mem_Icc_left {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 2)) :
    tent t = max 0 (1 - 100 * t) := by
  rw [tent, abs_sub_round_eq_min, Int.fract_eq_self.2 ⟨ht.1, by linarith [ht.2]⟩,
    min_eq_left (by linarith [ht.2])]

private lemma tent_of_mem_Icc_right {t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 1) :
    tent t = max 0 (1 - 100 * (1 - t)) := by
  rw [tent, abs_sub_round_eq_min]
  rcases ht.2.lt_or_eq with h | rfl
  · rw [Int.fract_eq_self.2 ⟨by linarith [ht.1], h⟩, min_eq_right (by linarith [ht.1])]
  · simp

private lemma antitoneOn_tent : AntitoneOn tent (Icc 0 (1 / 2)) := fun a ha b hb hab ↦ by
  rw [tent_of_mem_Icc_left ha, tent_of_mem_Icc_left hb]
  exact max_le_max le_rfl (by linarith)

private lemma monotoneOn_tent : MonotoneOn tent (Icc (1 / 2) 1) := fun a ha b hb hab ↦ by
  rw [tent_of_mem_Icc_right ha, tent_of_mem_Icc_right hb]
  exact max_le_max le_rfl (by linarith)

private lemma eVariationOn_tent_le : eVariationOn tent (Icc 0 1) ≤ 2 :=
  eVariationOn_Icc_zero_one_le_two (c := 1 / 2)
    (eVariationOn_le_one_of_antitoneOn antitoneOn_tent
      (by linarith [tent_nonneg (1 / 2), tent_le_one 0]))
    (eVariationOn_le_one_of_monotoneOn monotoneOn_tent
      (by linarith [tent_nonneg (1 / 2), tent_le_one 1]))

/-- The left half of the tent has integral at most `1 / 100`. -/
private lemma integral_max_zero_one_sub_le :
    ∫ t in (0 : ℝ)..(1 / 2), max 0 (1 - 100 * t) ≤ 1 / 100 := by
  have hc : Continuous fun t : ℝ ↦ max 0 (1 - 100 * t) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 100)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have h₁ : ∫ t in (0 : ℝ)..(1 / 100), max 0 (1 - 100 * t) ≤ ∫ _ in (0 : ℝ)..(1 / 100), 1 :=
    intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun t ht ↦ max_le zero_le_one (by linarith [ht.1])
  have h₂ : ∫ t in (1 / 100 : ℝ)..(1 / 2), max 0 (1 - 100 * t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun t ht ↦ ?_,
      intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le (by norm_num)] at ht
    exact max_eq_left (by linarith [ht.1])
  rw [h₂, add_zero]
  simpa using h₁

private lemma integral_tent_le : ∫ t in (0 : ℝ)..1, tent t ≤ 1 / 50 := by
  have hl : ∫ t in (0 : ℝ)..(1 / 2), tent t = ∫ t in (0 : ℝ)..(1 / 2), max 0 (1 - 100 * t) :=
    intervalIntegral.integral_congr fun t ht ↦
      tent_of_mem_Icc_left (by rwa [Set.uIcc_of_le (by norm_num)] at ht)
  have hr : ∫ t in (1 / 2 : ℝ)..1, tent t = ∫ t in (0 : ℝ)..(1 / 2), max 0 (1 - 100 * t) := by
    rw [intervalIntegral.integral_congr fun t ht ↦
      tent_of_mem_Icc_right (by rwa [Set.uIcc_of_le (by norm_num)] at ht),
      intervalIntegral.integral_comp_sub_left (fun t ↦ max 0 (1 - 100 * t))]
    norm_num
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2)
    (AntitoneOn.intervalIntegrable (by rw [Set.uIcc_of_le (by norm_num)]; exact antitoneOn_tent))
    (MonotoneOn.intervalIntegrable (by rw [Set.uIcc_of_le (by norm_num)]; exact monotoneOn_tent)),
    hl, hr]
  linarith [integral_max_zero_one_sub_le]

/-- **The fraction must be in lowest terms.** The Denjoy–Koksma inequality fails for fractions
`p / q` that are not reduced. For `α = 1 / 3 + 10⁻⁷`, `p / q = 3 / 9` and the tent `f` of height
`1` and half-width `1 / 100` at the integers, the points `0, 3 α, 6 α` lie within `10⁻⁶` of an
integer, so `∑_{j < 9} f (j α) > 2.99` while `9 ∫₀¹ f ≤ 0.18` and the variation is at most `2`. -/
theorem not_forall_abs_sum_sub_integral_le_of_abs_sub_le :
    ¬ ∀ (α : ℝ) (p : ℤ) (q : ℕ), |α - p / q| ≤ 1 / (q : ℝ) ^ 2 →
      ∀ f : ℝ → ℝ, Function.Periodic f 1 → BoundedVariationOn f (Icc 0 1) → ∀ x : ℝ,
        |∑ j ∈ range q, f (x + j * α) - q * ∫ t in (0 : ℝ)..1, f t| ≤
          (eVariationOn f (Icc 0 1)).toReal := by
  intro h
  have hα : |(1 / 3 + 1 / 10 ^ 7 : ℝ) - (3 : ℤ) / (9 : ℕ)| ≤ 1 / ((9 : ℕ) : ℝ) ^ 2 := by
    norm_num [abs_of_pos]
  have hDK := h _ 3 9 hα tent tent_periodic (boundedVariationOn_of_le_two eVariationOn_tent_le) 0
  have hsum : 2.99 ≤ ∑ j ∈ range 9, tent (0 + j * (1 / 3 + 1 / 10 ^ 7)) := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := {0, 3, 6})
      (by decide) fun j _ _ ↦ tent_nonneg _)
    have h₀ := one_sub_le_tent 0 0
    have h₃ := one_sub_le_tent (3 * (1 / 3 + 1 / 10 ^ 7)) 1
    have h₆ := one_sub_le_tent (6 * (1 / 3 + 1 / 10 ^ 7)) 2
    norm_num [abs_of_pos] at h₀ h₃ h₆ ⊢
    linarith
  have := le_abs_self (∑ j ∈ range 9, tent (0 + j * (1 / 3 + 1 / 10 ^ 7)) -
    ((9 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, tent t)
  push_cast at this hDK
  linarith [integral_tent_le, toReal_le_two eVariationOn_tent_le]

/-! ### The approximation hypothesis is needed -/

private lemma Icc_subset_Ico : Icc (0.554175 : ℝ) 0.631190 ⊆ Ico 0 1 :=
  Set.Icc_subset_Ico (by norm_num) (by norm_num)

private lemma eVariationOn_indicator_Icc_le :
    eVariationOn (fun t ↦ (Icc (0.554175 : ℝ) 0.631190).indicator (1 : ℝ → ℝ) (Int.fract t))
      (Icc 0 1) ≤ 2 := by
  refine le_of_eq_of_le (eVariationOn.eq_of_eqOn fun t ht ↦ ?_)
    (eVariationOn_indicator_le_two (s := Icc (0.554175 : ℝ) 0.631190) Set.ordConnected_Icc).1
  rcases ht.2.lt_or_eq with h | rfl
  · rw [Int.fract_eq_self.2 ⟨ht.1, h⟩]
  · rw [Int.fract_one, Set.indicator_of_notMem (by norm_num), Set.indicator_of_notMem (by norm_num)]

/-- **The approximation hypothesis is needed.** The Denjoy–Koksma inequality fails for reduced
fractions `p / q` far from `α`. For `α = φ`, `p / q = 161 / 100` and `f` the indicator of
`[0.554175, 0.631190]` read modulo `1`, ten of the points `j φ`, `j < 100`, lie in the interval,
against an expected `7.7015`, while the variation is at most `2`. -/
theorem not_forall_abs_sum_sub_integral_le_of_isCoprime :
    ¬ ∀ (α : ℝ) (p : ℤ) (q : ℕ), IsCoprime p q →
      ∀ f : ℝ → ℝ, Function.Periodic f 1 → BoundedVariationOn f (Icc 0 1) → ∀ x : ℝ,
        |∑ j ∈ range q, f (x + j * α) - q * ∫ t in (0 : ℝ)..1, f t| ≤
          (eVariationOn f (Icc 0 1)).toReal := by
  intro h
  set f : ℝ → ℝ := fun t ↦ (Icc (0.554175 : ℝ) 0.631190).indicator (1 : ℝ → ℝ) (Int.fract t) with hf
  have hper : Function.Periodic f 1 := fun t ↦ by simp only [hf, Int.fract_add_one]
  have hcop : IsCoprime (161 : ℤ) ((100 : ℕ) : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
  have hDK := h φ 161 100 hcop f hper
    (boundedVariationOn_of_le_two eVariationOn_indicator_Icc_le) 0
  have hint : ∫ t in (0 : ℝ)..1, f t = 0.631190 - 0.554175 := by
    rw [intervalIntegral.integral_indicator_one_fract measurableSet_Icc.nullMeasurableSet
      Icc_subset_Ico, Real.volume_real_Icc_of_le (by norm_num)]
  have hφ₁ : (1.6180339887 : ℝ) < φ := by rw [goldenRatio]; linarith [sqrt_five_gt_d10]
  have hφ₂ : φ < (1.61803398875 : ℝ) := by rw [goldenRatio]; linarith [sqrt_five_lt_d10]
  have hsum : ((10 : ℕ) : ℝ) ≤ ∑ j ∈ range 100, f (0 + j * φ) :=
    le_sum_indicator_fract (S := {1, 9, 22, 35, 43, 56, 64, 77, 90, 98}) Icc_subset_Ico
      (by decide) (by decide) fun j hj ↦ by
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨14, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨35, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨56, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨69, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨90, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨103, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨124, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨145, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨158, by push_cast; linarith, by push_cast; linarith⟩
  have := le_abs_self (∑ j ∈ range 100, f (0 + j * φ) - ((100 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, f t)
  rw [hint] at this hDK
  push_cast at this hDK hsum
  have hV : (eVariationOn f (Icc 0 1)).toReal ≤ 2 := toReal_le_two eVariationOn_indicator_Icc_le
  linarith

/-! ### Half the variation does not suffice -/

private lemma Ico_subset_Ico : Ico (0 : ℝ) (3 / 10) ⊆ Ico 0 1 :=
  Set.Ico_subset_Ico le_rfl (by norm_num)

private lemma eVariationOn_indicator_Ico_le :
    eVariationOn (fun t ↦ (Ico (0 : ℝ) (3 / 10)).indicator (1 : ℝ → ℝ) (Int.fract t))
      (Icc 0 1) ≤ 2 := by
  refine le_of_eq_of_le (eVariationOn.eq_of_eqOn fun t ht ↦ ?_)
    (eVariationOn_indicator_le_two (s := Ico (3 / 10 : ℝ) 1) Set.ordConnected_Ico).2
  rcases ht.2.lt_or_eq with h | rfl
  · rw [Int.fract_eq_self.2 ⟨ht.1, h⟩]
    by_cases h' : t < 3 / 10
    · have h₁ : t ∈ Ico (0 : ℝ) (3 / 10) := ⟨ht.1, h'⟩
      have h₂ : t ∈ (Ico (3 / 10 : ℝ) 1)ᶜ := fun h'' ↦ (not_lt.2 h''.1) h'
      rw [Set.indicator_of_mem h₁, Set.indicator_of_mem h₂]
    · have h₁ : t ∉ Ico (0 : ℝ) (3 / 10) := fun h'' ↦ h' h''.2
      have h₂ : t ∉ (Ico (3 / 10 : ℝ) 1)ᶜ := Set.notMem_compl_iff.2 ⟨not_lt.1 h', h⟩
      rw [Set.indicator_of_notMem h₁, Set.indicator_of_notMem h₂]
  · rw [Int.fract_one, Set.indicator_of_mem (by norm_num), Set.indicator_of_mem (by norm_num),
      Pi.one_apply, Pi.one_apply]

/-- **Half the variation does not suffice.** The Denjoy–Koksma inequality fails with the variation
replaced by half of it. For `α = φ`, its convergent `p / q = 21 / 13`, `f` the indicator of
`[0, 3 / 10)` read modulo `1` and `x = 3 / 50`, five of the thirteen points `x + j φ` lie in the
interval modulo `1`, so the error is at least `5 - 3.9 = 1.1`, while the variation is at most
`2`. -/
theorem not_forall_abs_sum_sub_integral_le_half_eVariationOn :
    ¬ ∀ (α : ℝ) (p : ℤ) (q : ℕ), IsCoprime p q → |α - p / q| ≤ 1 / (q : ℝ) ^ 2 →
      ∀ f : ℝ → ℝ, Function.Periodic f 1 → BoundedVariationOn f (Icc 0 1) → ∀ x : ℝ,
        |∑ j ∈ range q, f (x + j * α) - q * ∫ t in (0 : ℝ)..1, f t| ≤
          (eVariationOn f (Icc 0 1)).toReal / 2 := by
  intro h
  set f : ℝ → ℝ := fun t ↦ (Ico (0 : ℝ) (3 / 10)).indicator (1 : ℝ → ℝ) (Int.fract t) with hf
  have hper : Function.Periodic f 1 := fun t ↦ by simp only [hf, Int.fract_add_one]
  have hcop : IsCoprime (21 : ℤ) ((13 : ℕ) : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by norm_num)
  have hφ₁ : (1.6180339887 : ℝ) < φ := by rw [goldenRatio]; linarith [sqrt_five_gt_d10]
  have hφ₂ : φ < (1.61803398875 : ℝ) := by rw [goldenRatio]; linarith [sqrt_five_lt_d10]
  have hα : |φ - (21 : ℤ) / (13 : ℕ)| ≤ 1 / ((13 : ℕ) : ℝ) ^ 2 := by
    rw [abs_le]; push_cast; constructor <;> linarith
  have hDK := h φ 21 13 hcop hα f hper
    (boundedVariationOn_of_le_two eVariationOn_indicator_Ico_le) (3 / 50)
  have hint : ∫ t in (0 : ℝ)..1, f t = 3 / 10 := by
    rw [intervalIntegral.integral_indicator_one_fract measurableSet_Ico.nullMeasurableSet
      Ico_subset_Ico, Real.volume_real_Ico_of_le (by norm_num), sub_zero]
  have hsum : ((5 : ℕ) : ℝ) ≤ ∑ j ∈ range 13, f (3 / 50 + j * φ) :=
    le_sum_indicator_fract (S := {0, 2, 5, 8, 10}) Ico_subset_Ico (by decide) (by decide)
      fun j hj ↦ by
      simp only [mem_insert, mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨3, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨8, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨13, by push_cast; linarith, by push_cast; linarith⟩
      · exact ⟨16, by push_cast; linarith, by push_cast; linarith⟩
  have := le_abs_self
    (∑ j ∈ range 13, f (3 / 50 + j * φ) - ((13 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, f t)
  rw [hint] at this hDK
  push_cast at this hDK hsum
  have hV : (eVariationOn f (Icc 0 1)).toReal ≤ 2 := toReal_le_two eVariationOn_indicator_Ico_le
  linarith

/-! ### The boundary case of the approximation hypothesis -/

/-- For `α = 3 / 4` and `p / q = 1 / 2` the approximation hypothesis holds with equality,
`|α - p / q| = 1 / q ^ 2`, and the inequality applies. -/
example {f : ℝ → ℝ} (hper : Function.Periodic f 1) (hf : BoundedVariationOn f (Icc 0 1))
    (x : ℝ) :
    |f x + f (x + 3 / 4) - 2 * ∫ t in (0 : ℝ)..1, f t| ≤ (eVariationOn f (Icc 0 1)).toReal := by
  have h := denjoyKoksma (α := 3 / 4) (p := 1) (q := 2) isCoprime_one_left
    (by norm_num [abs_of_pos]) hper hf x
  simpa [sum_range_succ] using h

end TauCeti.DenjoyKoksmaExamples
