/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Martingale.Upcrossing
public import TauCeti.Probability.Process.Alternation
import TauCeti.Data.Finset.Sort
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure.CountableDiscontinuity
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.Order.Bounds.Countable
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Crossings.Alternating
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Upcrossing and maximal inequalities under a bound on the mean gains

Let `X` be a real adapted integrable process, and suppose that the strategies holding one unit or
nothing have bounded mean gains between times `r` and `t`: for some constant `C`,
`E[∑_{k < n} 1_{A_k} (X_{s_{k+1}} - X_{s_k})] ≤ C` for all times `r ≤ s_0 ≤ s_1 ≤ … ≤ s_n ≤ t` and
all events `A_k ∈ 𝓕_{s_k}`. A real process with this property for every `r ≤ t`, for a constant
depending on `r` and `t`, is a quasimartingale. A submartingale satisfies it, with
`C = E[X_t] - E[X_r]` (`MeasureTheory.Submartingale.integral_sum_indicator_sub_le`).

This file proves that Doob's inequalities only need this bound. For a countable set `S` of times in
`[r, t]`, uniformly in `S`:

* `m P(X has m alternations from ≤ a to ≥ b along S) ≤ (C + E[(a - X_t)⁺]) / (b - a)`;
* `ε P(∃ s ∈ S, ε < |X_s|) ≤ 2 C + E[X_r] + 2 E[(X_t)⁻]`.

Hence almost every path of `X` along a countable set `T` of times after `r` is bounded up to `t`
and has finitely many alternations between any two rational numbers: it has a limit along `T` on
each side of every time before `t` (`TauCeti.isRegularityFamily_regularitySet`). If the mean gains
are bounded between any two times, then almost every path along any countable set of times has a
limit on each side of all times simultaneously. These limits, along a countable dense set of times,
are what the construction of modifications with càdlàg paths starts from. The one-sided limits of
a submartingale do not need a finite measure, only a σ-finite filtration.

If the mean gains are bounded between any two times, for a second countable time set, `X` is
continuous in probability outside a countable set of times. The limits from the right along a
countable dense set of times thus agree almost surely with `X` at all times outside a countable set.
No condition on the filtration is needed. The countable set cannot be avoided: a deterministic
increasing process is a submartingale, and need not be right-continuous.

The inequalities along a sequence of times only need a preordered time set, and those along a set
of times a linearly ordered one.

## Main statements

* `MeasureTheory.StronglyAdapted.mul_integral_upcrossingsBefore_le`: the upcrossing inequality
  along a sequence of times.
* `MeasureTheory.StronglyAdapted.mul_measure_altSet_le`,
  `MeasureTheory.StronglyAdapted.measure_infiniteAlt_eq_zero`: alternations along a countable set
  of times.
* `MeasureTheory.StronglyAdapted.mul_measure_exists_lt_abs_le`,
  `MeasureTheory.StronglyAdapted.ae_exists_forall_abs_le`: the maximal inequality and the
  boundedness of the paths along a countable set of times.
* `MeasureTheory.StronglyAdapted.ae_mem_regularitySet`: regularity of the paths along a countable
  set of times.
* `MeasureTheory.StronglyAdapted.ae_forall_mem_regularitySet`: regularity of the paths between any
  two times, along any countable set of times, if the mean gains are bounded between any two times.
* `MeasureTheory.StronglyAdapted.ae_forall_exists_tendsto_nhdsGT`,
  `MeasureTheory.StronglyAdapted.ae_forall_exists_tendsto_nhdsLT`: along any countable set of times,
  the paths have one-sided limits at all times, if the mean gains are bounded between any two times.
* `MeasureTheory.StronglyAdapted.countable_not_tendstoInMeasure_nhds`: continuity in probability
  outside a countable set of times.
* `MeasureTheory.StronglyAdapted.countable_not_ae_eq_of_ae_tendsto_nhdsGT`: the limits from the
  right along a countable dense set of times agree with the process outside a countable set of
  times.
* `MeasureTheory.Submartingale.ae_mem_regularitySet`,
  `MeasureTheory.Submartingale.ae_forall_mem_regularitySet`,
  `MeasureTheory.Submartingale.ae_forall_exists_tendsto_nhdsGT`,
  `MeasureTheory.Submartingale.ae_forall_exists_tendsto_nhdsLT`,
  `MeasureTheory.Submartingale.countable_not_tendstoInMeasure_nhds`,
  `MeasureTheory.Submartingale.countable_not_ae_eq_of_ae_tendsto_nhdsGT`: the case of a
  submartingale.

## References

* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, 1992, Chapter VIII.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§8–9.
* K. M. Rao, *Quasi-martingales*, Mathematica Scandinavica 24 (1969), 79–92.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

section Pathwise

/-! ### Holding one unit up to, or after, the first passage of a level -/

variable {Ω : Type*}

/-- `c` times the indicator of a passage of `f` above `c` up to `N` is at most the gain of holding
one unit until the first such passage, plus `f 0 + (f N)⁻`. -/
private theorem indicator_exists_lt_le_sum (f : ℕ → Ω → ℝ) (c : ℝ) (N : ℕ) (ω : Ω) :
    {ω | ∃ k ≤ N, c < f k ω}.indicator (fun _ ↦ c) ω ≤
      ∑ k ∈ range N, {ω | ∀ j ≤ k, f j ω ≤ c}.indicator (fun ω ↦ f (k + 1) ω - f k ω) ω +
        f 0 ω + (f N ω)⁻ := by
  classical
  have key : (if ∃ k ≤ N, c < f k ω then c else f N ω) ≤
      ∑ k ∈ range N, {ω | ∀ j ≤ k, f j ω ≤ c}.indicator (fun ω ↦ f (k + 1) ω - f k ω) ω +
        f 0 ω := by
    induction N with
    | zero => simp only [nonpos_iff_eq_zero, exists_eq_left, range_zero, sum_empty]; grind
    | succ N ih =>
      have hiff : (∃ k ≤ N + 1, c < f k ω) ↔ (∃ k ≤ N, c < f k ω) ∨ c < f (N + 1) ω := by
        simp [Nat.le_add_one_iff, or_and_right, exists_or]
      have hnot : (∀ j ≤ N, f j ω ≤ c) ↔ ¬∃ k ≤ N, c < f k ω := by push Not; rfl
      rw [sum_range_succ]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff, hnot] at ih ⊢
      by_cases hN : ∃ k ≤ N, c < f k ω
      · -- the level is passed before `N`: the last step contributes nothing
        rw [ite_eq_left hN] at ih
        rw [ite_eq_left (Or.inl hN), ite_eq_right (not_not_intro hN)]
        linarith
      · -- the unit is still held at `N`: the last step contributes `f (N + 1) - f N`
        rw [ite_eq_right hN] at ih
        rw [ite_eq_left hN]
        split_ifs with h
        · linarith [h.resolve_left hN]
        · linarith
  simp only [Set.indicator_apply, Set.mem_ofPred_eq] at key ⊢
  split_ifs at key ⊢ <;> linarith [negPart_nonneg (f N ω), neg_le_negPart (f N ω)]

/-- `c` times the indicator of a passage of `f` below `-c` up to `N` is at most the gain of holding
one unit after the first such passage, plus `(f N)⁻`. -/
private theorem indicator_exists_lt_neg_le_sum (f : ℕ → Ω → ℝ) (c : ℝ) (N : ℕ) (ω : Ω) :
    {ω | ∃ k ≤ N, f k ω < -c}.indicator (fun _ ↦ c) ω ≤
      ∑ k ∈ range N, {ω | ∃ j ≤ k, f j ω < -c}.indicator (fun ω ↦ f (k + 1) ω - f k ω) ω +
        (f N ω)⁻ := by
  -- this is the first passage of `-f` above `c`: holding one unit of `f` after it is holding one
  -- unit of `f` always, and one unit of `-f` before it
  have h := indicator_exists_lt_le_sum (fun k ω ↦ -f k ω) c N ω
  have hset (k : ℕ) : {ω | ∃ j ≤ k, f j ω < -c} = {ω | ∀ j ≤ k, -f j ω ≤ c}ᶜ := by
    ext ω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le, lt_neg, exists_prop]
  have hN : {ω | ∃ k ≤ N, c < -f k ω} = {ω | ∃ k ≤ N, f k ω < -c} := by
    ext ω
    simp only [Set.mem_ofPred_eq, lt_neg]
  have hk (k : ℕ) : {ω | ∃ j ≤ k, f j ω < -c}.indicator (fun ω ↦ f (k + 1) ω - f k ω) ω =
      (f (k + 1) ω - f k ω) +
        {ω | ∀ j ≤ k, -f j ω ≤ c}.indicator (fun ω ↦ -f (k + 1) ω - -f k ω) ω := by
    rw [hset, Set.indicator_compl]
    simp only [Set.indicator_apply, Pi.sub_apply]
    split_ifs <;> ring
  rw [hN, negPart_neg] at h
  simp_rw [hk, sum_add_distrib, sum_range_sub (fun k ↦ f k ω)]
  linarith [posPart_sub_negPart (f N ω)]

end Pathwise

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {X : ι → Ω → ℝ} {S T : Set ι} {r t : ι} {a b C : ℝ}

section Sequence

/-! ### Inequalities along a sequence of times

In this section and the next, `X` is an adapted integrable real process, and `C` bounds the mean
gains between times `r` and `t` of the strategies which hold one unit of `X` or nothing. -/

variable [Preorder ι] {𝓕 : Filtration ι mΩ}
  (hX : StronglyAdapted 𝓕 X) (hint : ∀ i, Integrable (X i) P)
  (hC : ∀ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s → r ≤ s 0 → s n ≤ t →
    (∀ k, MeasurableSet[𝓕 (s k)] (A k)) →
    ∫ ω, ∑ k ∈ range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤ C)

omit [IsFiniteMeasure P] in
include hint hC in
/-- If `Z` is at most the gain of a strategy holding one unit of `X` or nothing, plus `g`, then its
mean is at most `C + E[g]`. -/
private theorem integral_le_add_integral_of_le_sum_indicator
    {s : ℕ → ι} (hs : Monotone s) (hr : r ≤ s 0) {N : ℕ} (hN : s N ≤ t) {A : ℕ → Set Ω}
    (hA : ∀ k, MeasurableSet[𝓕 (s k)] (A k)) {Z g : Ω → ℝ} (hZ : Integrable Z P)
    (hg : Integrable g P)
    (h : ∀ ω, Z ω ≤
      ∑ k ∈ range N, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω + g ω) :
    ∫ ω, Z ω ∂P ≤ C + ∫ ω, g ω ∂P := by
  have hsum : Integrable (fun ω ↦ ∑ k ∈ range N,
      (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω) P :=
    integrable_finsetSum _ fun k _ ↦ ((hint _).sub (hint _)).indicator (𝓕.le _ _ (hA k))
  refine (integral_mono hZ (hsum.add hg) h).trans ?_
  rw [integral_add' hsum hg]
  gcongr
  exact hC N s A hs hr hN hA

include hX hint hC

/-- **Upcrossing inequality.** Let `C` bound the mean gains between times `r` and `t` of the
strategies holding one unit of `X` or nothing. Then the mean number of upcrossings of `[a, b]` by
`X` along times `r ≤ s 0 ≤ s 1 ≤ … ≤ s N ≤ t` is at most `(C + E[(a - X_{s N})⁺]) / (b - a)`. -/
theorem _root_.MeasureTheory.StronglyAdapted.mul_integral_upcrossingsBefore_le
    (hab : a < b) {s : ℕ → ι} (hs : Monotone s) (hr : r ≤ s 0) {N : ℕ} (hN : s N ≤ t) :
    (b - a) * ∫ ω, (upcrossingsBefore a b (fun k ↦ X (s k)) N ω : ℝ) ∂P ≤
      C + ∫ ω, (a - X (s N) ω)⁺ ∂P := by
  have hY : StronglyAdapted (𝓕.comp hs) fun k ↦ X (s k) := hX.comp hs
  rw [← integral_const_mul]
  -- the upcrossing strategy holds one unit on the events where it is equal to `1`
  refine integral_le_add_integral_of_le_sum_indicator hint hC hs hr hN
    (A := fun k ↦ {ω | upcrossingStrat a b (fun k ↦ X (s k)) N k ω = 1})
    (fun k ↦ (𝓕.measurableSet_comp_iff hs k).1
      ((hY.upcrossingStrat k).measurable (measurableSet_singleton 1)))
    ((hY.integrable_upcrossingsBefore hab).const_mul _)
    (((integrable_const a).sub (hint _)).pos_part) fun ω ↦ ?_
  refine (mul_upcrossingsBefore_le_sum_add_posPart hab).trans_eq ?_
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rcases upcrossingStrat_eq_zero_or_one (a := a) (b := b) (f := fun k ↦ X (s k)) (N := N)
    (n := k) (ω := ω) with h | h <;> simp [h]

/-- The maximal inequality from above, along a sequence of times. -/
private theorem mul_measureReal_exists_lt_le
    {s : ℕ → ι} (hs : Monotone s) (hr : r ≤ s 0) {N : ℕ} (hN : s N ≤ t) (c : ℝ) :
    c * P.real {ω | ∃ k ≤ N, c < X (s k) ω} ≤
      C + (∫ ω, X (s 0) ω ∂P + ∫ ω, (X (s N) ω)⁻ ∂P) := by
  have hA (k : ℕ) : MeasurableSet[𝓕 (s k)] {ω | ∀ j ≤ k, X (s j) ω ≤ c} := by
    simp only [Set.ofPred_forall]
    exact .iInter fun j ↦ .iInter fun hj ↦ measurableSet_le
      ((hX _).mono (𝓕.mono (hs hj))).measurable measurable_const
  have hU : MeasurableSet {ω | ∃ k ≤ N, c < X (s k) ω} := by
    convert (𝓕.le _ _ (hA N)).compl using 1
    ext ω
    simp
  have hneg : Integrable (fun ω ↦ (X (s N) ω)⁻) P := (hint _).neg_part
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ hU, ← integral_add (hint _) hneg]
  exact integral_le_add_integral_of_le_sum_indicator hint hC hs hr hN hA
    ((integrable_const c).indicator hU) ((hint _).add hneg) fun ω ↦
    (indicator_exists_lt_le_sum (fun k ↦ X (s k)) c N ω).trans_eq (add_assoc _ _ _)

/-- The maximal inequality from below, along a sequence of times. -/
private theorem mul_measureReal_exists_lt_neg_le
    {s : ℕ → ι} (hs : Monotone s) (hr : r ≤ s 0) {N : ℕ} (hN : s N ≤ t) (c : ℝ) :
    c * P.real {ω | ∃ k ≤ N, X (s k) ω < -c} ≤ C + ∫ ω, (X (s N) ω)⁻ ∂P := by
  have hA (k : ℕ) : MeasurableSet[𝓕 (s k)] {ω | ∃ j ≤ k, X (s j) ω < -c} := by
    have h : {ω | ∃ j ≤ k, X (s j) ω < -c} = ⋃ j, ⋃ _ : j ≤ k, {ω | X (s j) ω < -c} := by
      ext ω
      simp
    rw [h]
    exact .iUnion fun j ↦ .iUnion fun hj ↦ measurableSet_lt
      ((hX _).mono (𝓕.mono (hs hj))).measurable measurable_const
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ (𝓕.le _ _ (hA N))]
  exact integral_le_add_integral_of_le_sum_indicator hint hC hs hr hN hA
    ((integrable_const c).indicator (𝓕.le _ _ (hA N))) (hint _).neg_part
    (indicator_exists_lt_neg_le_sum (fun k ↦ X (s k)) c N)

end Sequence

section CountableSet

/-! ### Inequalities along a countable set of times -/

variable [LinearOrder ι] {𝓕 : Filtration ι mΩ}
  (hX : StronglyAdapted 𝓕 X) (hint : ∀ i, Integrable (X i) P)
  (hC : ∀ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s → r ≤ s 0 → s n ≤ t →
    (∀ k, MeasurableSet[𝓕 (s k)] (A k)) →
    ∫ ω, ∑ k ∈ range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤ C)

include hX hint hC

/-- Alternations along a finite set of times. -/
private theorem mul_measure_altSet_finset_le (hab : a < b) (F : Finset ι) (hrt : r ≤ t)
    (hF : ↑F ⊆ Set.Icc r t) (m : ℕ) :
    m * P (altSet X F a b m) ≤ ENNReal.ofReal ((C + ∫ ω, (a - X t ω)⁺ ∂P) / (b - a)) := by
  obtain ⟨s, N, hs, hsmem, hlast, hsF⟩ :=
    F.exists_monotone_enum_insert_of_subset_Iic fun x hx ↦ (hF hx).2
  have hr : r ≤ s 0 := by
    rcases Set.mem_insert_iff.1 (hsmem 0) with h | h
    · exact hrt.trans_eq h.symm
    · exact (hF h).1
  have hsub : altSet X F a b m ⊆ {ω | (m : ℝ) ≤ upcrossingsBefore a b (fun k ↦ X (s k)) N ω} := by
    intro ω hω
    obtain ⟨c, hc, hcF, hca, hcb⟩ := mem_altSet_iff.1 hω
    choose! j hj hsj using fun i (hi : i < 2 * m) ↦ hsF (c i) (hcF i hi)
    refine (Nat.cast_le (α := ℝ)).2 ((le_upcrossingsBefore_iff_exists_alternating hab).2
      ⟨j, fun i hi k hk hik ↦ hs.reflect_lt ?_, hj, fun i hi ↦ ?_, fun i hi ↦ ?_⟩)
    · rw [hsj i hi, hsj k hk]
      exact hc hi hk hik
    · rw [hsj _ (by omega)]
      exact hca i hi
    · rw [hsj _ (by omega)]
      exact hcb i hi
  have hU : Integrable (fun ω ↦ (upcrossingsBefore a b (fun k ↦ X (s k)) N ω : ℝ)) P :=
    (hX.comp hs).integrable_upcrossingsBefore hab
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ Nat.cast_nonneg _) hU (m : ℝ)
  have hup := hX.mul_integral_upcrossingsBefore_le hint hC hab hs hr hlast.le
  rw [hlast] at hup
  calc m * P (altSet X F a b m)
      ≤ ENNReal.ofReal (m * P.real
          {ω | (m : ℝ) ≤ upcrossingsBefore a b (fun k ↦ X (s k)) N ω}) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ofReal_measureReal]
        gcongr
    _ ≤ _ := by
        gcongr
        rw [le_div_iff₀' (sub_pos.2 hab)]
        exact (mul_le_mul_of_nonneg_left hmarkov (sub_pos.2 hab).le).trans hup

/-- **Alternations are rare.** Let `C` bound the mean gains between times `r` and `t` of the
strategies holding one unit of `X` or nothing. Then the measure of the event that `X` alternates
`m` times between `a` and `b` along a countable set `S` of times in `[r, t]` is at most
`(C + E[(a - X_t)⁺]) / ((b - a) m)`, whatever `S`. -/
theorem _root_.MeasureTheory.StronglyAdapted.mul_measure_altSet_le (hab : a < b)
    (hS : S.Countable) (hSt : S ⊆ Set.Icc r t) (m : ℕ) :
    m * P (altSet X S a b m) ≤ ENNReal.ofReal ((C + ∫ ω, (a - X t ω)⁺ ∂P) / (b - a)) := by
  obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
  · -- along no times, there is no alternation
    obtain rfl | hm := Nat.eq_zero_or_pos m
    · simp
    · simp [hm.ne']
  exact mul_measure_le_of_forall_finset (G := fun S ↦ altSet X S a b m)
    (fun _ _ h ↦ altSet_subset_altSet h le_rfl le_rfl) hS altSet_eq_iUnion_finset fun F hF ↦
    mul_measure_altSet_finset_le hX hint hC hab F ((hSt hx).1.trans (hSt hx).2) (hF.trans hSt) m

/-- Almost surely, `X` does not alternate infinitely many times between `a` and `b` along a
countable set of times in `[r, t]`, if the strategies holding one unit of `X` or nothing have
bounded mean gains between times `r` and `t`. -/
theorem _root_.MeasureTheory.StronglyAdapted.measure_infiniteAlt_eq_zero (hab : a < b)
    (hS : S.Countable) (hSt : S ⊆ Set.Icc r t) :
    P (infiniteAlt X S a b) = 0 := by
  by_contra h0
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt h0
    (ENNReal.ofReal_ne_top (r := (C + ∫ ω, (a - X t ω)⁺ ∂P) / (b - a)))
  refine (hm.trans_le ?_).false
  exact le_trans (by gcongr; exact fun ω hω ↦ mem_infiniteAlt_iff.1 hω m)
    (hX.mul_measure_altSet_le hint hC hab hS hSt m)

/-- The maximal inequality along a finite set of times. -/
private theorem mul_measure_exists_lt_abs_finset_le
    (ε : ℝ≥0) (F : Finset ι) (hrt : r ≤ t) (hF : ↑F ⊆ Set.Icc r t) :
    ε * P {ω | ∃ s ∈ F, ε < |X s ω|} ≤
      ENNReal.ofReal (2 * C + ∫ ω, X r ω ∂P + 2 * ∫ ω, (X t ω)⁻ ∂P) := by
  classical
  have hFt : ↑(insert r F) ⊆ Set.Iic t := by
    rw [coe_insert]
    exact Set.insert_subset hrt fun x hx ↦ (hF hx).2
  obtain ⟨s, N, hs, hsmem, hlast, hsF⟩ := (insert r F).exists_monotone_enum_insert_of_subset_Iic hFt
  -- the sequence starts from `r`
  have h0 : s 0 = r := by
    obtain ⟨k, -, hk⟩ := hsF r (mem_insert_self _ _)
    refine le_antisymm (hk ▸ hs k.zero_le) ?_
    have := hsmem 0
    simp only [coe_insert, Set.mem_insert_iff] at this
    rcases this with h | h | h
    · exact h ▸ hrt
    · exact h.ge
    · exact (hF h).1
  have hsub : {ω | ∃ s ∈ F, ε < |X s ω|} ⊆
      {ω | ∃ k ≤ N, (ε : ℝ) < X (s k) ω} ∪ {ω | ∃ k ≤ N, X (s k) ω < -ε} := by
    rintro ω ⟨x, hx, hxω⟩
    obtain ⟨k, hk, rfl⟩ := hsF x (mem_insert_of_mem hx)
    rcases lt_abs.1 hxω with h | h
    · exact Or.inl ⟨k, hk.le, h⟩
    · exact Or.inr ⟨k, hk.le, lt_neg.1 h⟩
  have hup := mul_measureReal_exists_lt_le hX hint hC hs h0.ge hlast.le ε
  have hlow := mul_measureReal_exists_lt_neg_le hX hint hC hs h0.ge hlast.le ε
  rw [hlast] at hup hlow
  rw [h0] at hup
  calc ε * P {ω | ∃ s ∈ F, ε < |X s ω|}
      ≤ ENNReal.ofReal (ε * (P.real {ω | ∃ k ≤ N, (ε : ℝ) < X (s k) ω} +
          P.real {ω | ∃ k ≤ N, X (s k) ω < -ε})) := by
        rw [ENNReal.ofReal_mul ε.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_add measureReal_nonneg measureReal_nonneg, ofReal_measureReal,
          ofReal_measureReal]
        gcongr
        exact (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ _ := by
        gcongr
        linarith

/-- **Maximal inequality.** Let `C` bound the mean gains between times `r` and `t` of the
strategies holding one unit of `X` or nothing. Then, for every countable set `S` of times in
`[r, t]`, `ε P(∃ s ∈ S, ε < |X_s|) ≤ 2 C + E[X_r] + 2 E[(X_t)⁻]`. -/
theorem _root_.MeasureTheory.StronglyAdapted.mul_measure_exists_lt_abs_le
    (ε : ℝ≥0) (hS : S.Countable) (hSt : S ⊆ Set.Icc r t) :
    ε * P {ω | ∃ s ∈ S, ε < |X s ω|} ≤
      ENNReal.ofReal (2 * C + ∫ ω, X r ω ∂P + 2 * ∫ ω, (X t ω)⁻ ∂P) := by
  obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
  · simp
  exact mul_measure_exists_mem_le_of_forall_finset hS fun F hF ↦
    mul_measure_exists_lt_abs_finset_le hX hint hC ε F ((hSt hx).1.trans (hSt hx).2) (hF.trans hSt)

/-- Almost every path of `X` is bounded along a countable set of times in `[r, t]`, if the
strategies holding one unit of `X` or nothing have bounded mean gains between times `r` and `t`. -/
theorem _root_.MeasureTheory.StronglyAdapted.ae_exists_forall_abs_le
    (hS : S.Countable) (hSt : S ⊆ Set.Icc r t) : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ s ∈ S, |X s ω| ≤ M := by
  rw [ae_iff]
  by_contra h0
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h0
    (ENNReal.ofReal_ne_top (r := 2 * C + ∫ ω, X r ω ∂P + 2 * ∫ ω, (X t ω)⁻ ∂P))
  refine (hn.trans_le (le_trans ?_ (hX.mul_measure_exists_lt_abs_le hint hC n hS hSt))).false
  rw [ENNReal.coe_natCast]
  gcongr
  intro hω
  push Not at hω
  exact hω n

/-- **Regularity of the paths along a countable set of times.** Let `X` be a real adapted integrable
process such that the strategies holding one unit of `X` or nothing have bounded mean gains between
times `r` and `t`. Along a countable set `T` of times after `r`, almost every path of `X` is bounded
up to `t` and has finitely many alternations between any two rational numbers. By
`TauCeti.isRegularityFamily_regularitySet`, it then has a limit along `T` on each side of every
time before `t`. -/
theorem _root_.MeasureTheory.StronglyAdapted.ae_mem_regularitySet
    (hT : T.Countable) (hTr : T ⊆ Set.Ici r) : ∀ᵐ ω ∂P, ω ∈ regularitySet T X t := by
  have hTt : (T ∩ Set.Iic t).Countable := hT.mono Set.inter_subset_left
  have hTrt : T ∩ Set.Iic t ⊆ Set.Icc r t := fun s hs ↦ ⟨hTr hs.1, hs.2⟩
  have halt : ∀ᵐ ω ∂P, ∀ q r : ℚ, q < r → ω ∉ infiniteAlt X (T ∩ Set.Iic t) q r := by
    simp only [ae_all_iff]
    exact fun q r hqr ↦ measure_eq_zero_iff_ae_notMem.1
      (hX.measure_infiniteAlt_eq_zero hint hC (Rat.cast_lt.2 hqr) hTt hTrt)
  filter_upwards [halt, hX.ae_exists_forall_abs_le hint hC hTt hTrt] with ω h1 h2 using
    mem_regularitySet_iff.2 ⟨h1, h2⟩

end CountableSet

/-- **Regularity of the paths of a submartingale along a countable set of times.** Along a countable
set `T` of times after `r`, almost every path of a real submartingale is bounded up to `t` and has
finitely many alternations between any two rational numbers. By
`TauCeti.isRegularityFamily_regularitySet`, it then has a limit along `T` on each side of every
time before `t`. -/
theorem _root_.MeasureTheory.Submartingale.ae_mem_regularitySet [LinearOrder ι]
    {𝓕 : Filtration ι mΩ} (hX : Submartingale X 𝓕 P) (hT : T.Countable) (hTr : T ⊆ Set.Ici r)
    (t : ι) : ∀ᵐ ω ∂P, ω ∈ regularitySet T X t :=
  hX.stronglyAdapted.ae_mem_regularitySet hX.integrable
    (fun _ _ _ hs hr ht hA ↦ hX.integral_sum_indicator_sub_le hs hr ht hA) hT hTr

section OneSidedLimits

/-! ### Regularity between any two times, and one-sided limits at all times

In this section, the mean gains between times `r` and `t` of the strategies which hold one unit of
`X` or nothing are bounded for all `r < t`, by a constant which depends on `r` and `t`. -/

variable [LinearOrder ι] {𝓕 : Filtration ι mΩ}

/-- **Regularity of the paths between any two times.** Let `X` be a real adapted integrable process
such that the strategies holding one unit of `X` or nothing have bounded mean gains between any two
times. Along any countable set `T` of times, almost every path of `X` is, between any two times,
bounded with finitely many alternations between any two rational numbers. The null set does not
depend on the two times. -/
theorem _root_.MeasureTheory.StronglyAdapted.ae_forall_mem_regularitySet
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ i, Integrable (X i) P)
    (hC : ∀ r t, r < t → ∃ C : ℝ, ∀ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s → r ≤ s 0 →
      s n ≤ t → (∀ k, MeasurableSet[𝓕 (s k)] (A k)) →
      ∫ ω, ∑ k ∈ range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤ C)
    (hT : T.Countable) : ∀ᵐ ω ∂P, ∀ r t, ω ∈ regularitySet (T ∩ Set.Ici r) X t := by
  obtain ⟨L, hL, hTL⟩ := hT.exists_countable_forall_inter_Ici_subset_Ici
  obtain ⟨D, hD, hTD⟩ := hT.exists_countable_forall_inter_Iic_subset_Iic
  have h : ∀ᵐ ω ∂P, ∀ r ∈ L, ∀ t ∈ D, ω ∈ regularitySet (T ∩ Set.Ici r) X t := by
    refine (ae_ball_iff hL).2 fun r _ ↦ (ae_ball_iff hD).2 fun t _ ↦ ?_
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s → r ≤ s 0 →
        s n ≤ t → (∀ k, MeasurableSet[𝓕 (s k)] (A k)) →
        ∫ ω, ∑ k ∈ range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤ C := by
      obtain hrt | htr := lt_or_ge r t
      · exact hC r t hrt
      · -- there are no gains between `r` and `t`
        refine ⟨0, fun n s A hs hr ht _ ↦ (integral_eq_zero_of_ae (.of_forall fun ω ↦ ?_)).le⟩
        refine sum_eq_zero fun k hk ↦ ?_
        have h : s (k + 1) = s k := le_antisymm
          ((hs (mem_range.1 hk)).trans (ht.trans (htr.trans (hr.trans (hs k.zero_le)))))
          (hs k.le_succ)
        simp [h]
    exact hX.ae_mem_regularitySet hint hC (hT.mono Set.inter_subset_left) Set.inter_subset_right
  filter_upwards [h] with ω hω r t
  obtain ⟨r', hr', hr⟩ := hTL r
  obtain ⟨t', ht', ht⟩ := hTD t
  have hsub : T ∩ Set.Ici r ∩ Set.Iic t ⊆ T ∩ Set.Ici r' ∩ Set.Iic t' :=
    fun s hs ↦ ⟨⟨hs.1.1, hr hs.1⟩, ht ⟨hs.1.1, hs.2⟩⟩
  exact regularitySet_subset_regularitySet hsub (hω r' hr' t' ht')

/-- **Regularity of the paths of a submartingale between any two times.** Along any countable set
`T` of times, almost every path of a real submartingale is, between any two times, bounded with
finitely many alternations between any two rational numbers. -/
theorem _root_.MeasureTheory.Submartingale.ae_forall_mem_regularitySet
    (hX : Submartingale X 𝓕 P) (hT : T.Countable) :
    ∀ᵐ ω ∂P, ∀ r t, ω ∈ regularitySet (T ∩ Set.Ici r) X t :=
  hX.stronglyAdapted.ae_forall_mem_regularitySet hX.integrable
    (fun _ _ _ ↦ ⟨_, fun _ _ _ hs hr ht hA ↦ hX.integral_sum_indicator_sub_le hs hr ht hA⟩) hT

variable [TopologicalSpace ι] [OrderClosedTopology ι]

/-- Let `X` be a real adapted integrable process such that the strategies holding one unit of
`X` or nothing have bounded mean gains between any two times. Along any countable set of times,
almost every path of `X` has a limit from the right at all times simultaneously. -/
theorem _root_.MeasureTheory.StronglyAdapted.ae_forall_exists_tendsto_nhdsGT
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ i, Integrable (X i) P)
    (hC : ∀ r t, r < t → ∃ C : ℝ, ∀ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s → r ≤ s 0 →
      s n ≤ t → (∀ k, MeasurableSet[𝓕 (s k)] (A k)) →
      ∫ ω, ∑ k ∈ range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤ C)
    (hT : T.Countable) : ∀ᵐ ω ∂P, ∀ x, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Set.Ioi x] x) (𝓝 y) :=
  (hX.ae_forall_mem_regularitySet hint hC hT).mono
    fun _ ↦ exists_tendsto_nhdsGT_of_forall_mem_regularitySet

/-- Let `X` be a real adapted integrable process such that the strategies holding one unit of
`X` or nothing have bounded mean gains between any two times. Along any countable set of times,
almost every path of `X` has a limit from the left at all times simultaneously. -/
theorem _root_.MeasureTheory.StronglyAdapted.ae_forall_exists_tendsto_nhdsLT
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ i, Integrable (X i) P)
    (hC : ∀ r t, r < t → ∃ C : ℝ, ∀ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s → r ≤ s 0 →
      s n ≤ t → (∀ k, MeasurableSet[𝓕 (s k)] (A k)) →
      ∫ ω, ∑ k ∈ range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤ C)
    (hT : T.Countable) : ∀ᵐ ω ∂P, ∀ x, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Set.Iio x] x) (𝓝 y) :=
  (hX.ae_forall_mem_regularitySet hint hC hT).mono
    fun _ ↦ exists_tendsto_nhdsLT_of_forall_mem_regularitySet

omit [IsFiniteMeasure P] in
/-- Along any countable set of times, almost every path of a real submartingale has one-sided limits
at all times, for a filtration which is σ-finite: on an event of finite measure known at time `r`,
the submartingale from time `r` on lives on a finite measure space. -/
private theorem _root_.MeasureTheory.Submartingale.ae_forall_exists_tendsto
    [SigmaFiniteFiltration P 𝓕] (hX : Submartingale X 𝓕 P) (hT : T.Countable) :
    ∀ᵐ ω ∂P, ∀ x, (∃ y, Tendsto (X · ω) (𝓝[T ∩ Set.Ioi x] x) (𝓝 y)) ∧
      ∃ y, Tendsto (X · ω) (𝓝[T ∩ Set.Iio x] x) (𝓝 y) := by
  have h (r : ι) : ∀ᵐ ω ∂P, ∀ x,
      (∃ y, Tendsto (fun s ↦ X (max r s) ω) (𝓝[T ∩ Set.Ioi x] x) (𝓝 y)) ∧
        ∃ y, Tendsto (fun s ↦ X (max r s) ω) (𝓝[T ∩ Set.Iio x] x) (𝓝 y) := by
    rw [← Measure.restrict_univ (μ := P), ← iUnion_spanningSets (P.trim (𝓕.le r)),
      ae_restrict_iUnion_iff]
    intro n
    set A := spanningSets (P.trim (𝓕.le r)) n
    have hA : MeasurableSet[𝓕 r] A := measurableSet_spanningSets _ n
    have : IsFiniteMeasure (P.restrict A) := isFiniteMeasure_restrict.2
      ((trim_measurableSet_eq (𝓕.le r) hA).symm.trans_lt (measure_spanningSets_lt_top _ n)).ne
    have hmax : Monotone (max r) := fun _ _ h ↦ max_le_max le_rfl h
    have hY : Submartingale (fun s ↦ X (max r s)) (𝓕.comp hmax) (P.restrict A) := by
      refine submartingale_of_setIntegral_le (hX.stronglyAdapted.comp hmax)
        (fun s ↦ (hX.integrable _).restrict) fun i j hij B hB ↦ ?_
      rw [Measure.restrict_restrict ((𝓕.comp hmax).le i B hB)]
      rw [Filtration.measurableSet_comp_iff] at hB
      exact hX.setIntegral_le (hmax hij) (hB.inter (𝓕.mono (le_max_left r i) _ hA))
    filter_upwards [hY.ae_forall_mem_regularitySet hT] with ω hω x using
      ⟨exists_tendsto_nhdsGT_of_forall_mem_regularitySet hω x,
        exists_tendsto_nhdsLT_of_forall_mem_regularitySet hω x⟩
  -- countably many starting times `r` are enough
  obtain ⟨L, hL, hTL⟩ := hT.exists_countable_forall_inter_Ici_subset_Ici
  filter_upwards [(ae_ball_iff hL).2 fun r _ ↦ h r] with ω hω x
  constructor
  · obtain ⟨r, hr, hxr⟩ := hTL x
    obtain ⟨y, hy⟩ := (hω r hr x).1
    refine ⟨y, hy.congr' (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)⟩
    rw [max_eq_right (Set.mem_Ici.1 (hxr ⟨hs.1, (Set.mem_Ioi.1 hs.2).le⟩))]
  · obtain hTx | ⟨u, -, hux⟩ := (T ∩ Set.Iio x).eq_empty_or_nonempty
    · exact ⟨0, by simp [hTx]⟩
    obtain ⟨r, hr, hur⟩ := hTL u
    obtain ⟨y, hy⟩ := (hω r hr x).2
    refine ⟨y, hy.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hux)]
      with s hs hus
    rw [max_eq_right (Set.mem_Ici.1 (hur ⟨hs.1, (Set.mem_Ioi.1 hus).le⟩))]

omit [IsFiniteMeasure P] in
/-- Along any countable set of times, almost every path of a real submartingale has a limit from the
right at all times simultaneously. The filtration only has to be σ-finite. -/
theorem _root_.MeasureTheory.Submartingale.ae_forall_exists_tendsto_nhdsGT
    [SigmaFiniteFiltration P 𝓕] (hX : Submartingale X 𝓕 P) (hT : T.Countable) :
    ∀ᵐ ω ∂P, ∀ x, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Set.Ioi x] x) (𝓝 y) :=
  (hX.ae_forall_exists_tendsto hT).mono fun _ h x ↦ (h x).1

omit [IsFiniteMeasure P] in
/-- Along any countable set of times, almost every path of a real submartingale has a limit from the
left at all times simultaneously. The filtration only has to be σ-finite. -/
theorem _root_.MeasureTheory.Submartingale.ae_forall_exists_tendsto_nhdsLT
    [SigmaFiniteFiltration P 𝓕] (hX : Submartingale X 𝓕 P) (hT : T.Countable) :
    ∀ᵐ ω ∂P, ∀ x, ∃ y, Tendsto (X · ω) (𝓝[T ∩ Set.Iio x] x) (𝓝 y) :=
  (hX.ae_forall_exists_tendsto hT).mono fun _ h x ↦ (h x).2

end OneSidedLimits

section ExceptionalTimes

/-! ### Right limits agree with the process outside a countable set of times

In this section, the mean gains between times `r` and `t` of the strategies which hold one unit of
`X` or nothing are bounded for all `r < t`, by a constant which depends on `r` and `t`. -/

variable [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]
  {𝓕 : Filtration ι mΩ}

/-- **Continuity in probability outside a countable set of times.** Let `X` be a real adapted
integrable process such that the strategies holding one unit of `X` or nothing have bounded mean
gains between any two times. Then `X s → X t` in measure as `s → t`, from both sides, for all `t`
outside a countable set. -/
theorem _root_.MeasureTheory.StronglyAdapted.countable_not_tendstoInMeasure_nhds
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ i, Integrable (X i) P)
    (hC : ∀ r t, r < t → ∃ C : ℝ, ∀ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s → r ≤ s 0 →
      s n ≤ t → (∀ k, MeasurableSet[𝓕 (s k)] (A k)) →
      ∫ ω, ∑ k ∈ range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤ C) :
    {t | ¬TendstoInMeasure P X (𝓝 t) (X t)}.Countable :=
  countable_not_tendstoInMeasure_nhds_of_forall_countable (fun t ↦ (hint t).aestronglyMeasurable)
    fun p _ hT ↦ (hX.ae_forall_exists_tendsto_nhdsGT hint hC hT).mono fun _ h ↦ h p

/-- **Right limits agree with the process outside a countable set of times.** Let `X` be a real
adapted integrable process such that the strategies holding one unit of `X` or nothing have bounded
mean gains between any two times. Let `T` be a countable dense set of times, and let `Y t` be almost
surely the limit of `X` from the right at `t` along `T`, for every `t`. Then `Y t = X t` almost
surely, for all `t` outside a countable set. -/
theorem _root_.MeasureTheory.StronglyAdapted.countable_not_ae_eq_of_ae_tendsto_nhdsGT
    (hX : StronglyAdapted 𝓕 X) (hint : ∀ i, Integrable (X i) P)
    (hC : ∀ r t, r < t → ∃ C : ℝ, ∀ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s → r ≤ s 0 →
      s n ≤ t → (∀ k, MeasurableSet[𝓕 (s k)] (A k)) →
      ∫ ω, ∑ k ∈ range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤ C)
    (hT : T.Countable) (hTd : Dense T) {Y : ι → Ω → ℝ}
    (hY : ∀ t, ∀ᵐ ω ∂P, Tendsto (X · ω) (𝓝[T ∩ Set.Ioi t] t) (𝓝 (Y t ω))) :
    {t | ¬Y t =ᵐ[P] X t}.Countable :=
  MeasureTheory.countable_not_ae_eq_of_ae_tendsto_nhdsGT
    (fun t ↦ (hint t).aestronglyMeasurable)
    (fun p _ hS ↦ (hX.ae_forall_exists_tendsto_nhdsGT hint hC hS).mono fun _ h ↦ h p) hT hTd hY

/-- **A submartingale is continuous in probability outside a countable set of times**: for all `t`
outside a countable set, `X s → X t` in measure as `s → t`, from both sides. No regularity of the
filtration or of `s ↦ E[X s]` is assumed. -/
theorem _root_.MeasureTheory.Submartingale.countable_not_tendstoInMeasure_nhds
    (hX : Submartingale X 𝓕 P) : {t | ¬TendstoInMeasure P X (𝓝 t) (X t)}.Countable :=
  hX.stronglyAdapted.countable_not_tendstoInMeasure_nhds hX.integrable fun _ _ _ ↦
    ⟨_, fun _ _ _ hs hr ht hA ↦ hX.integral_sum_indicator_sub_le hs hr ht hA⟩

/-- **The right limits of a submartingale agree with it outside a countable set of times.** Let `T`
be a countable dense set of times, and let `Y t` be almost surely the limit of the submartingale `X`
from the right at `t` along `T`, for every `t`. Then `Y t = X t` almost surely, for all `t` outside
a countable set. -/
theorem _root_.MeasureTheory.Submartingale.countable_not_ae_eq_of_ae_tendsto_nhdsGT
    (hX : Submartingale X 𝓕 P) (hT : T.Countable) (hTd : Dense T) {Y : ι → Ω → ℝ}
    (hY : ∀ t, ∀ᵐ ω ∂P, Tendsto (X · ω) (𝓝[T ∩ Set.Ioi t] t) (𝓝 (Y t ω))) :
    {t | ¬Y t =ᵐ[P] X t}.Countable :=
  hX.stronglyAdapted.countable_not_ae_eq_of_ae_tendsto_nhdsGT hX.integrable
    (fun _ _ _ ↦ ⟨_, fun _ _ _ hs hr ht hA ↦ hX.integral_sum_indicator_sub_le hs hr ht hA⟩)
    hT hTd hY

end ExceptionalTimes

end TauCeti
