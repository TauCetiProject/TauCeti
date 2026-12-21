/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Upcrossing
public import TauCeti.Probability.Process.Alternation
import TauCeti.Data.Finset.Sort
import TauCeti.Probability.Martingale.Crossings.Alternating
import TauCeti.Probability.Process.Filtration.Comp

/-!
# Upcrossing and maximal inequalities under a bound on the mean gains

Let `X` be a real adapted integrable process on a linearly ordered time set, and suppose that the
strategies holding one unit or nothing have bounded mean gains up to time `t`: for some constant
`C`, `E[∑_{k < n} 1_{A_k} (X_{s_{k+1}} - X_{s_k})] ≤ C` for all times `s_0 ≤ s_1 ≤ … ≤ s_n ≤ t` and
all events `A_k ∈ 𝓕_{s_k}`. A real process with this property at every `t`, for a constant depending
on `t`, is a quasimartingale. A submartingale satisfies it, with `C = E[X_t] - E[X_⊥]`.

This file proves that Doob's inequalities only need this bound. For a countable set `S` of times up
to `t`, uniformly in `S`:

* `m P(X has m alternations from ≤ a to ≥ b along S) ≤ (C + E[(a - X_t)⁺]) / (b - a)`;
* `ε P(∃ s ∈ S, ε < |X_s|) ≤ 2 C + E[X_r] + 2 E[(X_t)⁻]` if `r` is a time before those of `S`.

Hence almost every path of `X` along a countable set `T` of times is bounded up to `t` and has
finitely many alternations between any two rational numbers: it has a limit along `T` on each side
of every time before `t` (`TauCeti.isRegularityFamily_regularitySet`). These limits, along a
countable dense set of times, are what the construction of modifications with càdlàg paths starts
from.

## Main statements

* `TauCeti.mul_integral_upcrossingsBefore_le`: the upcrossing inequality along a sequence of times.
* `TauCeti.mul_measure_altSet_le`, `TauCeti.measure_infiniteAlt_eq_zero`: alternations along a
  countable set of times.
* `TauCeti.mul_measure_exists_lt_abs_le`, `TauCeti.ae_exists_forall_abs_le`: the maximal inequality
  and the boundedness of the paths along a countable set of times.
* `TauCeti.ae_mem_regularitySet`: regularity of the paths along a countable set of times.
* `MeasureTheory.Submartingale.integral_sum_indicator_sub_le`,
  `MeasureTheory.Submartingale.ae_mem_regularitySet`: the case of a submartingale.

## References

* S. He, J. Wang, J. Yan, *Semimartingale theory and stochastic calculus*, 1992, Chapter VIII.
* M. Métivier, *Semimartingales: a course on stochastic processes*, de Gruyter, 1982, §§8–9.
* K. M. Rao, *Quasi-martingales*, Mathematica Scandinavica 24 (1969), 79–92.
-/

public section

open Filter Finset MeasureTheory
open scoped ENNReal NNReal

/-- **A submartingale has bounded mean gains.** The mean gain of a strategy which holds one unit or
nothing against a submartingale is at most the mean increment of the submartingale. -/
theorem MeasureTheory.Submartingale.integral_sum_indicator_sub_le {ι Ω : Type*} [Preorder ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration P 𝓕]
    {X : ι → Ω → ℝ} (hX : Submartingale X 𝓕 P) {r t : ι} {n : ℕ} {s : ℕ → ι} {A : ℕ → Set Ω}
    (hs : Monotone s) (hr : r ≤ s 0) (ht : s n ≤ t) (hA : ∀ k, MeasurableSet[𝓕 (s k)] (A k)) :
    ∫ ω, ∑ k ∈ range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤
      ∫ ω, X t ω ∂P - ∫ ω, X r ω ∂P := by
  have hint (k : ℕ) : Integrable (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) P :=
    (hX.integrable _).sub (hX.integrable _)
  have hmono {i j : ι} (hij : i ≤ j) : ∫ ω, X i ω ∂P ≤ ∫ ω, X j ω ∂P := by
    simpa using hX.setIntegral_le hij MeasurableSet.univ
  rw [integral_finsetSum _ fun k _ ↦ (hint k).indicator (𝓕.le _ _ (hA k))]
  calc ∑ k ∈ range n, ∫ ω, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P
      ≤ ∑ k ∈ range n, (∫ ω, X (s (k + 1)) ω ∂P - ∫ ω, X (s k) ω ∂P) := by
        gcongr with k
        -- out of `A k`, the mean increment is nonnegative
        have hc := hX.setIntegral_le (hs k.le_succ) (hA k).compl
        have hsplit := integral_add_compl (𝓕.le _ _ (hA k)) (hint k)
        rw [integral_indicator (𝓕.le _ _ (hA k)), ← integral_sub (hX.integrable _)
          (hX.integrable _), ← hsplit, le_add_iff_nonneg_right,
          integral_sub (hX.integrable _).integrableOn (hX.integrable _).integrableOn]
        exact sub_nonneg.2 hc
    _ = ∫ ω, X (s n) ω ∂P - ∫ ω, X (s 0) ω ∂P :=
        sum_range_sub (fun k ↦ ∫ ω, X (s k) ω ∂P) n
    _ ≤ ∫ ω, X t ω ∂P - ∫ ω, X r ω ∂P := sub_le_sub (hmono ht) (hmono hr)

namespace TauCeti

section Pathwise

/-! ### Holding one unit up to, or after, the first passage of a level -/

variable {Ω : Type*}

/-- Holding one unit until the first passage of `f` above `c` gains at least `c - f 0` if there is
such a passage before `N`, and `f N - f 0` otherwise. -/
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
      by_cases hN : ∃ k ≤ N, c < f k ω <;> by_cases hN1 : c < f (N + 1) ω <;>
        simp only [hN, hN1] at ih ⊢ <;> simp at ih ⊢ <;> linarith
  simp only [Set.indicator_apply, Set.mem_ofPred_eq] at key ⊢
  split_ifs at key ⊢ <;> linarith [negPart_nonneg (f N ω), neg_le_negPart (f N ω)]

/-- Holding one unit after the first passage of `f` below `-c` gains at least `c + f N` if there is
such a passage before `N`, and nothing otherwise. -/
private theorem indicator_exists_lt_neg_le_sum (f : ℕ → Ω → ℝ) (c : ℝ) (N : ℕ) (ω : Ω) :
    {ω | ∃ k ≤ N, f k ω < -c}.indicator (fun _ ↦ c) ω ≤
      ∑ k ∈ range N, {ω | ∃ j ≤ k, f j ω < -c}.indicator (fun ω ↦ f (k + 1) ω - f k ω) ω +
        (f N ω)⁻ := by
  classical
  have key : (if ∃ k ≤ N, f k ω < -c then c + f N ω else 0) ≤
      ∑ k ∈ range N, {ω | ∃ j ≤ k, f j ω < -c}.indicator (fun ω ↦ f (k + 1) ω - f k ω) ω := by
    induction N with
    | zero => simp only [nonpos_iff_eq_zero, exists_eq_left, range_zero, sum_empty]; grind
    | succ N ih =>
      have hiff : (∃ k ≤ N + 1, f k ω < -c) ↔ (∃ k ≤ N, f k ω < -c) ∨ f (N + 1) ω < -c := by
        simp [Nat.le_add_one_iff, or_and_right, exists_or]
      rw [sum_range_succ]
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, hiff] at ih ⊢
      by_cases hN : ∃ k ≤ N, f k ω < -c <;> by_cases hN1 : f (N + 1) ω < -c <;>
        simp only [hN, hN1] at ih ⊢ <;> simp at ih ⊢ <;> linarith
  simp only [Set.indicator_apply, Set.mem_ofPred_eq] at key ⊢
  split_ifs at key ⊢ <;> linarith [negPart_nonneg (f N ω), neg_le_negPart (f N ω)]

end Pathwise

variable {ι Ω : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ} {S T : Set ι} {r t : ι} {a b C : ℝ}

omit mΩ in
/-- A finite set of times up to `t` is covered by an increasing sequence which stays in the set
until it reaches `t`. -/
private theorem exists_monotone_grid (F : Finset ι) (hF : ↑F ⊆ Set.Iic t) :
    ∃ (s : ℕ → ι) (N : ℕ), Monotone s ∧ (∀ k, s k ∈ insert t (F : Set ι)) ∧ s N = t ∧
      ∀ x ∈ F, ∃ k < N, s k = x := by
  classical
  have hd : (insert t F).Nonempty := insert_nonempty _ _
  obtain ⟨s, hs, -, hsd, hsurj, -, -⟩ := (insert t F).exists_strictMonoOn_Iic_surj hd
  have hle (k : ℕ) : s k ≤ t := by
    rcases mem_insert.1 (hsd k) with h | h
    · exact h.le
    · exact hF h
  have hex (x : ι) (hx : x ∈ insert t F) : ∃ k ≤ (insert t F).card - 1, s k = x := by
    simpa using hsurj.superset (mem_coe.2 hx)
  obtain ⟨n, hn, hnt⟩ := hex t (mem_insert_self _ _)
  refine ⟨s, (insert t F).card - 1 + 1, hs, fun k ↦ by simpa using hsd k,
    (hle _).antisymm (hnt.symm.le.trans (hs (hn.trans (Nat.le_succ _)))), fun x hx ↦ ?_⟩
  obtain ⟨k, hk, hkx⟩ := hex x (mem_insert_of_mem hx)
  exact ⟨k, Nat.lt_succ_of_le hk, hkx⟩

omit [LinearOrder ι] [IsFiniteMeasure P] in
/-- A bound on the probability of an event depending on a finite set of times, uniform in this set,
extends to countable sets of times. -/
private theorem mul_measure_le_of_forall_finset {G : Set ι → Set Ω} (hG : Monotone G)
    (hS : S.Countable) (hGS : G S = ⋃ F : {F : Finset ι // ↑F ⊆ S}, G F.val) {c K : ℝ≥0∞}
    (h : ∀ F : Finset ι, ↑F ⊆ S → c * P (G F) ≤ K) : c * P (G S) ≤ K := by
  classical
  have hcount : {F : Finset ι | ↑F ⊆ S}.Countable := by
    simpa using (Set.countable_ofPred_finite_subset hS).preimage (coe_injective (α := ι))
  have : Countable {F : Finset ι // ↑F ⊆ S} := hcount.to_subtype
  have hdir : Directed (· ⊆ ·) fun F : {F : Finset ι // ↑F ⊆ S} ↦ G F.val :=
    fun F F' ↦ ⟨⟨F.val ∪ F'.val, by simpa using ⟨F.property, F'.property⟩⟩,
      hG (by simp), hG (by simp)⟩
  rw [hGS, hdir.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun F ↦ h F.val F.property

section BoundedMeanGains

/-! ### Inequalities for a process with bounded mean gains

In this section, `X` is an adapted integrable real process, and `C` bounds the mean gains up to time
`t` of the strategies which hold one unit of `X` or nothing. -/

variable (hX : StronglyAdapted 𝓕 X) (hint : ∀ i, Integrable (X i) P)
  (hC : ∀ (n : ℕ) (s : ℕ → ι) (A : ℕ → Set Ω), Monotone s → s n ≤ t →
    (∀ k, MeasurableSet[𝓕 (s k)] (A k)) →
    ∫ ω, ∑ k ∈ range n, (A k).indicator (fun ω ↦ X (s (k + 1)) ω - X (s k) ω) ω ∂P ≤ C)

omit [IsFiniteMeasure P] in
include hint hC in
/-- If `Z` is at most the gain of a strategy holding one unit of `X` or nothing, plus `g`, then its
mean is at most `C + E[g]`. -/
private theorem integral_le_add_integral_of_le_sum_indicator
    {s : ℕ → ι} (hs : Monotone s) {N : ℕ} (hN : s N ≤ t) {A : ℕ → Set Ω}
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
  exact hC N s A hs hN hA

include hX hint hC

/-- **Upcrossing inequality.** Let `C` bound the mean gains up to time `t` of the strategies holding
one unit of `X` or nothing. Then the mean number of upcrossings of `[a, b]` by `X` along times
`s 0 ≤ s 1 ≤ … ≤ s N ≤ t` is at most `(C + E[(a - X_{s N})⁺]) / (b - a)`. -/
theorem mul_integral_upcrossingsBefore_le
    (hab : a < b) {s : ℕ → ι} (hs : Monotone s) {N : ℕ} (hN : s N ≤ t) :
    (b - a) * ∫ ω, (upcrossingsBefore a b (fun k ↦ X (s k)) N ω : ℝ) ∂P ≤
      C + ∫ ω, (a - X (s N) ω)⁺ ∂P := by
  have hY : StronglyAdapted (𝓕.comp hs) fun k ↦ X (s k) := hX.comp hs
  rw [← integral_const_mul]
  -- the upcrossing strategy holds one unit on the events where it is equal to `1`
  refine integral_le_add_integral_of_le_sum_indicator hint hC hs hN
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

/-- Alternations along a finite set of times. -/
private theorem mul_measure_altSet_finset_le (hab : a < b) (F : Finset ι)
    (hF : ↑F ⊆ Set.Iic t) (m : ℕ) :
    m * P (altSet X F a b m) ≤ ENNReal.ofReal ((C + ∫ ω, (a - X t ω)⁺ ∂P) / (b - a)) := by
  obtain ⟨s, N, hs, -, hlast, hsF⟩ := exists_monotone_grid F hF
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
  have hup := mul_integral_upcrossingsBefore_le hX hint hC hab hs hlast.le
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

/-- **Alternations are rare.** Let `C` bound the mean gains up to time `t` of the strategies holding
one unit of `X` or nothing. Then the measure of the event that `X` alternates `m` times between `a`
and `b` along a countable set `S` of times up to `t` is at most `(C + E[(a - X_t)⁺]) / ((b - a) m)`,
whatever `S`. -/
theorem mul_measure_altSet_le (hab : a < b) (hS : S.Countable) (hSt : S ⊆ Set.Iic t) (m : ℕ) :
    m * P (altSet X S a b m) ≤ ENNReal.ofReal ((C + ∫ ω, (a - X t ω)⁺ ∂P) / (b - a)) :=
  mul_measure_le_of_forall_finset (G := fun S ↦ altSet X S a b m)
    (fun _ _ h ↦ altSet_subset_altSet h) hS altSet_eq_iUnion_finset fun F hF ↦
    mul_measure_altSet_finset_le hX hint hC hab F (hF.trans hSt) m

/-- Almost surely, `X` does not alternate infinitely many times between `a` and `b` along a
countable set of times up to `t`, if the strategies holding one unit of `X` or nothing have bounded
mean gains up to time `t`. -/
theorem measure_infiniteAlt_eq_zero (hab : a < b) (hS : S.Countable) (hSt : S ⊆ Set.Iic t) :
    P (infiniteAlt X S a b) = 0 := by
  by_contra h0
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_mul_gt h0
    (ENNReal.ofReal_ne_top (r := (C + ∫ ω, (a - X t ω)⁺ ∂P) / (b - a)))
  refine (hm.trans_le ?_).false
  exact le_trans (by gcongr; exact fun ω hω ↦ mem_infiniteAlt_iff.1 hω m)
    (mul_measure_altSet_le hX hint hC hab hS hSt m)

/-- The maximal inequality from above, along a sequence of times. -/
private theorem mul_measureReal_exists_lt_le
    {s : ℕ → ι} (hs : Monotone s) {N : ℕ} (hN : s N ≤ t) (c : ℝ) :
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
  exact integral_le_add_integral_of_le_sum_indicator hint hC hs hN hA
    ((integrable_const c).indicator hU) ((hint _).add hneg) fun ω ↦
    (indicator_exists_lt_le_sum (fun k ↦ X (s k)) c N ω).trans_eq (add_assoc _ _ _)

/-- The maximal inequality from below, along a sequence of times. -/
private theorem mul_measureReal_exists_lt_neg_le
    {s : ℕ → ι} (hs : Monotone s) {N : ℕ} (hN : s N ≤ t) (c : ℝ) :
    c * P.real {ω | ∃ k ≤ N, X (s k) ω < -c} ≤ C + ∫ ω, (X (s N) ω)⁻ ∂P := by
  have hA (k : ℕ) : MeasurableSet[𝓕 (s k)] {ω | ∃ j ≤ k, X (s j) ω < -c} := by
    have h : {ω | ∃ j ≤ k, X (s j) ω < -c} = ⋃ j, ⋃ _ : j ≤ k, {ω | X (s j) ω < -c} := by
      ext ω
      simp
    rw [h]
    exact .iUnion fun j ↦ .iUnion fun hj ↦ measurableSet_lt
      ((hX _).mono (𝓕.mono (hs hj))).measurable measurable_const
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ (𝓕.le _ _ (hA N))]
  exact integral_le_add_integral_of_le_sum_indicator hint hC hs hN hA
    ((integrable_const c).indicator (𝓕.le _ _ (hA N))) (hint _).neg_part
    (indicator_exists_lt_neg_le_sum (fun k ↦ X (s k)) c N)

/-- The maximal inequality along a finite set of times. -/
private theorem mul_measure_exists_lt_abs_finset_le
    (ε : ℝ≥0) (F : Finset ι) (hrt : r ≤ t) (hF : ↑F ⊆ Set.Icc r t) :
    ε * P {ω | ∃ s ∈ F, ε < |X s ω|} ≤
      ENNReal.ofReal (2 * C + ∫ ω, X r ω ∂P + 2 * ∫ ω, (X t ω)⁻ ∂P) := by
  classical
  have hFt : ↑(insert r F) ⊆ Set.Iic t := by
    rw [coe_insert]
    exact Set.insert_subset hrt fun x hx ↦ (hF hx).2
  obtain ⟨s, N, hs, hsmem, hlast, hsF⟩ := exists_monotone_grid _ hFt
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
  have hup := mul_measureReal_exists_lt_le hX hint hC hs hlast.le ε
  have hlow := mul_measureReal_exists_lt_neg_le hX hint hC hs hlast.le ε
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

/-- **Maximal inequality.** Let `C` bound the mean gains up to time `t` of the strategies holding
one unit of `X` or nothing. Then, for every countable set `S` of times in `[r, t]`,
`ε P(∃ s ∈ S, ε < |X_s|) ≤ 2 C + E[X_r] + 2 E[(X_t)⁻]`. -/
theorem mul_measure_exists_lt_abs_le
    (ε : ℝ≥0) (hS : S.Countable) (hSt : S ⊆ Set.Icc r t) :
    ε * P {ω | ∃ s ∈ S, ε < |X s ω|} ≤
      ENNReal.ofReal (2 * C + ∫ ω, X r ω ∂P + 2 * ∫ ω, (X t ω)⁻ ∂P) := by
  obtain rfl | ⟨x, hx⟩ := S.eq_empty_or_nonempty
  · simp
  refine mul_measure_le_of_forall_finset (G := fun S ↦ {ω | ∃ s ∈ S, ε < |X s ω|})
    (fun _ _ h _ ⟨s, hs, hω⟩ ↦ ⟨s, h hs, hω⟩) hS ?_ fun F hF ↦
      mul_measure_exists_lt_abs_finset_le hX hint hC ε F ((hSt hx).1.trans (hSt hx).2)
        (hF.trans hSt)
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  exact ⟨fun ⟨s, hs, hω⟩ ↦ ⟨⟨{s}, by simpa using hs⟩, s, by simp, hω⟩,
    fun ⟨F, s, hs, hω⟩ ↦ ⟨s, F.property hs, hω⟩⟩

/-- Almost every path of `X` is bounded along a countable set of times in `[r, t]`, if the
strategies holding one unit of `X` or nothing have bounded mean gains up to time `t`. -/
theorem ae_exists_forall_abs_le
    (hS : S.Countable) (hSt : S ⊆ Set.Icc r t) : ∀ᵐ ω ∂P, ∃ M : ℝ, ∀ s ∈ S, |X s ω| ≤ M := by
  rw [ae_iff]
  by_contra h0
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt h0
    (ENNReal.ofReal_ne_top (r := 2 * C + ∫ ω, X r ω ∂P + 2 * ∫ ω, (X t ω)⁻ ∂P))
  refine (hn.trans_le (le_trans ?_ (mul_measure_exists_lt_abs_le hX hint hC n hS hSt))).false
  rw [ENNReal.coe_natCast]
  gcongr
  intro hω
  push Not at hω
  exact hω n

/-- **Regularity of the paths along a countable set of times.** Let `X` be a real adapted integrable
process such that the strategies holding one unit of `X` or nothing have bounded mean gains up to
time `t`. Along a countable set `T` of times, almost every path of `X` is bounded up to `t` and has
finitely many alternations between any two rational numbers. By
`TauCeti.isRegularityFamily_regularitySet`, it then has a limit along `T` on each side of every
time before `t`. -/
theorem ae_mem_regularitySet [OrderBot ι]
    (hT : T.Countable) : ∀ᵐ ω ∂P, ω ∈ regularitySet T X t := by
  have hTt : (T ∩ Set.Iic t).Countable := hT.mono Set.inter_subset_left
  have halt : ∀ᵐ ω ∂P, ∀ q r : ℚ, q < r → ω ∉ infiniteAlt X (T ∩ Set.Iic t) q r := by
    simp only [ae_all_iff]
    exact fun q r hqr ↦ measure_eq_zero_iff_ae_notMem.1
      (measure_infiniteAlt_eq_zero hX hint hC (Rat.cast_lt.2 hqr) hTt Set.inter_subset_right)
  filter_upwards [halt, ae_exists_forall_abs_le (r := ⊥) hX hint hC hTt
    fun s hs ↦ ⟨bot_le, hs.2⟩] with ω h1 h2 using mem_regularitySet_iff.2 ⟨h1, h2⟩

end BoundedMeanGains

/-- **Regularity of the paths of a submartingale along a countable set of times.** Along a countable
set `T` of times, almost every path of a real submartingale is bounded up to `t` and has finitely
many alternations between any two rational numbers. By `TauCeti.isRegularityFamily_regularitySet`,
it then has a limit along `T` on each side of every time before `t`. -/
theorem _root_.MeasureTheory.Submartingale.ae_mem_regularitySet [OrderBot ι]
    (hX : Submartingale X 𝓕 P) (hT : T.Countable) (t : ι) :
    ∀ᵐ ω ∂P, ω ∈ regularitySet T X t :=
  TauCeti.ae_mem_regularitySet hX.stronglyAdapted hX.integrable
    (fun _ _ _ hs ht hA ↦ hX.integral_sum_indicator_sub_le hs bot_le ht hA) hT

end TauCeti
