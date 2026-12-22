/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import TauCeti.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Martingales with vanishing quadratic variation

If the sums of the squared norms of the increments of a Banach-valued martingale tend to zero in
measure along some grids of an interval, and almost every path is bounded on these grids, then the
martingale has almost surely equal values at the two ends of the interval
(`MeasureTheory.Martingale.ae_eq_of_tendstoInMeasure_sum_norm_sq`). Only integrability is assumed:
no second moment, no deterministic bound, and no condition on the filtration.

The proof reduces to real values and is then quantitative. For a real martingale `X` indexed by
`ℕ`, with sum `Q` of its squared increments up to time `n`,
`MeasureTheory.Martingale.setIntegral_sq_sub_le` bounds the second moment of `X n - X 0` on the
event where the path and its squared increments stay at a bounded level. The bound depends only on
`Q` and on the integrable variable `X n - X 0`, and tends to zero with `Q`. It comes from the
identity `x n ^ 2 = 2 ∑ x i (x (i + 1) - x i) + Q`, with the sum stopped when the path leaves the
bounded level. The stopped sum has bounded predictable heights, hence mean zero. The increment by
which the path leaves the level is not bounded, but its contribution is controlled by the terminal
value through the submartingale property of the norm.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition,
  Chapter IV, §1, where continuous martingales are first reduced to bounded ones by localization.
  The truncated inequality used here replaces this reduction, which needs hitting times.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

/-- One step of `ite_sq_le_truncated_sum`: a point `x` at a level bounded by `c` moves by `Δ`, and
either `Δ` is at most `1 + e`, or the level is still bounded by `c` after the move. -/
private theorem zero_le_truncated_step {x q Δ c e : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (he : 0 ≤ e)
    (hxq : x ^ 2 + q ≤ c ^ 2)
    (h : |Δ| ≤ 1 + e ∨ (x + Δ) ^ 2 + (q + Δ ^ 2) ≤ c ^ 2) :
    0 ≤ x ^ 2 - q + 2 * (x * Δ) + min (q + Δ ^ 2) (c ^ 2 + 2 * c) + 2 * c * e := by
  have hce := mul_nonneg hc he
  rcases le_total (q + Δ ^ 2) (c ^ 2 + 2 * c) with hm | hm
  · rw [min_eq_left hm]
    nlinarith [sq_nonneg (x + Δ)]
  · rw [min_eq_right hm]
    rcases h with h | h
    · have hx : |x| ≤ c := abs_le_of_sq_le_sq (by linarith) hc
      have hmul : |x * Δ| ≤ c * (1 + e) := by
        rw [abs_mul]
        exact mul_le_mul hx h (abs_nonneg _) hc
      nlinarith [sq_nonneg x, neg_abs_le (x * Δ)]
    · nlinarith [sq_nonneg (x + Δ), sq_nonneg x]

/-- The truncated expansion of a square. Let `x 0 = 0` and let `A` be a decreasing sequence of
propositions such that `A i` implies `x i ^ 2 + ∑ j < i, (x (j + 1) - x j) ^ 2 ≤ c ^ 2`. The last
sum has at most one nonzero term: it accounts for an increment larger than `1` at the first index
where `A` fails. -/
private theorem ite_sq_le_truncated_sum {x : ℕ → ℝ} (hx : x 0 = 0) {c : ℝ} (hc : 0 ≤ c)
    {A : ℕ → Prop} [DecidablePred A] (hA : ∀ i, A (i + 1) → A i)
    (hb : ∀ i, A i → x i ^ 2 + ∑ j ∈ range i, (x (j + 1) - x j) ^ 2 ≤ c ^ 2) (n : ℕ) :
    (if A n then x n ^ 2 else 0) ≤
      2 * ∑ i ∈ range n, (if A i then x i else 0) * (x (i + 1) - x i) +
        min (∑ i ∈ range n, (x (i + 1) - x i) ^ 2) (c ^ 2 + 2 * c) +
        2 * c * ∑ i ∈ range n,
          if A i ∧ ¬A (i + 1) ∧ 1 < |x (i + 1) - x i| then |x (i + 1)| + c else 0 := by
  have habs (i : ℕ) (hi : A i) : |x i| ≤ c := abs_le_of_sq_le_sq
    ((le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hb i hi)) hc
  have hE (m : ℕ) : 0 ≤ ∑ i ∈ range m,
      if A i ∧ ¬A (i + 1) ∧ 1 < |x (i + 1) - x i| then |x (i + 1)| + c else 0 :=
    sum_nonneg fun i _ ↦ by split_ifs <;> positivity
  suffices H : ∀ n, (A n → x n ^ 2 =
      2 * ∑ i ∈ range n, (if A i then x i else 0) * (x (i + 1) - x i) +
        ∑ i ∈ range n, (x (i + 1) - x i) ^ 2) ∧
      0 ≤ 2 * ∑ i ∈ range n, (if A i then x i else 0) * (x (i + 1) - x i) +
        min (∑ i ∈ range n, (x (i + 1) - x i) ^ 2) (c ^ 2 + 2 * c) +
        2 * c * ∑ i ∈ range n,
          if A i ∧ ¬A (i + 1) ∧ 1 < |x (i + 1) - x i| then |x (i + 1)| + c else 0 by
    obtain ⟨h₁, h₂⟩ := H n
    split_ifs with hn
    · rw [min_eq_left (by nlinarith [hb n hn, sq_nonneg (x n)]), ← h₁ hn]
      nlinarith [mul_nonneg hc (hE n)]
    · exact h₂
  intro n
  induction n with
  | zero => exact ⟨fun _ ↦ by simp [hx], by simpa using add_nonneg (sq_nonneg c) (by linarith)⟩
  | succ n ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    simp only [sum_range_succ]
    set J := ∑ i ∈ range n, (if A i then x i else 0) * (x (i + 1) - x i)
    set q := ∑ i ∈ range n, (x (i + 1) - x i) ^ 2
    by_cases hn : A n
    · -- Before the exit, the expansion of the square is exact.
      have hsq := ih₁ hn
      have hle := hb n hn
      simp only [hn, ite_true, true_and]
      refine ⟨fun _ ↦ by linarith, ?_⟩
      set e := if ¬A (n + 1) ∧ 1 < |x (n + 1) - x n| then |x (n + 1)| + c else 0 with he
      have hstep := zero_le_truncated_step (x := x n) (Δ := x (n + 1) - x n) (e := e) hc
        (sum_nonneg fun _ _ ↦ sq_nonneg _) (by rw [he]; split_ifs <;> positivity) hle ?_
      · nlinarith [mul_nonneg hc (hE n)]
      · -- The last increment is at most `1 + e` if the process exits at `n + 1`.
        by_cases hA' : A (n + 1)
        · exact .inr (by simpa [sum_range_succ] using hb _ hA')
        · refine .inl ?_
          by_cases h₁ : 1 < |x (n + 1) - x n|
          · rw [he, ite_eq_left ⟨hA', h₁⟩]
            linarith [abs_sub (x (n + 1)) (x n), habs n hn]
          · rw [he, ite_eq_right fun h ↦ h₁ h.2]
            linarith
    · -- After the exit, the truncated sum is constant.
      have hn' : ¬A (n + 1) := fun h ↦ hn (hA n h)
      simp only [hn, hn', ite_false, false_and, zero_mul, add_zero, false_implies, true_and]
      have := min_le_min_right (c ^ 2 + 2 * c) (le_add_of_nonneg_right (a := q)
        (sq_nonneg (x (n + 1) - x n)))
      linarith

namespace MeasureTheory.Martingale

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]

/-- The increments larger than `1` by which a martingale leaves a decreasing sequence of events: the
sum of the values reached is integrable, and controlled by the terminal value. -/
private theorem integrable_exit_and_integral_le {Y : ℕ → Ω → ℝ} {𝒢 : Filtration ℕ mΩ}
    (hY : Martingale Y 𝒢 P) {A : ℕ → Set Ω} (hA : Antitone A) (hAm : ∀ i, MeasurableSet[𝒢 i] (A i))
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) {E : Ω → ℝ}
    (hE : ∀ ω, E ω = ∑ i ∈ range n, {ω | ω ∈ A i ∧ ω ∉ A (i + 1) ∧
      1 < |Y (i + 1) ω - Y i ω|}.indicator (fun ω ↦ |Y (i + 1) ω| + c) ω) :
    Integrable E P ∧ ∫ ω, E ω ∂P ≤
      ∫ ω in {ω | 1 < ∑ i ∈ range n, (Y (i + 1) ω - Y i ω) ^ 2}, (|Y n ω| + c) ∂P := by
  obtain rfl : E = _ := funext hE
  let B (i : ℕ) : Set Ω := {ω | ω ∈ A i ∧ ω ∉ A (i + 1) ∧ 1 < |Y (i + 1) ω - Y i ω|}
  have hYm (i : ℕ) : Measurable (Y i) := ((hY.stronglyMeasurable i).mono (𝒢.le i)).measurable
  have hBm (i : ℕ) : MeasurableSet[𝒢 (i + 1)] (B i) := by
    have hd : Measurable[𝒢 (i + 1)] fun ω ↦ |Y (i + 1) ω - Y i ω| := ((hY.stronglyMeasurable
      (i + 1)).sub ((hY.stronglyMeasurable i).mono (𝒢.mono (Nat.le_succ i)))).norm.measurable
    exact (𝒢.mono (Nat.le_succ i) _ (hAm i)).inter ((hAm (i + 1)).compl.inter
      (@measurableSet_lt _ _ _ _ _ (_) _ _ _ _ _ measurable_const hd))
  have hsub : Submartingale (fun i ω ↦ |Y i ω| + c) 𝒢 P :=
    hY.norm.add (martingale_const 𝒢 P c).submartingale
  have hint (i j : ℕ) : Integrable ((B i).indicator fun ω ↦ |Y j ω| + c) P :=
    (hsub.integrable j).indicator (𝒢.le _ _ (hBm i))
  refine ⟨integrable_finsetSum _ fun i _ ↦ hint i _, ?_⟩
  have hQm : MeasurableSet {ω | 1 < ∑ i ∈ range n, (Y (i + 1) ω - Y i ω) ^ 2} :=
    measurableSet_lt measurable_const
      (Finset.measurable_fun_sum _ fun i _ ↦ ((hYm _).sub (hYm i)).pow_const 2)
  calc
    _ ≤ ∫ ω, ∑ i ∈ range n, (B i).indicator (fun ω ↦ |Y n ω| + c) ω ∂P := by
      rw [integral_finsetSum _ fun i _ ↦ hint i _, integral_finsetSum _ fun i _ ↦ hint i _]
      refine sum_le_sum fun i hi ↦ ?_
      rw [integral_indicator (𝒢.le _ _ (hBm i)), integral_indicator (𝒢.le _ _ (hBm i))]
      exact hsub.setIntegral_le (mem_range.1 hi) (hBm i)
    _ ≤ _ := by
      rw [← integral_indicator hQm]
      refine integral_mono (integrable_finsetSum _ fun i _ ↦ hint i _)
        ((hsub.integrable n).indicator hQm) fun ω ↦ ?_
      by_cases h : ∃ i ∈ range n, ω ∈ B i
      · -- The path leaves the events only once, by an increment whose square is larger than `1`.
        obtain ⟨i, hi, hωi⟩ := h
        rw [sum_eq_single i (fun j _ hji ↦ Set.indicator_of_notMem (fun hωj ↦ ?_) _)
          (fun h ↦ (h hi).elim), Set.indicator_of_mem hωi, Set.indicator_of_mem]
        · refine (one_lt_sq_iff_one_lt_abs _ |>.2 hωi.2.2).trans_le ?_
          exact single_le_sum (f := fun i ↦ (Y (i + 1) ω - Y i ω) ^ 2)
            (fun _ _ ↦ sq_nonneg _) hi
        · exact hji.lt_or_gt.elim (fun h ↦ hωj.2.1 (hA h hωi.1)) fun h ↦ hωi.2.1 (hA h hωj.1)
      · push Not at h
        rw [sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (h i hi) _]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) ω

/-- A martingale transform with bounded heights, each equal to the current value of the martingale
on an event and to zero elsewhere, is integrable with mean zero. -/
private theorem integrable_transform_and_integral_eq_zero {Y : ℕ → Ω → ℝ} {𝒢 : Filtration ℕ mΩ}
    (hY : Martingale Y 𝒢 P) {A : ℕ → Set Ω} (hAm : ∀ i, MeasurableSet[𝒢 i] (A i)) {c : ℝ}
    (hc : 0 ≤ c) (hYb : ∀ i, ∀ ω ∈ A i, |Y i ω| ≤ c) (n : ℕ) {J : Ω → ℝ}
    (hJ : ∀ ω, J ω = ∑ i ∈ range n, (A i).indicator (Y i) ω * (Y (i + 1) ω - Y i ω)) :
    Integrable J P ∧ ∫ ω, J ω ∂P = 0 := by
  obtain rfl : J = _ := funext hJ
  have hm (i : ℕ) : StronglyMeasurable[𝒢 i] ((A i).indicator (Y i)) :=
    (hY.stronglyMeasurable i).indicator (hAm i)
  have hint (i : ℕ) :
      Integrable (fun ω ↦ (A i).indicator (Y i) ω * (Y (i + 1) ω - Y i ω)) P := by
    refine ((hY.integrable _).sub (hY.integrable i)).bdd_mul
      ((hm i).mono (𝒢.le i)).aestronglyMeasurable (c := c) (ae_of_all _ fun ω ↦ ?_)
    by_cases h : ω ∈ A i
    · simpa [h] using hYb i ω h
    · simpa [h] using hc
  refine ⟨integrable_finsetSum _ fun i _ ↦ hint i, ?_⟩
  rw [integral_finsetSum _ fun i _ ↦ hint i]
  exact sum_eq_zero fun i _ ↦
    hY.integral_mul_sub_eq_zero (Nat.le_succ i) (hm i).aestronglyMeasurable

/-- The inequality `MeasureTheory.Martingale.setIntegral_sq_sub_le` for a martingale vanishing at
time `0`. -/
private theorem setIntegral_sq_le_of_eq_zero {Y : ℕ → Ω → ℝ} {𝒢 : Filtration ℕ mΩ}
    (hY : Martingale Y 𝒢 P) (hY₀ : Y 0 = 0) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    ∫ ω in {ω | ∀ i ≤ n, Y i ω ^ 2 + ∑ j ∈ range i, (Y (j + 1) ω - Y j ω) ^ 2 ≤ c ^ 2},
        Y n ω ^ 2 ∂P ≤
      ∫ ω, min (∑ i ∈ range n, (Y (i + 1) ω - Y i ω) ^ 2) (c ^ 2 + 2 * c) ∂P +
        2 * c * ∫ ω in {ω | 1 < ∑ i ∈ range n, (Y (i + 1) ω - Y i ω) ^ 2}, (|Y n ω| + c) ∂P := by
  classical
  let A (i : ℕ) : Set Ω :=
    {ω | ∀ j ≤ i, Y j ω ^ 2 + ∑ l ∈ range j, (Y (l + 1) ω - Y l ω) ^ 2 ≤ c ^ 2}
  have hA : Antitone A := fun i j hij ω hω l hl ↦ hω l (hl.trans hij)
  have hYm {i j : ℕ} (hij : i ≤ j) : Measurable[𝒢 j] (Y i) :=
    ((hY.stronglyMeasurable i).mono (𝒢.mono hij)).measurable
  have hQm {i j : ℕ} (hij : i ≤ j) :
      Measurable[𝒢 j] fun ω ↦ ∑ l ∈ range i, (Y (l + 1) ω - Y l ω) ^ 2 :=
    Finset.measurable_fun_sum _ fun l hl ↦ by
      have hl := (mem_range.1 hl).trans_le hij
      exact ((hYm hl).sub (hYm hl.le)).pow_const 2
  have hAm (i : ℕ) : MeasurableSet[𝒢 i] (A i) := by
    simp only [A, Set.ofPred_forall]
    exact .iInter fun j ↦ .iInter fun hj ↦ @measurableSet_le _ _ _ _ _ (_) _ _ _ _ _
      (((hYm hj).pow_const 2).add (hQm hj)) measurable_const
  have hYb (i : ℕ) (ω : Ω) (hω : ω ∈ A i) : |Y i ω| ≤ c := abs_le_of_sq_le_sq
    ((le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (hω i le_rfl)) hc
  obtain ⟨hJi, hJ⟩ :=
    integrable_transform_and_integral_eq_zero hY hAm hc hYb n fun _ ↦ rfl
  obtain ⟨hEi, hE⟩ := integrable_exit_and_integral_le hY hA hAm hc n fun _ ↦ rfl
  have hQi : Integrable
      (fun ω ↦ min (∑ i ∈ range n, (Y (i + 1) ω - Y i ω) ^ 2) (c ^ 2 + 2 * c)) P := by
    refine .of_bound (((hQm le_rfl).mono (𝒢.le n) le_rfl).min
      measurable_const).aestronglyMeasurable (c ^ 2 + 2 * c) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (le_min (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))]
    exact min_le_right _ _
  rw [← integral_indicator (𝒢.le n _ (hAm n))]
  refine (integral_mono_of_nonneg
    (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω)
    (((hJi.const_mul 2).add hQi).add (hEi.const_mul (2 * c))) (ae_of_all _ fun ω ↦ ?_)).trans ?_
  · simpa only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.add_apply] using
      ite_sq_le_truncated_sum (x := fun i ↦ Y i ω) (congrFun hY₀ ω) hc
        (A := fun i ↦ ω ∈ A i) (fun i h ↦ hA (Nat.le_succ i) h) (fun i h ↦ h i le_rfl) n
  · rw [integral_add' ((hJi.const_mul 2).add hQi) (hEi.const_mul _),
      integral_add' (hJi.const_mul 2) hQi, integral_const_mul, integral_const_mul, hJ, mul_zero,
      zero_add]
    gcongr

/-- Let `X` be a real martingale indexed by `ℕ`, and `Q = ∑ i < n, (X (i + 1) - X i) ^ 2`. On the
event where `(X i - X 0) ^ 2 + ∑ j < i, (X (j + 1) - X j) ^ 2 ≤ c ^ 2` for all `i ≤ n`, the second
moment of `X n - X 0` is at most the integral of `min Q (c ^ 2 + 2 * c)` plus `2 * c` times the
integral of `|X n - X 0| + c` over `{1 < Q}`. For fixed `c` and a fixed integrable `X n - X 0`, this
bound tends to zero when `Q` tends to zero in measure. No square integrability is assumed. -/
theorem setIntegral_sq_sub_le {X : ℕ → Ω → ℝ} {𝒢 : Filtration ℕ mΩ} (hX : Martingale X 𝒢 P)
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    ∫ ω in {ω | ∀ i ≤ n, (X i ω - X 0 ω) ^ 2 + ∑ j ∈ range i, (X (j + 1) ω - X j ω) ^ 2 ≤ c ^ 2},
        (X n ω - X 0 ω) ^ 2 ∂P ≤
      ∫ ω, min (∑ i ∈ range n, (X (i + 1) ω - X i ω) ^ 2) (c ^ 2 + 2 * c) ∂P +
        2 * c * ∫ ω in {ω | 1 < ∑ i ∈ range n, (X (i + 1) ω - X i ω) ^ 2},
          (|X n ω - X 0 ω| + c) ∂P := by
  have h := setIntegral_sq_le_of_eq_zero (hX.sub (martingale_const_fun 𝒢 P
    (hX.stronglyMeasurable 0) (hX.integrable 0))) (sub_self _) hc n
  simpa only [Pi.sub_apply, sub_sub_sub_cancel_right] using h

/-- The bound of `MeasureTheory.Martingale.setIntegral_sq_sub_le` tends to zero. -/
private theorem tendsto_truncated_bound {Q : ℕ → Ω → ℝ} (hQm : ∀ k, AEStronglyMeasurable (Q k) P)
    (hQ₀ : ∀ k ω, 0 ≤ Q k ω) (hQ : ∀ᵐ ω ∂P, Tendsto (Q · ω) atTop (𝓝 0)) {Z : Ω → ℝ}
    (hZ : Integrable Z P) {K : ℝ} (hK : 0 ≤ K) (a : ℝ) :
    Tendsto (fun k ↦ ∫ ω, min (Q k ω) K ∂P + a * ∫ ω in {ω | 1 < Q k ω}, Z ω ∂P) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun k ↦ ∫ ω, min (Q k ω) K ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun k ↦ (hQm k).inf aestronglyMeasurable_const) (integrable_const K)
      (fun k ↦ ae_of_all _ fun ω ↦ ?_) (hQ.mono fun ω hω ↦ ?_)
    · rw [Real.norm_of_nonneg (le_min (hQ₀ k ω) hK)]
      exact min_le_right _ _
    · simpa [hK] using hω.min (tendsto_const_nhds (x := K))
  have h₂ : Tendsto (fun k ↦ ∫ ω in {ω | 1 < Q k ω}, Z ω ∂P) atTop (𝓝 (∫ _, (0 : ℝ) ∂P)) := by
    have hm (k : ℕ) : NullMeasurableSet {ω | 1 < Q k ω} P :=
      nullMeasurableSet_lt aemeasurable_const (hQm k).aemeasurable
    simp only [← integral_indicator₀ (hm _)]
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖Z ω‖)
      (fun k ↦ hZ.aestronglyMeasurable.indicator₀ (hm k)) hZ.norm
      (fun k ↦ ae_of_all _ fun ω ↦ norm_indicator_le_norm_self _ _) (hQ.mono fun ω hω ↦ ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω.eventually_lt_const one_pos] with k hk
    exact (Set.indicator_of_notMem (by simpa using hk.le) _).symm
  simpa using h₁.add (h₂.const_mul a)

/-- If the integrals of a nonnegative function `f` over events `A k`, on which `f` is bounded, are
bounded by a sequence tending to zero, then `f` vanishes almost everywhere on the lower limit of the
events. -/
private theorem ae_liminf_indicator_eq_zero {A : ℕ → Set Ω} (hA : ∀ k, NullMeasurableSet (A k) P)
    {f : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hf₀ : ∀ ω, 0 ≤ f ω) {C : ℝ}
    (hC : ∀ k, ∀ ω ∈ A k, f ω ≤ C) {R : ℕ → ℝ} (hle : ∀ k, ∫ ω in A k, f ω ∂P ≤ R k)
    (hR : Tendsto R atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, liminf (fun k ↦ (A k).indicator (fun ω ↦ ENNReal.ofReal (f ω)) ω) atTop = 0 := by
  have hm (k : ℕ) : AEMeasurable ((A k).indicator fun ω ↦ ENNReal.ofReal (f ω)) P :=
    hf.aemeasurable.ennreal_ofReal.indicator₀ (hA k)
  have hbound (k : ℕ) :
      ∫⁻ ω, (A k).indicator (fun ω ↦ ENNReal.ofReal (f ω)) ω ∂P ≤ ENNReal.ofReal (R k) := by
    have hint : IntegrableOn f (A k) P := by
      refine Integrable.of_bound hf.restrict C
        ((ae_restrict_iff'₀ (hA k)).2 (ae_of_all _ fun ω hω ↦ ?_))
      rw [Real.norm_of_nonneg (hf₀ ω)]
      exact hC k ω hω
    rw [lintegral_indicator₀ (hA k), ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf₀)]
    exact ENNReal.ofReal_le_ofReal (hle k)
  have hlim : Tendsto (fun k ↦ ENNReal.ofReal (R k)) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal hR
  refine (lintegral_eq_zero_iff' (.liminf hm)).1 (le_antisymm ?_ zero_le)
  exact (lintegral_liminf_le' hm).trans
    ((liminf_le_liminf (Eventually.of_forall hbound)).trans_eq hlim.liminf_eq)

variable {ι E : Type*} [Preorder ι] {ℱ : Filtration ι mΩ} {S T : ι} {n : ℕ → ℕ} {u : ℕ → ℕ → ι}

/-- The real case of `MeasureTheory.Martingale.ae_eq_of_tendstoInMeasure_sum_norm_sq`, for sums of
squares which converge almost surely. -/
private theorem ae_eq_of_ae_tendsto_sum_sq {M : ι → Ω → ℝ} (hM : Martingale M ℱ P)
    (hu : ∀ k, Monotone (u k)) (hu₀ : ∀ k, u k 0 = S) (hun : ∀ k, u k (n k) = T)
    (hQ : ∀ᵐ ω ∂P, Tendsto (fun k ↦ ∑ i ∈ range (n k), (M (u k (i + 1)) ω - M (u k i) ω) ^ 2)
      atTop (𝓝 0))
    (hb : ∀ᵐ ω ∂P, ∃ C, ∀ᶠ k in atTop, ∀ i ≤ n k, |M (u k i) ω - M S ω| ≤ C) :
    M T =ᵐ[P] M S := by
  have hMm (t : ι) : AEStronglyMeasurable (M t) P := (hM.integrable t).aestronglyMeasurable
  let W (k i : ℕ) (ω : Ω) : ℝ := (M (u k i) ω - M S ω) ^ 2 +
    ∑ j ∈ range i, (M (u k (j + 1)) ω - M (u k j) ω) ^ 2
  let A (c k : ℕ) : Set Ω := {ω | ∀ i ≤ n k, W k i ω ≤ (c : ℝ) ^ 2}
  have hzero (c : ℕ) : ∀ᵐ ω ∂P, liminf (fun k ↦
      (A c k).indicator (fun ω ↦ ENNReal.ofReal ((M T ω - M S ω) ^ 2)) ω) atTop = 0 := by
    have hAm (k : ℕ) : NullMeasurableSet (A c k) P := by
      simp only [A, Set.ofPred_forall]
      exact .iInter fun i ↦ .iInter fun _ ↦ nullMeasurableSet_le
        ((((hMm _).sub (hMm S)).pow 2).add (Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
          ((hMm _).sub (hMm _)).pow 2)).aemeasurable aemeasurable_const
    refine ae_liminf_indicator_eq_zero hAm (((hMm T).sub (hMm S)).pow 2)
      (fun ω ↦ sq_nonneg _) (C := (c : ℝ) ^ 2) (fun k ω hω ↦ ?_) (fun k ↦ ?_)
      (tendsto_truncated_bound (fun k ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        ((hMm (u k (j + 1))).sub (hMm (u k j))).pow 2)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) hQ
        (((hM.integrable T).sub (hM.integrable S)).norm.add (integrable_const (c : ℝ)))
        (K := (c : ℝ) ^ 2 + 2 * c) (by positivity) (2 * c))
    · have := hω _ le_rfl
      simp only [W, hun] at this
      exact (le_add_of_nonneg_right (sum_nonneg fun _ _ ↦ sq_nonneg _)).trans this
    · have h := (hM.comp (hu k)).setIntegral_sq_sub_le (Nat.cast_nonneg c) (n k)
      simp only [hu₀, hun] at h
      exact h
  filter_upwards [hQ, hb, ae_all_iff.2 hzero] with ω hQω hbω hω
  obtain ⟨C, hC⟩ := hbω
  obtain ⟨c, hc⟩ := exists_nat_ge (|C| + 1)
  have hmem : ∀ᶠ k in atTop, ω ∈ A c k := by
    filter_upwards [hC, hQω.eventually_lt_const one_pos] with k hk hQk i hi
    have h₁ : (M (u k i) ω - M S ω) ^ 2 ≤ |C| ^ 2 := by
      rw [← sq_abs (M _ ω - _)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hk i hi).trans (le_abs_self C)) 2
    have h₂ := (sum_le_sum_of_subset_of_nonneg (range_mono hi) fun j _ _ ↦
      sq_nonneg (M (u k (j + 1)) ω - M (u k j) ω)).trans_lt hQk
    simp only [W]
    nlinarith [abs_nonneg C]
  have h := hω c
  rw [liminf_congr (hmem.mono fun k hk ↦ Set.indicator_of_mem hk _), liminf_const,
    ENNReal.ofReal_eq_zero] at h
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h.antisymm (sq_nonneg _)))

/-- **Martingales with vanishing quadratic variation.** Let `M` be a martingale with values in a
Banach space and let `u k` be monotone grids from `S` to `T`. If the sums of the squared norms of
the increments of `M` along `u k` tend to zero in measure, and almost every path is bounded along
the grids, then `M T = M S` almost surely. The bound may depend on the path. Neither a second
moment nor a condition on the filtration is required. -/
theorem ae_eq_of_tendstoInMeasure_sum_norm_sq [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {M : ι → Ω → E} (hM : Martingale M ℱ P)
    (hu : ∀ k, Monotone (u k)) (hu₀ : ∀ k, u k 0 = S) (hun : ∀ k, u k (n k) = T)
    (hQ : TendstoInMeasure P
      (fun k ω ↦ ∑ i ∈ range (n k), ‖M (u k (i + 1)) ω - M (u k i) ω‖ ^ 2) atTop 0)
    (hb : ∀ᵐ ω ∂P, ∃ C, ∀ᶠ k in atTop, ∀ i ≤ n k, ‖M (u k i) ω - M S ω‖ ≤ C) :
    M T =ᵐ[P] M S := by
  -- Pass to a subsequence along which the sums converge almost surely, then test against
  -- continuous linear forms.
  obtain ⟨φ, hφ, hQφ⟩ := hQ.exists_seq_tendsto_ae
  obtain ⟨t, ht, htM⟩ :=
    ((hM.integrable T).sub (hM.integrable S)).aestronglyMeasurable.isSeparable_ae_range
  have h : M T - M S =ᵐ[P] 0 := by
    refine ae_eq_zero_of_forall_dual_of_isSeparable ℝ ht (fun L ↦ ?_) htM
    have hL := ae_eq_of_ae_tendsto_sum_sq (L.martingale_comp hM) (fun k ↦ hu (φ k))
      (fun k ↦ hu₀ (φ k)) (fun k ↦ hun (φ k)) (hQφ.mono fun ω hω ↦ ?_) (hb.mono fun ω hω ↦ ?_)
    · filter_upwards [hL] with ω hω
      simpa [sub_eq_zero] using hω
    · refine squeeze_zero (fun k ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (fun k ↦ ?_)
        (by simpa using hω.const_mul (‖L‖ ^ 2))
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      rw [← map_sub, ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (L.le_opNorm _) 2
    · obtain ⟨C, hC⟩ := hω
      refine ⟨‖L‖ * C, (hφ.tendsto_atTop.eventually hC).mono fun k hk i hi ↦ ?_⟩
      rw [← map_sub]
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hk i hi) (norm_nonneg L))
  filter_upwards [h] with ω hω using sub_eq_zero.1 hω

end MeasureTheory.Martingale
