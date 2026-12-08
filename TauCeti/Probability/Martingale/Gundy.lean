/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.Process.HittingTime
import TauCeti.MeasureTheory.Function.L1Space.Integrable
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Difference.Series

/-!
# The Gundy decomposition of a Banach-valued martingale

Let `f` be a martingale indexed by `ℕ` with values in a real Banach space, on a filtration whose
levels are σ-finite, and let `a ≥ 0` be a height. The Gundy decomposition writes `f = g + b + h`
as a sum of three martingales for the same filtration such that, at every time `n`,

* the good part is bounded: `‖gₙ‖ ≤ 2a` almost everywhere, and `‖gₙ‖₁ ≤ 3‖fₙ‖₁`;
* the bad part vanishes off a small set: `a · μ {∃ j ≤ n, bⱼ ≠ 0} ≤ 3‖fₙ‖₁`;
* the third part has small variation: `∑_{k < n} ‖hₖ₊₁ - hₖ‖₁ ≤ 4‖fₙ‖₁`.

The initial value is split at the height: `g₀ = 1_{‖f₀‖ < a} f₀`, `b₀ = 1_{‖f₀‖ ≥ a} f₀` and
`h₀ = 0`. A step at which `f` does not move almost everywhere is a step at which none of the
three parts moves, so finitely many nonzero differences of `f` give finitely many nonzero
differences of each part.

This is the main tool for passing from strong or weak `Lᵖ` bounds of martingale transforms to
weak-type `(1, 1)` bounds: the good part is bounded with controlled `L¹` norm, so it is controlled
in every `Lᵖ`; the bad part is controlled by the measure of the set where it is nonzero, and the
third part by its variation.

## Implementation notes

Let `τ` be the first time at which `‖fₙ‖ ≥ a` and let `Jₖ = 1_{τ = k + 1} (fₖ₊₁ - fₖ)` be the
jump of `f` at this crossing. Its conditional norms `aₖ = E[‖Jₖ‖ | ℱₖ]` sum to a predictable
increasing process `Aₙ = ∑_{k < n} aₖ`. Let `σ` be the first time `n` at which `‖fₙ‖ ≥ a` or
`Aₙ₊₁ ≥ a`; it is a stopping time with `σ ≤ τ`. With the predictable indicator `1_{k < σ}`,

* `hₙ = ∑_{k < n} 1_{k < σ} (Jₖ - E[Jₖ | ℱₖ])`,
* `bₙ = 1_{‖f₀‖ ≥ a} f₀ + ∑_{k < n} 1_{σ ≤ k} (fₖ₊₁ - fₖ)`,
* `gₙ = 1_{‖f₀‖ < a} f₀ + ∑_{k < n} 1_{k < σ} (fₖ₊₁ - fₖ - Jₖ + E[Jₖ | ℱₖ])`.

Before `σ` the martingale has not crossed the height, except possibly at the very step `σ`, whose
jump is removed from `g` and compensated. Hence the terms of `g` other than the compensators
contribute a vector of norm at most `min(a, ‖f_{σ ∧ n}‖)`, and the compensators contribute at most
`A_{σ ∧ n} ≤ a`. The
crossing jumps satisfy `‖Jₖ‖ ≤ 2 · 1_{τ = k + 1} ‖fₖ₊₁‖`, so Jensen's inequality on the disjoint
crossing events bounds their total `L¹` norm by `2‖fₙ‖₁`. The same events give Doob's estimate
`a · μ {τ ≤ n} ≤ ‖fₙ‖₁`, and Markov's inequality for `Aₙ` gives `a · μ {Aₙ ≥ a} ≤ 2‖fₙ‖₁`.

## Main result

* `MeasureTheory.Martingale.exists_gundy_decomposition`: the Gundy decomposition of a Banach-valued
  martingale on a σ-finite filtration indexed by `ℕ`.

## References

* R. F. Gundy, *A decomposition for `L¹`-bounded martingales*, Ann. Math. Statist. 39 (1968),
  134–138, Theorem 3.1.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*, Springer,
  2016, Theorem 3.4.1.
* M. Kemppainen, *On the Rademacher maximal function*, Studia Math. 203 (2011), 1–31,
  Theorem 6.2.
-/

public section

noncomputable section

open Filter Finset Set
open scoped ENNReal NNReal

namespace MeasureTheory.Martingale

variable {Ω E : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {ℱ : Filtration ℕ m}
  [NormedAddCommGroup E] {f : ℕ → Ω → E} {a : ℝ≥0}

/-! ### The crossing jumps and the stopping time -/

section Crossing

variable (μ ℱ f a)

/-- The event that `f` reaches the height `a` for the first time at time `j`. -/
private def crossingSet (j : ℕ) : Set Ω :=
  {ω | (a : ℝ) ≤ ‖f j ω‖ ∧ ∀ i < j, ‖f i ω‖ < a}

/-- The jump of `f` from time `k` to `k + 1` when `k + 1` is the first crossing time. -/
private def crossingJump (k : ℕ) : Ω → E :=
  (crossingSet f a (k + 1)).indicator (f (k + 1) - f k)

/-- The predictable sum of the conditional norms of the crossing jumps before time `n`. -/
private def compensator (n : ℕ) : Ω → ℝ :=
  fun ω ↦ ∑ k ∈ range n, μ[fun x ↦ ‖crossingJump f a k x‖ | ℱ k] ω

/-- The first time `n` at which `‖f n‖ ≥ a` or the compensator at time `n + 1` is at least `a`. -/
private def stopTime : Ω → WithTop ℕ :=
  hittingAfter (fun k ω ↦ max ‖f k ω‖ (compensator μ ℱ f a (k + 1) ω)) (Ici (a : ℝ)) 0

/-- The predictable event `{k < σ}`. -/
private def runSet (k : ℕ) : Set Ω :=
  {ω | (k : WithTop ℕ) < stopTime μ ℱ f a ω}

/-- The martingale `f` stopped at `σ ∧ n`, written as a sum of differences. -/
private def stoppedPart (n : ℕ) : Ω → E :=
  fun ω ↦ f 0 ω + ∑ k ∈ range n, (runSet μ ℱ f a k).indicator (f (k + 1) - f k) ω

/-- The good part without its compensators. -/
private def goodMain (n : ℕ) : Ω → E :=
  fun ω ↦ {x | ‖f 0 x‖ < a}.indicator (f 0) ω +
    ∑ k ∈ range n, (runSet μ ℱ f a k).indicator (f (k + 1) - f k - crossingJump f a k) ω

end Crossing

private theorem measurableSet_crossingSet (hf : StronglyAdapted ℱ f) (j : ℕ) :
    MeasurableSet[ℱ j] (crossingSet f a j) := by
  simp only [crossingSet, ofPred_and, ofPred_forall]
  exact ((hf j).norm.measurable measurableSet_Ici).inter <| MeasurableSet.iInter fun i ↦
    MeasurableSet.iInter fun hi ↦ ((hf i).mono (ℱ.mono hi.le)).norm.measurable measurableSet_Iio

private theorem mem_crossingSet {j : ℕ} {ω : Ω} :
    ω ∈ crossingSet f a j ↔ (a : ℝ) ≤ ‖f j ω‖ ∧ ∀ i < j, ‖f i ω‖ < a :=
  Iff.rfl

private theorem pairwise_disjoint_crossingSet :
    Pairwise (Function.onFun Disjoint (crossingSet f a)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun ω hi hj ↦ ?_
  rcases hij.lt_or_gt with h | h
  · exact (hj.2 i h).not_ge hi.1
  · exact (hi.2 j h).not_ge hj.1

/-- A point at which `‖f i‖ ≥ a` lies in a first-crossing event at some time `j ≤ i`. -/
private theorem exists_mem_crossingSet {ω : Ω} {i : ℕ} (h : (a : ℝ) ≤ ‖f i ω‖) :
    ∃ j ≤ i, ω ∈ crossingSet f a j := by
  classical
  have hex : ∃ j, (a : ℝ) ≤ ‖f j ω‖ := ⟨i, h⟩
  exact ⟨Nat.find hex, Nat.find_min' hex h, Nat.find_spec hex,
    fun i' hi' ↦ not_le.1 (Nat.find_min hex hi')⟩

private theorem stronglyMeasurable_crossingJump (hf : StronglyAdapted ℱ f) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (crossingJump f a k) :=
  ((hf (k + 1)).sub ((hf k).mono (ℱ.mono k.le_succ))).indicator
    (measurableSet_crossingSet hf (k + 1))

private theorem stronglyMeasurable_compensator (k : ℕ) :
    StronglyMeasurable[ℱ k] (compensator μ ℱ f a (k + 1)) :=
  Finset.stronglyMeasurable_fun_sum _ fun _ hj ↦
    stronglyMeasurable_condExp.mono (ℱ.mono (Nat.lt_succ_iff.1 (mem_range.1 hj)))

private theorem isStoppingTime_stopTime (hf : StronglyAdapted ℱ f) :
    IsStoppingTime ℱ (stopTime μ ℱ f a) :=
  Adapted.isStoppingTime_hittingAfter
    (fun k ↦ (hf k).norm.measurable.max (stronglyMeasurable_compensator k).measurable)
    measurableSet_Ici

private theorem mem_runSet_iff {k : ℕ} {ω : Ω} :
    ω ∈ runSet μ ℱ f a k ↔ ∀ j ≤ k, ‖f j ω‖ < a ∧ compensator μ ℱ f a (j + 1) ω < a := by
  rw [runSet, mem_ofPred_eq, ← not_le, stopTime]
  refine (not_congr hittingAfter_le_iff).trans ?_
  simp only [Set.mem_Icc, Set.mem_Ici, zero_le, true_and, not_exists, not_and, not_le,
    max_lt_iff, Nat.cast_id]

private theorem measurableSet_runSet (hf : StronglyAdapted ℱ f) (k : ℕ) :
    MeasurableSet[ℱ k] (runSet μ ℱ f a k) :=
  (isStoppingTime_stopTime hf).measurableSet_gt k

private theorem runSet_anti {k l : ℕ} (hkl : k ≤ l) : runSet μ ℱ f a l ⊆ runSet μ ℱ f a k :=
  fun _ hω ↦ mem_runSet_iff.2 fun j hj ↦ mem_runSet_iff.1 hω j (hj.trans hkl)

/-- Up to time `n`, the part of the good process without compensators has norm at most `a` and at
most that of the stopped martingale. While `σ` has not occurred it agrees with `f`, unless the
height has just been crossed. -/
private theorem goodMain_spec (n : ℕ) (ω : Ω) :
    (‖goodMain μ ℱ f a n ω‖ ≤ ‖stoppedPart μ ℱ f a n ω‖ ∧ ‖goodMain μ ℱ f a n ω‖ ≤ a) ∧
      ((∀ k < n, ω ∈ runSet μ ℱ f a k) → stoppedPart μ ℱ f a n ω = f n ω ∧
        ((∀ j ≤ n, ‖f j ω‖ < a) → goodMain μ ℱ f a n ω = f n ω)) := by
  induction n with
  | zero =>
    by_cases h : ‖f 0 ω‖ < a
    · simp [goodMain, stoppedPart, h, h.le]
    · simp [goodMain, stoppedPart, h]
  | succ n ih =>
    have hG : goodMain μ ℱ f a (n + 1) ω = goodMain μ ℱ f a n ω +
        (runSet μ ℱ f a n).indicator (f (n + 1) - f n - crossingJump f a n) ω := by
      simp only [goodMain, sum_range_succ, add_assoc]
    have hZ : stoppedPart μ ℱ f a (n + 1) ω = stoppedPart μ ℱ f a n ω +
        (runSet μ ℱ f a n).indicator (f (n + 1) - f n) ω := by
      simp only [stoppedPart, sum_range_succ, add_assoc]
    by_cases hω : ω ∈ runSet μ ℱ f a n
    swap
    · rw [hG, hZ, Set.indicator_of_notMem hω, Set.indicator_of_notMem hω, add_zero, add_zero]
      exact ⟨ih.1, fun h ↦ absurd (h n n.lt_succ_self) hω⟩
    have hlt (j : ℕ) (hj : j ≤ n) : ‖f j ω‖ < a := (mem_runSet_iff.1 hω j hj).1
    obtain ⟨hZn, hGn⟩ := ih.2 fun k hk ↦ runSet_anti hk.le hω
    have hstep : f n ω + (f (n + 1) - f n) ω = f (n + 1) ω := by
      rw [Pi.sub_apply, add_sub_cancel]
    rw [hG, hZ, Set.indicator_of_mem hω, Set.indicator_of_mem hω, hGn hlt, hZn, hstep,
      Pi.sub_apply _ (crossingJump f a n), ← add_sub_assoc, hstep]
    by_cases hcross : (a : ℝ) ≤ ‖f (n + 1) ω‖
    · -- The height is crossed at `n + 1`: the good part keeps the value at time `n`.
      have hJ : crossingJump f a n ω = f (n + 1) ω - f n ω :=
        Set.indicator_of_mem (mem_crossingSet.2 ⟨hcross, fun i hi ↦ hlt i (Nat.lt_succ_iff.1 hi)⟩)
          (f (n + 1) - f n)
      rw [hJ, sub_sub_cancel]
      exact ⟨⟨(hlt n le_rfl).le.trans hcross, (hlt n le_rfl).le⟩, fun _ ↦
        ⟨rfl, fun h ↦ absurd (h (n + 1) le_rfl) (not_lt.2 hcross)⟩⟩
    · have hJ : crossingJump f a n ω = 0 :=
        Set.indicator_of_notMem (fun h ↦ hcross (mem_crossingSet.1 h).1) (f (n + 1) - f n)
      rw [hJ, sub_zero]
      exact ⟨⟨le_rfl, (not_le.1 hcross).le⟩, fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩

/-- The stopped part is the value of `f` at the bounded stopping time `σ ∧ n`. -/
private theorem stoppedPart_eq_stoppedValue (n : ℕ) :
    stoppedPart μ ℱ f a n = stoppedValue f fun ω ↦ min (stopTime μ ℱ f a ω) n := by
  have h := stoppedValue_sub_eq_sum' (u := f) (τ := fun _ ↦ ((0 : ℕ) : WithTop ℕ))
    (π := fun ω ↦ min (stopTime μ ℱ f a ω) n) (fun ω ↦ by simp) (N := n)
    fun ω ↦ min_le_right _ _
  have h0 : (stoppedValue f fun _ ↦ ((0 : ℕ) : WithTop ℕ)) = f 0 := by
    ext ω
    simp [stoppedValue]
  rw [h0] at h
  ext ω
  have hω : stoppedValue f (fun ω ↦ min (stopTime μ ℱ f a ω) n) ω - f 0 ω =
      (∑ i ∈ range (n + 1), {ω | ((0 : ℕ) : WithTop ℕ) ≤ i ∧ (i : WithTop ℕ) <
        min (stopTime μ ℱ f a ω) n}.indicator (f (i + 1) - f i)) ω :=
    congr_fun h ω
  rw [stoppedPart, sub_eq_iff_eq_add'.1 hω, Finset.sum_apply, sum_range_succ,
    Set.indicator_of_notMem (by simp), add_zero]
  congr 1
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : (i : WithTop ℕ) < n := WithTop.coe_lt_coe.2 (mem_range.1 hi)
  simp [runSet, hi']

/-- The compensators collected before `σ ∧ n` sum to at most `a`. -/
private theorem sum_indicator_condExp_le (n : ℕ) (ω : Ω) :
    ∑ k ∈ range n, (runSet μ ℱ f a k).indicator (μ[fun x ↦ ‖crossingJump f a k x‖ | ℱ k]) ω ≤
        a ∧
      ((∀ k < n, ω ∈ runSet μ ℱ f a k) →
        ∑ k ∈ range n, (runSet μ ℱ f a k).indicator
          (μ[fun x ↦ ‖crossingJump f a k x‖ | ℱ k]) ω = compensator μ ℱ f a n ω) := by
  induction n with
  | zero => simp [compensator]
  | succ n ih =>
    rw [sum_range_succ]
    by_cases hω : ω ∈ runSet μ ℱ f a n
    · rw [Set.indicator_of_mem hω, ih.2 fun k hk ↦ runSet_anti hk.le hω]
      have h : compensator μ ℱ f a n ω + μ[fun x ↦ ‖crossingJump f a n x‖ | ℱ n] ω =
          compensator μ ℱ f a (n + 1) ω := by
        simp only [compensator, sum_range_succ]
      rw [h]
      exact ⟨(mem_runSet_iff.1 hω n le_rfl).2.le, fun _ ↦ rfl⟩
    · rw [Set.indicator_of_notMem hω, add_zero]
      exact ⟨ih.1, fun h ↦ absurd (h n n.lt_succ_self) hω⟩

/-- The conditional norms of the crossing jumps are almost everywhere nonnegative. -/
private theorem ae_condExp_norm_crossingJump_nonneg :
    ∀ᵐ ω ∂μ, ∀ k, 0 ≤ μ[fun x ↦ ‖crossingJump f a k x‖ | ℱ k] ω :=
  ae_all_iff.2 fun _ ↦ condExp_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)

variable [NormedSpace ℝ E] [CompleteSpace E]

section Steps

variable (μ ℱ f a)

/-- The difference of the good part at time `k + 1`. -/
private def goodStep (k : ℕ) : Ω → E :=
  (runSet μ ℱ f a k).indicator
    (f (k + 1) - f k - crossingJump f a k + μ[crossingJump f a k | ℱ k])

/-- The difference of the bad part at time `k + 1`. -/
private def badStep (k : ℕ) : Ω → E :=
  (runSet μ ℱ f a k)ᶜ.indicator (f (k + 1) - f k)

/-- The difference of the compensated-jump part at time `k + 1`. -/
private def jumpStep (k : ℕ) : Ω → E :=
  (runSet μ ℱ f a k).indicator (crossingJump f a k - μ[crossingJump f a k | ℱ k])

/-- The good part: bounded by `2a`. -/
private def goodPart (n : ℕ) : Ω → E :=
  fun ω ↦ {x | ‖f 0 x‖ < a}.indicator (f 0) ω + ∑ k ∈ range n, goodStep μ ℱ f a k ω

/-- The bad part: zero off a set of small measure. -/
private def badPart (n : ℕ) : Ω → E :=
  fun ω ↦ {x | (a : ℝ) ≤ ‖f 0 x‖}.indicator (f 0) ω + ∑ k ∈ range n, badStep μ ℱ f a k ω

/-- The compensated-jump part: of small variation. -/
private def jumpPart (n : ℕ) : Ω → E :=
  fun ω ↦ ∑ k ∈ range n, jumpStep μ ℱ f a k ω

/-- The compensators of the good part. -/
private def goodComp (n : ℕ) : Ω → E :=
  fun ω ↦ ∑ k ∈ range n, (runSet μ ℱ f a k).indicator (μ[crossingJump f a k | ℱ k]) ω

end Steps

/-! ### The three parts are martingales -/

private theorem integrable_crossingJump (hf : Martingale f ℱ μ) (k : ℕ) :
    Integrable (crossingJump f a k) μ :=
  ((hf.integrable (k + 1)).sub (hf.integrable k)).indicator
    (ℱ.le (k + 1) _ (measurableSet_crossingSet hf.stronglyAdapted (k + 1)))

private theorem condExp_jumpStep (hf : Martingale f ℱ μ) [SigmaFiniteFiltration μ ℱ] (k : ℕ) :
    μ[jumpStep μ ℱ f a k | ℱ k] =ᵐ[μ] 0 := by
  have hJ := integrable_crossingJump (a := a) hf k
  have h : μ[crossingJump f a k - μ[crossingJump f a k | ℱ k] | ℱ k] =ᵐ[μ] 0 := by
    refine (condExp_sub hJ integrable_condExp _).trans ?_
    rw [condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp integrable_condExp]
    simp
  filter_upwards [condExp_indicator
    (hJ.sub (integrable_condExp (m := ℱ k) (f := crossingJump f a k)))
    (measurableSet_runSet (μ := μ) (a := a) hf.stronglyAdapted k), h] with ω h₁ h₂
  simp [jumpStep, h₁, h₂]

omit [CompleteSpace E] in
private theorem goodStep_eq (k : ℕ) :
    goodStep μ ℱ f a k =
      (runSet μ ℱ f a k).indicator (f (k + 1) - f k) - jumpStep μ ℱ f a k := by
  ext ω
  by_cases hω : ω ∈ runSet μ ℱ f a k <;> simp [goodStep, jumpStep, hω, sub_add]

private theorem integrable_jumpStep (hf : Martingale f ℱ μ) (k : ℕ) :
    Integrable (jumpStep μ ℱ f a k) μ :=
  ((integrable_crossingJump hf k).sub integrable_condExp).indicator
    (ℱ.le k _ (measurableSet_runSet hf.stronglyAdapted k))

omit [CompleteSpace E] in
private theorem stronglyMeasurable_jumpStep (hf : Martingale f ℱ μ) (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (jumpStep μ ℱ f a k) :=
  ((stronglyMeasurable_crossingJump hf.stronglyAdapted k).sub
    (stronglyMeasurable_condExp.mono (ℱ.mono k.le_succ))).indicator
    (ℱ.mono k.le_succ _ (measurableSet_runSet hf.stronglyAdapted k))

private theorem martingale_jumpPart (hf : Martingale f ℱ μ) [SigmaFiniteFiltration μ ℱ] :
    Martingale (jumpPart μ ℱ f a) ℱ μ :=
  TauCeti.MeasureTheory.martingale_sum_range (stronglyMeasurable_jumpStep hf)
    (integrable_jumpStep hf) (condExp_jumpStep hf)

private theorem martingale_badPart (hf : Martingale f ℱ μ) [SigmaFiniteFiltration μ ℱ] :
    Martingale (badPart μ ℱ f a) ℱ μ := by
  have hS := (hf.stronglyAdapted 0).norm.measurable (measurableSet_Ici (a := (a : ℝ)))
  refine (martingale_const_fun ℱ μ ((hf.stronglyAdapted 0).indicator hS)
    ((hf.integrable 0).indicator (ℱ.le 0 _ hS))).add
    (TauCeti.MeasureTheory.martingale_sum_range (fun k ↦ ?_) (fun k ↦ ?_) fun k ↦
      (hf.condExp_indicator_sub k.le_succ (measurableSet_runSet hf.stronglyAdapted k).compl
        k).trans (.of_eq (by simp)))
  · exact ((hf.stronglyAdapted (k + 1)).sub
      ((hf.stronglyAdapted k).mono (ℱ.mono k.le_succ))).indicator
      (ℱ.mono k.le_succ _ (measurableSet_runSet hf.stronglyAdapted k).compl)
  · exact ((hf.integrable _).sub (hf.integrable _)).indicator
      (ℱ.le k _ (measurableSet_runSet hf.stronglyAdapted k).compl)

private theorem martingale_goodPart (hf : Martingale f ℱ μ) [SigmaFiniteFiltration μ ℱ] :
    Martingale (goodPart μ ℱ f a) ℱ μ := by
  have hS := (hf.stronglyAdapted 0).norm.measurable (measurableSet_Iio (a := (a : ℝ)))
  have hR (k : ℕ) := measurableSet_runSet (μ := μ) (a := a) hf.stronglyAdapted k
  refine (martingale_const_fun ℱ μ ((hf.stronglyAdapted 0).indicator hS)
    ((hf.integrable 0).indicator (ℱ.le 0 _ hS))).add
    (TauCeti.MeasureTheory.martingale_sum_range (fun k ↦ ?_) (fun k ↦ ?_) fun k ↦ ?_)
  · rw [goodStep_eq]
    exact (((hf.stronglyAdapted (k + 1)).sub
      ((hf.stronglyAdapted k).mono (ℱ.mono k.le_succ))).indicator
      (ℱ.mono k.le_succ _ (hR k))).sub (stronglyMeasurable_jumpStep hf k)
  · rw [goodStep_eq]
    exact (((hf.integrable _).sub (hf.integrable _)).indicator (ℱ.le k _ (hR k))).sub
      (integrable_jumpStep hf k)
  · rw [goodStep_eq]
    refine (condExp_sub (((hf.integrable _).sub (hf.integrable _)).indicator (ℱ.le k _ (hR k)))
      (integrable_jumpStep hf k) _).trans ?_
    filter_upwards [hf.condExp_indicator_sub k.le_succ (hR k) k,
      condExp_jumpStep (a := a) hf k]
      with ω h₁ h₂
    simp [h₁, h₂]

/-! ### The decomposition -/

omit [CompleteSpace E] in
private theorem eq_goodPart_add_badPart_add_jumpPart (n : ℕ) :
    f n = goodPart μ ℱ f a n + badPart μ ℱ f a n + jumpPart μ ℱ f a n := by
  ext ω
  have hstep (k : ℕ) : goodStep μ ℱ f a k ω + badStep μ ℱ f a k ω + jumpStep μ ℱ f a k ω =
      f (k + 1) ω - f k ω := by
    by_cases hω : ω ∈ runSet μ ℱ f a k <;> simp [goodStep, badStep, jumpStep, hω]
  have h0 : {x | ‖f 0 x‖ < a}.indicator (f 0) ω + {x | (a : ℝ) ≤ ‖f 0 x‖}.indicator (f 0) ω =
      f 0 ω := by
    by_cases h : ‖f 0 ω‖ < a
    · simp [h, not_le.2 h]
    · simp [h, not_lt.1 h]
  have hsum := Finset.sum_range_sub (fun k ↦ f k ω) n
  simp only [Pi.add_apply, goodPart, badPart, jumpPart]
  rw [sub_eq_iff_eq_add'.1 hsum.symm, ← h0, ← sum_congr rfl fun k _ ↦ hstep k,
    sum_add_distrib, sum_add_distrib]
  abel

omit [CompleteSpace E] in
private theorem goodPart_eq (n : ℕ) :
    goodPart μ ℱ f a n = goodMain μ ℱ f a n + goodComp μ ℱ f a n := by
  ext ω
  simp only [Pi.add_apply, goodPart, goodMain, goodComp, add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  by_cases hω : ω ∈ runSet μ ℱ f a k <;> simp [goodStep, hω]

/-- A step at which `f` does not move almost everywhere is a step at which none of the three
parts moves. -/
private theorem steps_ae_eq_zero {k : ℕ} (hk : f (k + 1) =ᵐ[μ] f k) :
    goodStep μ ℱ f a k =ᵐ[μ] 0 ∧ badStep μ ℱ f a k =ᵐ[μ] 0 ∧ jumpStep μ ℱ f a k =ᵐ[μ] 0 := by
  have hJ : crossingJump f a k =ᵐ[μ] 0 := by
    filter_upwards [hk] with ω hω
    simp [crossingJump, hω]
  have hE : μ[crossingJump f a k | ℱ k] =ᵐ[μ] 0 :=
    (condExp_congr_ae hJ).trans (by rw [condExp_zero])
  refine ⟨?_, ?_, ?_⟩ <;> filter_upwards [hk, hJ, hE] with ω h₁ h₂ h₃ <;>
    simp [goodStep, badStep, jumpStep, h₁, h₂, h₃]

/-! ### Bounds -/

/-- The good part is bounded by `2a`. -/
private theorem ae_norm_goodPart_le (n : ℕ) : ∀ᵐ ω ∂μ, ‖goodPart μ ℱ f a n ω‖ ≤ 2 * a := by
  filter_upwards [ae_all_iff.2 fun k ↦ norm_condExp_le (μ := μ) (m := ℱ k) (crossingJump f a k)]
    with ω hω
  have hcomp : ‖goodComp μ ℱ f a n ω‖ ≤ a := by
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ ↦ ?_).trans
      (sum_indicator_condExp_le (μ := μ) (ℱ := ℱ) (f := f) (a := a) n ω).1)
    by_cases h : ω ∈ runSet μ ℱ f a k <;> simp [h, hω k]
  rw [goodPart_eq, Pi.add_apply, two_mul]
  exact (norm_add_le _ _).trans
    (add_le_add (goodMain_spec (μ := μ) (ℱ := ℱ) (f := f) (a := a) n ω).1.2 hcomp)

/-- Stopping a martingale does not increase its `L¹` norm. -/
private theorem integral_norm_stoppedPart_le (hf : Martingale f ℱ μ) [SigmaFiniteFiltration μ ℱ]
    (n : ℕ) : ∫ ω, ‖stoppedPart μ ℱ f a n ω‖ ∂μ ≤ ∫ ω, ‖f n ω‖ ∂μ := by
  have key := hf.norm.expected_stoppedValue_mono
    ((isStoppingTime_stopTime (μ := μ) (a := a) hf.stronglyAdapted).min_const n)
    (isStoppingTime_const ℱ n) (fun ω ↦ min_le_right _ _) (N := n) fun _ ↦ le_rfl
  rw [stoppedValue_const, stoppedValue_norm] at key
  rwa [stoppedPart_eq_stoppedValue]

/-- Jensen's inequality on the disjoint first-crossing events up to time `n`. -/
private theorem sum_setIntegral_crossingSet_le (hf : Martingale f ℱ μ)
    [SigmaFiniteFiltration μ ℱ] (n : ℕ) :
    ∑ j ∈ range (n + 1), ∫ ω in crossingSet f a j, ‖f j ω‖ ∂μ ≤ ∫ ω, ‖f n ω‖ ∂μ := by
  have hS (j : ℕ) := measurableSet_crossingSet (a := a) hf.stronglyAdapted j
  calc ∑ j ∈ range (n + 1), ∫ ω in crossingSet f a j, ‖f j ω‖ ∂μ
      ≤ ∑ j ∈ range (n + 1), ∫ ω in crossingSet f a j, ‖f n ω‖ ∂μ :=
        sum_le_sum fun j hj ↦ hf.norm.setIntegral_le (Nat.lt_succ_iff.1 (mem_range.1 hj)) (hS j)
    _ = ∫ ω in ⋃ j ∈ range (n + 1), crossingSet f a j, ‖f n ω‖ ∂μ :=
        (integral_biUnion_finset _ (fun j _ ↦ ℱ.le j _ (hS j))
          (fun _ _ _ _ hij ↦ pairwise_disjoint_crossingSet hij)
          fun _ _ ↦ (hf.integrable n).norm.integrableOn).symm
    _ ≤ ∫ ω, ‖f n ω‖ ∂μ :=
        setIntegral_le_integral (hf.integrable n).norm (ae_of_all _ fun _ ↦ norm_nonneg _)

private theorem integral_norm_crossingJump_le (hf : Martingale f ℱ μ) (k : ℕ) :
    ∫ ω, ‖crossingJump f a k ω‖ ∂μ ≤ 2 * ∫ ω in crossingSet f a (k + 1), ‖f (k + 1) ω‖ ∂μ := by
  have hS := ℱ.le (k + 1) _ (measurableSet_crossingSet (a := a) hf.stronglyAdapted (k + 1))
  simp_rw [crossingJump, norm_indicator_eq_indicator_norm]
  rw [integral_indicator hS, ← integral_const_mul]
  refine setIntegral_mono_on ((hf.integrable _).sub (hf.integrable _)).norm.integrableOn
    ((hf.integrable _).norm.const_mul 2).integrableOn hS fun ω hω ↦ ?_
  have h₁ := hω.1
  have h₂ := hω.2 k k.lt_succ_self
  calc ‖(f (k + 1) - f k) ω‖ ≤ ‖f (k + 1) ω‖ + ‖f k ω‖ := norm_sub_le _ _
    _ ≤ 2 * ‖f (k + 1) ω‖ := by linarith

/-- The crossing jumps up to time `n` have total `L¹` norm at most `2‖fₙ‖₁`. -/
private theorem sum_integral_norm_crossingJump_le (hf : Martingale f ℱ μ)
    [SigmaFiniteFiltration μ ℱ] (n : ℕ) :
    ∑ k ∈ range n, ∫ ω, ‖crossingJump f a k ω‖ ∂μ ≤ 2 * ∫ ω, ‖f n ω‖ ∂μ := by
  calc ∑ k ∈ range n, ∫ ω, ‖crossingJump f a k ω‖ ∂μ
      ≤ ∑ k ∈ range n, 2 * ∫ ω in crossingSet f a (k + 1), ‖f (k + 1) ω‖ ∂μ :=
        sum_le_sum fun k _ ↦ integral_norm_crossingJump_le hf k
    _ ≤ 2 * ∑ j ∈ range (n + 1), ∫ ω in crossingSet f a j, ‖f j ω‖ ∂μ := by
        rw [← mul_sum, sum_range_succ' _ n]
        exact mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (integral_nonneg fun _ ↦ norm_nonneg _)) zero_le_two
    _ ≤ 2 * ∫ ω, ‖f n ω‖ ∂μ :=
        mul_le_mul_of_nonneg_left (sum_setIntegral_crossingSet_le hf n) zero_le_two

/-- Doob's estimate on the first-crossing events: `a · μ {τ ≤ n} ≤ ‖fₙ‖₁`. -/
private theorem mul_measure_biUnion_crossingSet_le (hf : Martingale f ℱ μ)
    [SigmaFiniteFiltration μ ℱ] (n : ℕ) :
    (a : ℝ≥0∞) * μ (⋃ j ∈ range (n + 1), crossingSet f a j) ≤
      ENNReal.ofReal (∫ ω, ‖f n ω‖ ∂μ) := by
  calc (a : ℝ≥0∞) * μ (⋃ j ∈ range (n + 1), crossingSet f a j)
      ≤ ∑ j ∈ range (n + 1), (a : ℝ≥0∞) * μ (crossingSet f a j) := by
        rw [← mul_sum]
        gcongr
        exact measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ range (n + 1), ENNReal.ofReal (∫ ω in crossingSet f a j, ‖f j ω‖ ∂μ) := by
        refine sum_le_sum fun j _ ↦ ?_
        rw [ofReal_integral_norm_eq_lintegral_eNorm (hf.integrable j).integrableOn,
          ← setLIntegral_const]
        refine setLIntegral_mono'
          (ℱ.le j _ (measurableSet_crossingSet hf.stronglyAdapted j)) fun ω hω ↦ ?_
        rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]
        exact hω.1
    _ = ENNReal.ofReal (∑ j ∈ range (n + 1), ∫ ω in crossingSet f a j, ‖f j ω‖ ∂μ) :=
        (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ norm_nonneg _).symm
    _ ≤ ENNReal.ofReal (∫ ω, ‖f n ω‖ ∂μ) :=
        ENNReal.ofReal_le_ofReal (sum_setIntegral_crossingSet_le hf n)

/-- Markov's inequality for the compensator: `a · μ {Aₙ ≥ a} ≤ 2‖fₙ‖₁`. -/
private theorem mul_measure_compensator_le (hf : Martingale f ℱ μ) [SigmaFiniteFiltration μ ℱ]
    (n : ℕ) : (a : ℝ≥0∞) * μ {ω | (a : ℝ) ≤ compensator μ ℱ f a n ω} ≤
      ENNReal.ofReal (2 * ∫ ω, ‖f n ω‖ ∂μ) := by
  have hint : Integrable (compensator μ ℱ f a n) μ :=
    integrable_finsetSum _ fun _ _ ↦ integrable_condExp
  have hnn : 0 ≤ᵐ[μ] compensator μ ℱ f a n := by
    filter_upwards
    [ae_condExp_norm_crossingJump_nonneg (μ := μ) (ℱ := ℱ) (f := f) (a := a)] with ω hω
    exact sum_nonneg fun k _ ↦ hω k
  calc (a : ℝ≥0∞) * μ {ω | (a : ℝ) ≤ compensator μ ℱ f a n ω}
      ≤ (a : ℝ≥0∞) * μ {ω | (a : ℝ≥0∞) ≤ ENNReal.ofReal (compensator μ ℱ f a n ω)} := by
        refine mul_le_mul_right (measure_mono fun ω hω ↦ ?_) _
        simpa using ENNReal.ofReal_le_ofReal hω
    _ ≤ ∫⁻ ω, ENNReal.ofReal (compensator μ ℱ f a n ω) ∂μ :=
        mul_meas_ge_le_lintegral₀ hint.aemeasurable.ennreal_ofReal _
    _ = ENNReal.ofReal (∫ ω, compensator μ ℱ f a n ω ∂μ) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ ≤ ENNReal.ofReal (2 * ∫ ω, ‖f n ω‖ ∂μ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        simp only [compensator]
        rw [integral_finsetSum _ fun _ _ ↦ integrable_condExp]
        simp_rw [integral_condExp (ℱ.le _)]
        exact sum_integral_norm_crossingJump_le hf n

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The bad part vanishes up to time `n` outside the first-crossing events and the event where the
compensator reaches `a`. -/
private theorem setOf_badPart_ne_zero_ae_le (n : ℕ) :
    {ω | ∃ j ≤ n, badPart μ ℱ f a j ω ≠ 0} ≤ᵐ[μ]
      ((⋃ j ∈ range (n + 1), crossingSet f a j) ∪ {ω | (a : ℝ) ≤ compensator μ ℱ f a n ω} :
        Set Ω) := by
  filter_upwards [ae_condExp_norm_crossingJump_nonneg (μ := μ) (ℱ := ℱ) (f := f) (a := a)]
    with ω hω ⟨j, hj, hb⟩
  by_contra hcon
  simp only [mem_union, mem_iUnion, Finset.mem_range, mem_ofPred_eq, not_or, not_exists,
    not_le] at hcon
  have hfa (i : ℕ) (hi : i ≤ n) : ‖f i ω‖ < a := not_le.1 fun h ↦ by
    obtain ⟨j', hj', hmem⟩ := exists_mem_crossingSet h
    exact hcon.1 j' (by omega) hmem
  have hrun (k : ℕ) (hk : k < n) : ω ∈ runSet μ ℱ f a k := mem_runSet_iff.2 fun i hi ↦
    ⟨hfa i (by omega), (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun k _ _ ↦ hω k).trans_lt hcon.2⟩
  refine hb ?_
  simp only [badPart, badStep]
  rw [Set.indicator_of_notMem (not_le.2 (hfa 0 (Nat.zero_le _))), zero_add]
  exact sum_eq_zero fun k hk ↦ Set.indicator_of_notMem
    (Set.notMem_compl_iff.2 (hrun k (by have := mem_range.1 hk; omega))) _

/-- A step at which `f` does not move almost everywhere is a step at which none of the three
parts moves. -/
private theorem parts_ae_eq_of_ae_eq {k : ℕ} (hk : f (k + 1) =ᵐ[μ] f k) :
    goodPart μ ℱ f a (k + 1) =ᵐ[μ] goodPart μ ℱ f a k ∧
      badPart μ ℱ f a (k + 1) =ᵐ[μ] badPart μ ℱ f a k ∧
      jumpPart μ ℱ f a (k + 1) =ᵐ[μ] jumpPart μ ℱ f a k := by
  obtain ⟨h₁, h₂, h₃⟩ := steps_ae_eq_zero (ℱ := ℱ) (a := a) hk
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h₁] with ω hω
    simp [goodPart, sum_range_succ, hω]
  · filter_upwards [h₂] with ω hω
    simp [badPart, sum_range_succ, hω]
  · filter_upwards [h₃] with ω hω
    simp [jumpPart, sum_range_succ, hω]

/-- `‖gₙ‖₁ ≤ ‖f_{σ ∧ n}‖₁ + ∑ₖ ‖E[Jₖ | ℱₖ]‖₁ ≤ ‖fₙ‖₁ + 2‖fₙ‖₁`. -/
private theorem integral_norm_goodPart_le (hf : Martingale f ℱ μ) [SigmaFiniteFiltration μ ℱ]
    (n : ℕ) : ∫ ω, ‖goodPart μ ℱ f a n ω‖ ∂μ ≤ 3 * ∫ ω, ‖f n ω‖ ∂μ := by
  have hZ : Integrable (stoppedPart μ ℱ f a n) μ :=
    (hf.integrable 0).add (integrable_finsetSum _ fun k _ ↦
      ((hf.integrable _).sub (hf.integrable _)).indicator
        (ℱ.le k _ (measurableSet_runSet hf.stronglyAdapted k)))
  have hC : Integrable (fun ω ↦ ∑ k ∈ range n, ‖μ[crossingJump f a k | ℱ k] ω‖) μ :=
    integrable_finsetSum _ fun _ _ ↦ integrable_condExp.norm
  calc ∫ ω, ‖goodPart μ ℱ f a n ω‖ ∂μ
      ≤ ∫ ω, (‖stoppedPart μ ℱ f a n ω‖ +
          ∑ k ∈ range n, ‖μ[crossingJump f a k | ℱ k] ω‖) ∂μ := by
        refine integral_mono ((martingale_goodPart hf).integrable n).norm (hZ.norm.add hC)
          fun ω ↦ ?_
        rw [goodPart_eq, Pi.add_apply]
        refine (norm_add_le _ _).trans
          (add_le_add (goodMain_spec (μ := μ) (ℱ := ℱ) (f := f) (a := a) n ω).1.1 ?_)
        exact (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ norm_indicator_le_norm_self _ _)
    _ = ∫ ω, ‖stoppedPart μ ℱ f a n ω‖ ∂μ +
          ∑ k ∈ range n, ∫ ω, ‖μ[crossingJump f a k | ℱ k] ω‖ ∂μ := by
        rw [integral_add hZ.norm hC, integral_finsetSum _ fun _ _ ↦ integrable_condExp.norm]
    _ ≤ ∫ ω, ‖f n ω‖ ∂μ + 2 * ∫ ω, ‖f n ω‖ ∂μ :=
        add_le_add (integral_norm_stoppedPart_le hf n) ((sum_le_sum fun k _ ↦
          integral_norm_condExp_le _).trans (sum_integral_norm_crossingJump_le hf n))
    _ = 3 * ∫ ω, ‖f n ω‖ ∂μ := by ring

/-- `a · μ {b★ₙ > 0} ≤ a · μ {τ ≤ n} + a · μ {Aₙ ≥ a} ≤ ‖fₙ‖₁ + 2‖fₙ‖₁`. -/
private theorem mul_measure_badPart_ne_zero_le (hf : Martingale f ℱ μ)
    [SigmaFiniteFiltration μ ℱ] (n : ℕ) :
    (a : ℝ≥0∞) * μ {ω | ∃ j ≤ n, badPart μ ℱ f a j ω ≠ 0} ≤
      ENNReal.ofReal (3 * ∫ ω, ‖f n ω‖ ∂μ) := by
  have hN : 0 ≤ ∫ ω, ‖f n ω‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  calc (a : ℝ≥0∞) * μ {ω | ∃ j ≤ n, badPart μ ℱ f a j ω ≠ 0}
      ≤ (a : ℝ≥0∞) * (μ (⋃ j ∈ range (n + 1), crossingSet f a j) +
          μ {ω | (a : ℝ) ≤ compensator μ ℱ f a n ω}) :=
        mul_le_mul_right ((measure_mono_ae (setOf_badPart_ne_zero_ae_le n)).trans
          (measure_union_le _ _)) _
    _ ≤ ENNReal.ofReal (∫ ω, ‖f n ω‖ ∂μ) + ENNReal.ofReal (2 * ∫ ω, ‖f n ω‖ ∂μ) := by
        rw [mul_add]
        exact add_le_add (mul_measure_biUnion_crossingSet_le hf n)
          (mul_measure_compensator_le hf n)
    _ = ENNReal.ofReal (3 * ∫ ω, ‖f n ω‖ ∂μ) := by
        rw [← ENNReal.ofReal_add hN (by positivity)]
        ring_nf

/-- `‖hₖ₊₁ - hₖ‖₁ ≤ 2‖Jₖ‖₁`, and the crossing jumps have total norm at most `2‖fₙ‖₁`. -/
private theorem sum_eLpNorm_jumpPart_sub_le (hf : Martingale f ℱ μ)
    [SigmaFiniteFiltration μ ℱ] (n : ℕ) :
    ∑ k ∈ range n, eLpNorm (jumpPart μ ℱ f a (k + 1) - jumpPart μ ℱ f a k) 1 μ ≤
      2 * ENNReal.ofReal (2 * ∫ ω, ‖f n ω‖ ∂μ) := by
  have hdiff (k : ℕ) : jumpPart μ ℱ f a (k + 1) - jumpPart μ ℱ f a k = jumpStep μ ℱ f a k := by
    ext ω
    simp [jumpPart, sum_range_succ]
  simp_rw [hdiff]
  calc ∑ k ∈ range n, eLpNorm (jumpStep μ ℱ f a k) 1 μ
      ≤ ∑ k ∈ range n, 2 * ENNReal.ofReal (∫ ω, ‖crossingJump f a k ω‖ ∂μ) := by
        refine sum_le_sum fun k _ ↦ ?_
        rw [← (integrable_crossingJump hf k).eLpNorm_one_eq_ofReal_integral_norm, two_mul]
        exact (eLpNorm_indicator_le _
          (ℱ.le k _ (measurableSet_runSet hf.stronglyAdapted k)).nullMeasurableSet).trans
          ((eLpNorm_sub_le le_rfl).trans
            (add_le_add le_rfl (eLpNorm_condExp_le_eLpNorm _ le_rfl)))
    _ = 2 * ENNReal.ofReal (∑ k ∈ range n, ∫ ω, ‖crossingJump f a k ω‖ ∂μ) := by
        rw [← mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
          integral_nonneg fun _ ↦ norm_nonneg _]
    _ ≤ 2 * ENNReal.ofReal (2 * ∫ ω, ‖f n ω‖ ∂μ) :=
        mul_le_mul_right (ENNReal.ofReal_le_ofReal (sum_integral_norm_crossingJump_le hf n)) _

/-! ### The Gundy decomposition -/

/-- **The Gundy decomposition.** A martingale `f` indexed by `ℕ` with values in a real Banach space,
on a filtration with σ-finite levels, splits at any height `a ≥ 0` as `f = g + b + h`, a sum of
three martingales for the same filtration. The initial value is split at the height,
`g₀ = 1_{‖f₀‖ < a} f₀`, `b₀ = 1_{‖f₀‖ ≥ a} f₀` and `h₀ = 0`, and a step at which `f` does not
move almost everywhere is a step at which none of the three parts moves. At every time `n`:

* `‖gₙ‖ ≤ 2a` almost everywhere and `‖gₙ‖₁ ≤ 3‖fₙ‖₁`;
* `a · μ {ω | ∃ j ≤ n, bⱼ ω ≠ 0} ≤ 3‖fₙ‖₁`;
* `∑_{k < n} ‖hₖ₊₁ - hₖ‖₁ ≤ 4‖fₙ‖₁`. -/
theorem exists_gundy_decomposition [SigmaFiniteFiltration μ ℱ] (hf : Martingale f ℱ μ)
    (a : ℝ≥0) :
    ∃ g b h : ℕ → Ω → E, Martingale g ℱ μ ∧ Martingale b ℱ μ ∧ Martingale h ℱ μ ∧
      (∀ n, f n = g n + b n + h n) ∧
      g 0 = {ω | ‖f 0 ω‖ < a}.indicator (f 0) ∧
      b 0 = {ω | (a : ℝ) ≤ ‖f 0 ω‖}.indicator (f 0) ∧ h 0 = 0 ∧
      (∀ n, f (n + 1) =ᵐ[μ] f n →
        g (n + 1) =ᵐ[μ] g n ∧ b (n + 1) =ᵐ[μ] b n ∧ h (n + 1) =ᵐ[μ] h n) ∧
      ∀ n, (∀ᵐ ω ∂μ, ‖g n ω‖ ≤ 2 * a) ∧ eLpNorm (g n) 1 μ ≤ 3 * eLpNorm (f n) 1 μ ∧
        (a : ℝ≥0∞) * μ {ω | ∃ j ≤ n, b j ω ≠ 0} ≤ 3 * eLpNorm (f n) 1 μ ∧
        ∑ k ∈ range n, eLpNorm (h (k + 1) - h k) 1 μ ≤ 4 * eLpNorm (f n) 1 μ := by
  have hg := martingale_goodPart (a := a) hf
  have hN (n : ℕ) : eLpNorm (f n) 1 μ = ENNReal.ofReal (∫ ω, ‖f n ω‖ ∂μ) :=
    (hf.integrable n).eLpNorm_one_eq_ofReal_integral_norm
  refine ⟨goodPart μ ℱ f a, badPart μ ℱ f a, jumpPart μ ℱ f a, hg, martingale_badPart hf,
    martingale_jumpPart hf, eq_goodPart_add_badPart_add_jumpPart, by ext; simp [goodPart],
    by ext; simp [badPart], by ext; simp [jumpPart], fun n ↦ parts_ae_eq_of_ae_eq,
    fun n ↦ ⟨ae_norm_goodPart_le n, ?_, ?_, ?_⟩⟩
  · rw [(hg.integrable n).eLpNorm_one_eq_ofReal_integral_norm, hN, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (integral_norm_goodPart_le hf n)
  · rw [hN, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num)]
    exact mul_measure_badPart_ne_zero_le hf n
  · refine (sum_eLpNorm_jumpPart_sub_le hf n).trans_eq ?_
    rw [hN, ENNReal.ofReal_mul zero_le_two, ← mul_assoc]
    norm_num

end MeasureTheory.Martingale
