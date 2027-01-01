/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Group.Arithmetic
import TauCeti.Algebra.BigOperators.Finset.PartialSum
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Partial sums of a sequence of random variables

For a sequence of random variables `X i : Ω → β`, the partial sum `partialSum X n ω` is
`X 0 ω + ⋯ + X (n - 1) ω`, the sum over `Finset.range n`; in particular the empty partial sum is
`0`. A random series `∑ X i` converges at `ω` when `n ↦ partialSum X n ω` has a limit, and the
criteria for the convergence of series of independent random variables (the two- and three-series
theorems, Lévy's equivalence theorem) and the maximal inequalities behind them are statements
about these partial sums.

## Main declarations

* `TauCeti.Probability.partialSum`: the `n`-th partial sum of a sequence of random variables.
* `TauCeti.Probability.partialSum_apply`, `TauCeti.Probability.partialSum_zero`,
  `TauCeti.Probability.partialSum_succ`: its value as a `Finset.range` sum, at `0`, and the
  recursion adding the next term.
* `TauCeti.Probability.partialSum_eq_sum_fin`: a partial sum up to time `k ≤ n` as a sum over
  `Fin n`.
* `TauCeti.Probability.partialSum_add_eq_add_partialSum`: a partial sum over a longer time
  splits at an intermediate time, the second part being a partial sum of the shifted sequence.
* `TauCeti.Probability.partialSum_add`, `TauCeti.Probability.partialSum_neg`,
  `TauCeti.Probability.partialSum_sub`: partial sums are additive in the sequence.
* `TauCeti.Probability.partialSum_comp`: an additive map commutes with partial sums.
* `TauCeti.Probability.partialSum_sub_partialSum`: the increment between two partial sums as a
  sum over `Finset.Ico`.
* `TauCeti.Probability.exists_tendsto_partialSum_congr`: changing finitely many terms on a path
  preserves convergence of the partial sums on that path.
* `TauCeti.Probability.partialSum_reflect`: a partial sum of the reversed sequence is an increment
  between two partial sums.
* `TauCeti.Probability.forall_partialSum_pos_of_forall_ne_zero`: integer partial sums with steps
  at least `-1` and a positive first step that avoid `0` stay positive.
* `TauCeti.Probability.measurable_partialSum`, `TauCeti.Probability.stronglyMeasurable_partialSum`,
  `TauCeti.Probability.aestronglyMeasurable_partialSum`, `TauCeti.Probability.memLp_partialSum`:
  a partial sum of random variables is again a random variable, and is in `Lᵖ` when its terms are.
* `TauCeti.Probability.tendstoInMeasure_apply_partialSum`: scalar projections of a series
  converging in a positive finite moment converge in measure.
* `AEMeasurable.of_partialSum_succ`: for a sequence of functions, `X i` is almost everywhere
  measurable if `partialSum X i` and `partialSum X (i + 1)` are almost everywhere measurable.
* `TauCeti.Probability.ae_forall_le_partialSum_eq`: sequences that agree almost everywhere at
  each index `i < n` have partial sums that agree almost everywhere at every time `k ≤ n`.
-/

public section

open Finset MeasureTheory

namespace TauCeti.Probability

variable {Ω β : Type*}

section AddCommMonoid

variable [AddCommMonoid β]

/-- The `n`-th partial sum `X 0 ω + ⋯ + X (n - 1) ω` of a sequence of random variables, the sum
over `Finset.range n`; it is `0` for `n = 0`. -/
def partialSum (X : ℕ → Ω → β) (n : ℕ) (ω : Ω) : β :=
  ∑ i ∈ range n, X i ω

/-- The `n`-th partial sum is the sum of the first `n` terms. -/
theorem partialSum_apply (X : ℕ → Ω → β) (n : ℕ) (ω : Ω) :
    partialSum X n ω = ∑ i ∈ range n, X i ω := (rfl)

/-- The empty partial sum is `0`. -/
@[simp]
theorem partialSum_zero (X : ℕ → Ω → β) : partialSum X 0 = 0 := by
  funext ω
  simp [partialSum_apply]

/-- The next partial sum adds the next term. -/
theorem partialSum_succ (X : ℕ → Ω → β) (n : ℕ) (ω : Ω) :
    partialSum X (n + 1) ω = partialSum X n ω + X n ω := by
  simp [partialSum_apply, sum_range_succ]

/-- The partial sum as a function of the sample, indexed by all of `Fin n`. -/
theorem partialSum_eq_sum_fin_val (X : ℕ → Ω → β) (n : ℕ) :
    partialSum X n = fun ω ↦ ∑ i : Fin n, X i ω := by
  funext ω
  rw [partialSum_apply, Finset.sum_range]

/-- For `k ≤ n`, the `k`-th partial sum is a function of the vector of the first `n` terms: it is
the sum of its entries with index less than `k`. -/
theorem partialSum_eq_sum_fin (X : ℕ → Ω → β) {n k : ℕ} (hk : k ≤ n) (ω : Ω) :
    partialSum X k ω = ∑ j : Fin n with j.val < k, X j ω := by
  rw [partialSum_apply, sum_filter_val_lt_eq_sum_range k (X · ω), min_eq_left hk]

/-- The partial sum up to time `a + j` is the partial sum up to time `a` plus the partial sum up
to time `j` of the sequence shifted by `a`. -/
theorem partialSum_add_eq_add_partialSum (X : ℕ → Ω → β) (a j : ℕ) (ω : Ω) :
    partialSum X (a + j) ω = partialSum X a ω + partialSum (fun i ↦ X (a + i)) j ω := by
  simp only [partialSum_apply, sum_range_add]

/-- The partial sums of a termwise sum are the sums of the partial sums. -/
theorem partialSum_add (X Y : ℕ → Ω → β) : partialSum (X + Y) = partialSum X + partialSum Y := by
  funext n ω
  simp [partialSum_apply, sum_add_distrib]

/-- An additive map commutes with partial sums: the partial sums of the termwise images under `φ`
are the images under `φ` of the partial sums. -/
theorem partialSum_comp {γ F : Type*} [AddCommMonoid γ] [FunLike F β γ] [AddMonoidHomClass F β γ]
    (φ : F) (X : ℕ → Ω → β) : partialSum (fun i ↦ φ ∘ X i) = fun n ↦ φ ∘ partialSum X n := by
  funext n ω
  simp [partialSum_apply, map_sum]

end AddCommMonoid

section AddCommGroup

variable [AddCommGroup β]

/-- The partial sums of the termwise negation are the negated partial sums. -/
theorem partialSum_neg (X : ℕ → Ω → β) : partialSum (-X) = -partialSum X := by
  funext n ω
  simp [partialSum_apply]

/-- The partial sums of a termwise difference are the differences of the partial sums. -/
theorem partialSum_sub (X Y : ℕ → Ω → β) : partialSum (X - Y) = partialSum X - partialSum Y := by
  funext n ω
  simp [partialSum_apply]

/-- For `k ≤ n`, the increment `partialSum X n ω - partialSum X k ω` is the sum of the terms with
index in `[k, n)`. -/
theorem partialSum_sub_partialSum (X : ℕ → Ω → β) {k n : ℕ} (hkn : k ≤ n) (ω : Ω) :
    partialSum X n ω - partialSum X k ω = ∑ i ∈ Ico k n, X i ω :=
  (sum_Ico_eq_sub (X · ω) hkn).symm

open Filter Topology in
/-- Changing finitely many terms along one path preserves convergence of its partial sums.
The exceptional indices may depend on the path. -/
theorem exists_tendsto_partialSum_congr [TopologicalSpace β] [SeparatelyContinuousAdd β]
    {X Y : ℕ → Ω → β} {ω : Ω} (h : ∀ᶠ i in atTop, X i ω = Y i ω) :
    (∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l)) ↔
      ∃ l, Tendsto (fun n ↦ partialSum Y n ω) atTop (𝓝 l) := by
  have hd : EventuallyConst (fun n ↦ partialSum Y n ω - partialSum X n ω) atTop := by
    apply eventuallyConst_atTop_nat.mpr
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    exact ⟨N, fun n hn ↦ by simp only [partialSum_succ, hN n hn, add_sub_add_right_eq_sub]⟩
  obtain ⟨d, hd⟩ := hd.eventuallyEq_const
  constructor
  · rintro ⟨l, hl⟩
    refine ⟨l + d, (hl.add_const d).congr' ?_⟩
    filter_upwards [hd] with n hn
    rw [← hn, add_sub_cancel]
  · rintro ⟨l, hl⟩
    refine ⟨l + -d, (hl.add_const (-d)).congr' ?_⟩
    filter_upwards [hd] with n hn
    rw [← hn, ← sub_eq_add_neg, sub_sub_cancel]

/-- For `s ≤ n`, the partial sum of the first `s` terms of the reversed sequence
`X (n - 1), X (n - 2), ...` is the increment `partialSum X n ω - partialSum X (n - s) ω`. -/
theorem partialSum_reflect (X : ℕ → Ω → β) {n s : ℕ} (hs : s ≤ n) (ω : Ω) :
    partialSum (fun i ↦ X (n - 1 - i)) s ω = partialSum X n ω - partialSum X (n - s) ω := by
  induction s with
  | zero => simp
  | succ s ih =>
    -- The new term `X (n - 1 - s)` is the last term of `partialSum X (n - s)`.
    rw [partialSum_succ, ih (by omega)]
    simp only [show n - 1 - s = n - (s + 1) by omega]
    rw [show n - s = n - (s + 1) + 1 by omega, partialSum_succ]
    abel

end AddCommGroup

section Int

/-- A sequence of integers whose first term is positive and whose terms are at least `-1`, and
whose partial sums at times `1, ..., m` are nonzero, has positive partial sums at these times:
the partial sums cannot jump over `0`. -/
theorem forall_partialSum_pos_of_forall_ne_zero {ξ : ℕ → Ω → ℤ} {ω : Ω} {m : ℕ}
    (hξ : ∀ i < m, -1 ≤ ξ i ω) (h0 : 0 < ξ 0 ω) (h : ∀ j ∈ Icc 1 m, partialSum ξ j ω ≠ 0) :
    ∀ j ∈ Icc 1 m, 0 < partialSum ξ j ω := by
  intro j hj
  obtain ⟨hj1, hjm⟩ := mem_Icc.1 hj
  clear hj
  induction j with
  | zero => omega
  | succ j ih =>
    have hne := h (j + 1) (mem_Icc.2 ⟨hj1, hjm⟩)
    rw [partialSum_succ] at hne ⊢
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simpa using h0
    · have hprev := ih (by omega) (by omega)
      have hstep := hξ j (by omega)
      omega

end Int

section Measurability

variable {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → β} {n : ℕ}

/-- If two sequences of random variables agree almost everywhere at each index `i < n`, then
almost everywhere their partial sums agree at every time `k ≤ n`. -/
theorem ae_forall_le_partialSum_eq [AddCommMonoid β] {μ : Measure Ω} {Y : ℕ → Ω → β}
    (h : ∀ i < n, X i =ᵐ[μ] Y i) : ∀ᵐ ω ∂μ, ∀ k ≤ n, partialSum X k ω = partialSum Y k ω := by
  filter_upwards [(ae_ball_iff (Set.to_countable {i | i < n})).2 h] with ω hω k hk
  simp only [partialSum_apply]
  exact sum_congr rfl fun i hi ↦ hω i ((mem_range.1 hi).trans_le hk)

/-- A partial sum of measurable random variables is measurable. -/
theorem measurable_partialSum [AddCommMonoid β] [MeasurableSpace β] [MeasurableAdd₂ β]
    (hX : ∀ i < n, Measurable (X i)) : Measurable (partialSum X n) :=
  (range n).measurable_sum fun i hi ↦ hX i (mem_range.1 hi)

/-- A partial sum of strongly measurable random variables is strongly measurable. -/
theorem stronglyMeasurable_partialSum [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    (hX : ∀ i < n, StronglyMeasurable (X i)) : StronglyMeasurable (partialSum X n) :=
  (range n).stronglyMeasurable_fun_sum fun i hi ↦ hX i (mem_range.1 hi)

/-- A partial sum of almost everywhere strongly measurable random variables is almost everywhere
strongly measurable. -/
theorem aestronglyMeasurable_partialSum [AddCommMonoid β] [TopologicalSpace β] [ContinuousAdd β]
    {μ : Measure Ω} (hX : ∀ i < n, AEStronglyMeasurable (X i) μ) :
    AEStronglyMeasurable (partialSum X n) μ :=
  (range n).aestronglyMeasurable_fun_sum fun i hi ↦ hX i (mem_range.1 hi)

/-- For a sequence of functions, `X i` is almost everywhere measurable if `partialSum X i` and
`partialSum X (i + 1)` are almost everywhere measurable. -/
theorem _root_.AEMeasurable.of_partialSum_succ [AddCommGroup β] [MeasurableSpace β]
    [MeasurableSub₂ β] {μ : Measure Ω} {i : ℕ} (h₀ : AEMeasurable (partialSum X i) μ)
    (h₁ : AEMeasurable (partialSum X (i + 1)) μ) : AEMeasurable (X i) μ := by
  convert h₁.sub h₀ using 1
  ext ω
  simp [partialSum_succ]

/-- A partial sum of random variables in `Lᵖ` is in `Lᵖ`. -/
theorem memLp_partialSum [TopologicalSpace β] [ESeminormedAddCommMonoid β] [ContinuousAdd β]
    {p : ENNReal} {μ : Measure Ω} (hX : ∀ i < n, MemLp (X i) p μ) :
    MemLp (partialSum X n) p μ :=
  memLp_finsetSum (range n) fun i hi ↦ hX i (mem_range.1 hi)

end Measurability

open Filter Topology in
/-- If the partial sums `Sₙ` of `∑ i, gᵢ xᵢ` converge to `S` in some positive finite moment, then
for every continuous linear functional `f` the real partial sums `∑ i < n, f(xᵢ) gᵢ` converge in
measure to `f(S)`. -/
theorem tendstoInMeasure_apply_partialSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} {g : ℕ → Ω → ℝ} {S : Ω → E} {r : ℝ}
    (x : ℕ → E) (hr : 0 < r)
    (hS : Tendsto (fun n ↦ eLpNorm
      (partialSum (fun i ω ↦ g i ω • x i) n - S) (.ofReal r) μ) atTop (𝓝 0))
    (f : StrongDual ℝ E) :
    TendstoInMeasure μ (fun n ω ↦ ∑ i ∈ Finset.range n, f (x i) * g i ω) atTop
      fun ω ↦ f (S ω) := by
  have h := (tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.2 hr).ne' hS)
    |>.uniformContinuous_comp f.uniformContinuous
  simpa [partialSum_apply, map_sum, mul_comm] using h

end TauCeti.Probability
