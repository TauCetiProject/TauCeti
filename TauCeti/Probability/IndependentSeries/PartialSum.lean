/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Group.Arithmetic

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
* `TauCeti.Probability.partialSum_add`, `TauCeti.Probability.partialSum_neg`,
  `TauCeti.Probability.partialSum_sub`: partial sums are additive in the sequence.
* `TauCeti.Probability.partialSum_sub_partialSum`: the increment between two partial sums as a
  sum over `Finset.Ico`.
* `TauCeti.Probability.exists_tendsto_partialSum_iff_of_eventually_eq`: changing finitely many
  terms does not affect the convergence of the partial sums.
* `TauCeti.Probability.measurable_partialSum`, `TauCeti.Probability.stronglyMeasurable_partialSum`,
  `TauCeti.Probability.aestronglyMeasurable_partialSum`, `TauCeti.Probability.memLp_partialSum`:
  a partial sum of random variables is again a random variable, and is in `Lᵖ` when its terms are.
-/

public section

open Finset MeasureTheory Filter Topology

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

/-- The partial sums of a termwise sum are the sums of the partial sums. -/
theorem partialSum_add (X Y : ℕ → Ω → β) : partialSum (X + Y) = partialSum X + partialSum Y := by
  funext n ω
  simp [partialSum_apply, sum_add_distrib]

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

/-- Changing finitely many terms does not affect whether a series converges: if `X i ω = Y i ω`
for all large `i`, the partial sums of `X` converge at `ω` if and only if those of `Y` do. -/
theorem exists_tendsto_partialSum_iff_of_eventually_eq [TopologicalSpace β]
    [ContinuousAdd β] {X Y : ℕ → Ω → β} {ω : Ω} (h : ∀ᶠ i in atTop, X i ω = Y i ω) :
    (∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l)) ↔
      ∃ l, Tendsto (fun n ↦ partialSum Y n ω) atTop (𝓝 l) := by
  suffices key : ∀ {X Y : ℕ → Ω → β}, (∀ᶠ i in atTop, X i ω = Y i ω) →
      (∃ l, Tendsto (fun n ↦ partialSum X n ω) atTop (𝓝 l)) →
        ∃ l, Tendsto (fun n ↦ partialSum Y n ω) atTop (𝓝 l) from
    ⟨key h, key (h.mono fun _ hi ↦ hi.symm)⟩
  rintro X Y h ⟨l, hl⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  refine ⟨l + -(partialSum X N ω - partialSum Y N ω), (hl.add_const _).congr' ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  have hXY : partialSum X n ω - partialSum X N ω = partialSum Y n ω - partialSum Y N ω := by
    rw [partialSum_sub_partialSum X hn, partialSum_sub_partialSum Y hn]
    exact sum_congr rfl fun i hi ↦ hN i (mem_Ico.1 hi).1
  rw [← sub_eq_add_neg, ← sub_add, hXY, sub_add_cancel]

end AddCommGroup

section Measurability

variable {mΩ : MeasurableSpace Ω} {X : ℕ → Ω → β} {n : ℕ}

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

/-- A partial sum of random variables in `Lᵖ` is in `Lᵖ`. -/
theorem memLp_partialSum [TopologicalSpace β] [ESeminormedAddCommMonoid β] [ContinuousAdd β]
    {p : ENNReal} {μ : Measure Ω} (hX : ∀ i < n, MemLp (X i) p μ) :
    MemLp (partialSum X n) p μ :=
  memLp_finsetSum (range n) fun i hi ↦ hX i (mem_range.1 hi)

end Measurability

end TauCeti.Probability
