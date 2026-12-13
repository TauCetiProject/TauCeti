/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted

/-!
# Measurability of increments and oscillations of strongly adapted processes

For a process `u` strongly adapted to a filtration `ℱ`, the value `u n` is `ℱ i`-strongly
measurable at every later time `i ≥ n`. Consequently the extended norm `‖u n - u l‖ₑ` of an
increment is `ℱ i`-measurable as soon as `n ≤ i` and `l ≤ i`
(`MeasureTheory.StronglyAdapted.measurable_eNorm_sub_of_le`), and an increment over `[s, t]`
restricted to an event known at time `s` is `ℱ t`-strongly measurable
(`MeasureTheory.StronglyAdapted.stronglyMeasurable_indicator_sub`). Such increments are the raw
material of oscillation and crossing arguments for adapted sequences. With countable time, the
running oscillation `⨆ n ≥ k, ‖u n - u l‖ₑ` is measurable
(`MeasureTheory.StronglyAdapted.measurable_iSup_eNorm_sub`), and the running maximum
`⨆ n ≤ i, ‖u n‖ₑ` is `ℱ i`-measurable (`MeasureTheory.StronglyAdapted.measurable_biSup_eNorm`).
The partial sums `∑ j ∈ s, j ≤ n, εⱼ xⱼ` of strongly adapted scalars against fixed vectors are
strongly adapted (`MeasureTheory.StronglyAdapted.sum_smul`).

For a process with countable time and values in a second-countable conditionally complete linear
order (such as `[0, ∞]`), the running supremum `⨆ j ≤ n, u j` is
`ℱ n`-measurable as soon as each `u j` with `j ≤ n` is `ℱ j`-measurable
(`TauCeti.measurable_biSup_le`); in particular it is for an adapted process.
-/

public section

namespace MeasureTheory

variable {Ω ι E : Type*} {m : MeasurableSpace Ω} [Preorder ι] [SeminormedAddCommGroup E]
  {ℱ : Filtration ι m} {u : ι → Ω → E}

/-- The extended norm of an increment `u n - u l` of a strongly adapted process is measurable with
respect to `ℱ i` at every time `i` after both `n` and `l`. -/
theorem StronglyAdapted.measurable_eNorm_sub_of_le (hu : StronglyAdapted ℱ u) {n l i : ι}
    (hn : n ≤ i) (hl : l ≤ i) : Measurable[ℱ i] fun ω ↦ ‖u n ω - u l ω‖ₑ :=
  ((hu.stronglyMeasurable_le hn).sub (hu.stronglyMeasurable_le hl)).eNorm

/-- The increment over `[s, t]` of a strongly adapted process, restricted to an event known at
time `s`, is strongly measurable at time `t`. -/
theorem StronglyAdapted.stronglyMeasurable_indicator_sub (hu : StronglyAdapted ℱ u) {s t : ι}
    (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    StronglyMeasurable[ℱ t] (A.indicator (u t - u s)) :=
  ((hu t).sub ((hu s).mono (ℱ.mono hst))).indicator (ℱ.mono hst _ hA)

/-- The running oscillation `⨆ n ≥ k, ‖u n - u l‖ₑ` of a strongly adapted process with countable
time is measurable. -/
theorem StronglyAdapted.measurable_iSup_eNorm_sub [Countable ι] (hu : StronglyAdapted ℱ u)
    (k l : ι) : Measurable fun ω ↦ ⨆ n ≥ k, ‖u n ω - u l ω‖ₑ :=
  Measurable.iSup fun n ↦ Measurable.iSup fun _ ↦
    (((hu n).mono (ℱ.le n)).sub ((hu l).mono (ℱ.le l))).eNorm

/-- The running maximum `⨆ n ≤ i, ‖u n‖ₑ` of a strongly adapted process with countable time is
measurable with respect to `ℱ i`. -/
theorem StronglyAdapted.measurable_biSup_eNorm [Countable ι] (hu : StronglyAdapted ℱ u) (i : ι) :
    Measurable[ℱ i] fun ω ↦ ⨆ n ≤ i, ‖u n ω‖ₑ :=
  Measurable.iSup fun _ ↦ Measurable.iSup fun hn ↦ (hu.stronglyMeasurable_le hn).eNorm

/-- The partial sums `∑ j ∈ s, j ≤ n, εⱼ xⱼ` of strongly adapted scalars `ε` against fixed
vectors `x` form a strongly adapted process. -/
theorem StronglyAdapted.sum_smul {𝕜 : Type*} [TopologicalSpace 𝕜] [SMul 𝕜 E]
    [ContinuousSMul 𝕜 E] [DecidableLE ι] {ε : ι → Ω → 𝕜} (hε : StronglyAdapted ℱ ε)
    (s : Finset ι) (x : ι → E) :
    StronglyAdapted ℱ fun n ω ↦ ∑ j ∈ s with j ≤ n, ε j ω • x j := fun _ ↦
  Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
    ((hε j).mono (ℱ.mono (Finset.mem_filter.1 hj).2)).smul_const (x j)

end MeasureTheory

namespace TauCeti

open MeasureTheory

variable {Ω ι : Type*} {m : MeasurableSpace Ω} [Preorder ι] {ℱ : Filtration ι m}

/-- The running supremum up to `n` of a process, with values in a second-countable conditionally
complete linear order, that is measurable for `ℱ j` at each time `j ≤ n` is `ℱ n`-measurable. -/
theorem measurable_biSup_le [Countable ι] {α : Type*} [ConditionallyCompleteLinearOrder α]
    [TopologicalSpace α] [OrderTopology α] [SecondCountableTopology α] [MeasurableSpace α]
    [BorelSpace α] {u : ι → Ω → α} {n : ι}
    (hu : ∀ j ≤ n, Measurable[ℱ j] (u j)) : Measurable[ℱ n] fun ω ↦ ⨆ j ≤ n, u j ω :=
  Measurable.biSup (Set.Iic n) (Set.to_countable _) fun j hj ↦ (hu j hj).mono (ℱ.mono hj) le_rfl

end TauCeti
