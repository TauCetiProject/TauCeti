/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.Adapted

/-!
# Measurability of increments, differences, oscillations and limits of strongly adapted processes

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
strongly adapted (`MeasureTheory.StronglyAdapted.sum_smul`). On a linear order, the increments
`u (max t q) - u q` after a time `q` form a strongly adapted process, which is zero up to time `q`
(`MeasureTheory.StronglyAdapted.max_sub`).

If the difference of two processes is strongly adapted, then at each time one of them is strongly
measurable if and only if the other is
(`MeasureTheory.StronglyAdapted.stronglyMeasurable_iff_of_sub`).

A process which, at each time and each sample point, eventually coincides with the members of a
family of strongly adapted processes, along a nontrivial countably generated filter (for example
`atTop` for a sequence), is strongly adapted (`MeasureTheory.stronglyAdapted_of_eventually_eq`). The
agreement is only needed on an event known at every time, if the process vanishes off that event.

For a process with countable time and values in a second-countable conditionally complete linear
order (such as `[0, ∞]`), the running supremum `⨆ j ≤ n, u j` is
`ℱ n`-measurable as soon as each `u j` with `j ≤ n` is `ℱ j`-measurable
(`TauCeti.measurable_biSup_le`); in particular it is for an adapted process.
-/

public section

open Filter TopologicalSpace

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

/-- The increments `v (max t q) - v q` after a time `q` of a strongly adapted process `v` form a
strongly adapted process. Up to time `q` it is zero, so nothing has to be known about `v q`
earlier. -/
theorem StronglyAdapted.max_sub {κ G : Type*} [LinearOrder κ] [TopologicalSpace G] [AddGroup G]
    [ContinuousSub G] {𝓖 : Filtration κ m} {v : κ → Ω → G} (hv : StronglyAdapted 𝓖 v) (q : κ) :
    StronglyAdapted 𝓖 fun t ω ↦ v (max t q) ω - v q ω := by
  intro t
  rcases le_total t q with h | h
  · simp only [max_eq_right h, sub_self]
    exact stronglyMeasurable_const
  · simp only [max_eq_left h]
    exact (hv t).sub ((hv q).mono (𝓖.mono h))

/-- If the difference `A - B` of two processes is strongly adapted, then `A t` is strongly
measurable if and only if `B t` is. Neither process needs to be adapted. -/
theorem StronglyAdapted.stronglyMeasurable_iff_of_sub {G : Type*} [TopologicalSpace G] [AddGroup G]
    [IsTopologicalAddGroup G] {A B : ι → Ω → G} (hAB : StronglyAdapted ℱ (A - B)) (t : ι) :
    StronglyMeasurable (A t) ↔ StronglyMeasurable (B t) :=
  ⟨fun hA ↦ by simpa using (hAB.stronglyMeasurable (i := t)).neg.add hA,
    fun hB ↦ by simpa using (hAB.stronglyMeasurable (i := t)).add hB⟩

/-- Let `G` be an event known at every time and let `X n` be strongly adapted processes, indexed by
a type with a nontrivial countably generated filter `l`, for example `atTop` on `ℕ`. A process `Y`
which vanishes off `G`, and such that on `G` each value `Y t ω` is equal to `X n t ω` eventually
along `l`, is strongly adapted. -/
theorem stronglyAdapted_of_eventually_eq {κ F : Type*} [TopologicalSpace F]
    [PseudoMetrizableSpace F] [Zero F] {l : Filter κ} [l.NeBot] [l.IsCountablyGenerated]
    {X : κ → ι → Ω → F} {Y : ι → Ω → F} {G : Set Ω} (hX : ∀ n, StronglyAdapted ℱ (X n))
    (hG : ∀ t, MeasurableSet[ℱ t] G) (h0 : ∀ ω ∉ G, ∀ t, Y t ω = 0)
    (hY : ∀ ω ∈ G, ∀ t, ∀ᶠ n in l, Y t ω = X n t ω) : StronglyAdapted ℱ Y := by
  refine fun t ↦ stronglyMeasurable_of_tendsto l (fun n ↦ (hX n t).indicator (hG t))
    (tendsto_pi_nhds.2 fun ω ↦ tendsto_const_nhds.congr' ?_)
  by_cases hω : ω ∈ G
  · filter_upwards [hY ω hω t] with n hn
    rw [Set.indicator_of_mem hω, hn]
  · exact .of_forall fun n ↦ by simp [hω, h0 ω hω t]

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
