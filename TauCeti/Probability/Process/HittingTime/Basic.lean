/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime

/-!
# Basic properties and composition identities for hitting times

General order-theoretic and set-theoretic properties of Mathlib's `MeasureTheory.hittingAfter` for
arbitrary processes, without measurability, filtration, or topological assumptions.

Postcomposing a process `u` with a state-space map `f` pulls back the target set in
`MeasureTheory.hittingAfter` along `f` (`MeasureTheory.hittingAfter_comp`), and whenever `f` maps
`s` into `t`, the postcomposed process hits `t` no later than the original process hits `s`
(`Set.MapsTo.hittingAfter_comp_le`). Applying an injective map (such as `Subtype.val`) to the
state space preserves the hitting time of a singleton. In discrete time, a process outside the
target at time `m` hits it after time `m` exactly when it hits it after time `m + 1`
(`MeasureTheory.hittingAfter_succ_of_notMem`), and likewise for hitting times before a horizon
(`MeasureTheory.hittingBtwn_succ_of_notMem`). The hitting time `MeasureTheory.hittingBtwn` of a
set between two times depends only on the path at the times in between
(`MeasureTheory.hittingBtwn_congr`). Stopping a process at its hitting time after time `n` of
the set where its extended norm exceeds a level `a` (the infimum of the crossing times, which
need not be attained in a general order) keeps the norm of the stopped value at each time `j`
with `n ≤ j ≤ k` at most `a` or at most that of the stopped value at `k`
(`MeasureTheory.eNorm_stoppedProcess_hittingAfter_le_max`).

## Main statements

* `MeasureTheory.hittingAfter_comp`: postcomposing the process pulls back the target set.
* `Set.MapsTo.hittingAfter_comp_le`: monotonicity under `Set.MapsTo`.
* `Function.Injective.hittingAfter_singleton`: singleton hitting times under injective state
  maps.
* `MeasureTheory.hittingAfter_succ_of_notMem`, `MeasureTheory.hittingBtwn_succ_of_notMem`:
  starting the search one step later does not change the hitting time of a set the process is
  not in.
* `MeasureTheory.hittingBtwn_congr`: processes agreeing at the times in `[n, m]` have the same
  hitting time between `n` and `m`.
* `MeasureTheory.eNorm_stoppedProcess_hittingAfter_le_max`: at times `j` with `n ≤ j ≤ k`,
  the process stopped at its hitting time after `n` of norms above `a` is bounded in norm by the
  maximum of `a` and its stopped value at `k`.
-/

public section

open scoped ENNReal

namespace MeasureTheory

section Composition

variable {ι Ω α β : Type*} [Preorder ι] [InfSet ι]

/-- Hitting a set `t` after time `n` along a post-composed process `i ↦ f (u i ·)` is the same
as hitting the preimage `f ⁻¹' t` after time `n` along `u`. -/
theorem hittingAfter_comp (u : ι → Ω → α) (f : α → β) (t : Set β) (n : ι) :
    hittingAfter (fun i ω => f (u i ω)) t n = hittingAfter u (f ⁻¹' t) n :=
  rfl

/-- Applying an injective map to the values of a process preserves the hitting time of the image
singleton. -/
theorem _root_.Function.Injective.hittingAfter_singleton {f : α → β} (hf : Function.Injective f)
    (u : ι → Ω → α) (x : α) (n : ι) :
    hittingAfter (fun i ω => f (u i ω)) {f x} n = hittingAfter u {x} n := by
  rw [hittingAfter_comp, ← Set.image_singleton, hf.preimage_image]

end Composition

section Congruence

variable {ι Ω β : Type*} [Preorder ι] [InfSet ι]

/-- The hitting time of `s` between times `n` and `m` depends only on the values of the process
at the times in `[n, m]`. -/
theorem hittingBtwn_congr {u v : ι → Ω → β} {s : Set β} {n m : ι} {ω : Ω}
    (h : ∀ k, n ≤ k → k ≤ m → u k ω = v k ω) :
    hittingBtwn u s n m ω = hittingBtwn v s n m ω := by
  classical
  have hiff (k : ι) (hk : k ∈ Set.Icc n m) : u k ω ∈ s ↔ v k ω ∈ s := by rw [h k hk.1 hk.2]
  have hex : (∃ k ∈ Set.Icc n m, u k ω ∈ s) ↔ ∃ k ∈ Set.Icc n m, v k ω ∈ s :=
    exists_congr fun k ↦ and_congr_right (hiff k)
  have hset : Set.Icc n m ∩ {k | u k ω ∈ s} = Set.Icc n m ∩ {k | v k ω ∈ s} :=
    Set.ext fun k ↦ and_congr_right (hiff k)
  simp only [hittingBtwn, hex, hset]

end Congruence

section DiscreteTime

variable {Ω β : Type*} {u : ℕ → Ω → β} {s : Set β} {m : ℕ} {ω : Ω}

/-- A process outside `s` at time `m` enters `s` after time `m` exactly when it enters it after
time `m + 1`. -/
theorem hittingAfter_succ_of_notMem (h : u m ω ∉ s) :
    hittingAfter u s (m + 1) ω = hittingAfter u s m ω := by
  refine eq_of_forall_ge_iff fun c => ?_
  induction c using WithTop.recTopCoe with
  | top => simp
  | coe i =>
    rw [hittingAfter_le_iff, hittingAfter_le_iff]
    refine ⟨fun ⟨j, hj, hjs⟩ => ⟨j, ⟨by grind, hj.2⟩, hjs⟩,
      fun ⟨j, hj, hjs⟩ => ⟨j, ⟨?_, hj.2⟩, hjs⟩⟩
    rcases hj.1.eq_or_lt with rfl | hlt
    · exact absurd hjs h
    · exact hlt

/-- A process outside `s` at time `m` has the same hitting time of `s` between `m` and `n` as
between `m + 1` and `n`. -/
theorem hittingBtwn_succ_of_notMem {n : ℕ} (h : u m ω ∉ s) :
    hittingBtwn u s (m + 1) n ω = hittingBtwn u s m n ω := by
  refine eq_of_forall_ge_iff fun i => ?_
  rcases lt_or_ge i n with hi | hi
  · rw [hittingBtwn_le_iff_of_lt i hi, hittingBtwn_le_iff_of_lt i hi]
    refine ⟨fun ⟨j, hj, hjs⟩ => ⟨j, ⟨by grind, hj.2⟩, hjs⟩,
      fun ⟨j, hj, hjs⟩ => ⟨j, ⟨?_, hj.2⟩, hjs⟩⟩
    rcases hj.1.eq_or_lt with rfl | hlt
    · exact absurd hjs h
    · exact hlt
  · exact iff_of_true ((hittingBtwn_le ω).trans hi) ((hittingBtwn_le ω).trans hi)

end DiscreteTime

section FirstCrossing

variable {ι Ω E : Type*} [ConditionallyCompleteLinearOrder ι] [ENorm E]

/-- Stop `u` at its hitting time after `n` of the set where its extended norm exceeds `a`, that
is, at the infimum of the times after `n` at which `‖u i ω‖ₑ > a` (which need not itself be a
crossing time in a general order). Between `n` and any later time `k`, each stopped value has
extended norm at most the maximum of `a` and the extended norm of the stopped value at `k`:
strictly before the hitting time the norm is at most `a`, and from the hitting time on the
stopped process is constant. -/
theorem eNorm_stoppedProcess_hittingAfter_le_max (u : ι → Ω → E) (a : ℝ≥0∞) {n j k : ι}
    (hnj : n ≤ j) (hjk : j ≤ k) (ω : Ω) :
    ‖stoppedProcess u (hittingAfter (fun i ω ↦ ‖u i ω‖ₑ) (Set.Ioi a) n) j ω‖ₑ ≤
      max a ‖stoppedProcess u (hittingAfter (fun i ω ↦ ‖u i ω‖ₑ) (Set.Ioi a) n) k ω‖ₑ := by
  set τ := hittingAfter (fun i ω ↦ ‖u i ω‖ₑ) (Set.Ioi a) n
  rcases le_or_gt (τ ω) j with h | h
  · rw [stoppedProcess_eq_of_ge h, stoppedProcess_eq_of_ge (h.trans (WithTop.coe_le_coe.2 hjk))]
    exact le_max_right _ _
  · rw [stoppedProcess_eq_of_le h.le]
    exact (Set.notMem_Ioi.1 (notMem_of_lt_hittingAfter h hnj)).trans (le_max_left _ _)

end FirstCrossing

end MeasureTheory

/-- If `f` maps `s` into `t`, then the post-composed process `i ↦ f (u i ·)` hits `t` after time
`n` no later than `u` hits `s` after time `n`. -/
theorem Set.MapsTo.hittingAfter_comp_le {ι Ω α β : Type*} [ConditionallyCompleteLinearOrder ι]
    {f : α → β} {s : Set α} {t : Set β} (hf : Set.MapsTo f s t) (u : ι → Ω → α) (n : ι) :
    MeasureTheory.hittingAfter (fun i ω => f (u i ω)) t n ≤
      MeasureTheory.hittingAfter u s n := by
  rw [MeasureTheory.hittingAfter_comp]
  exact MeasureTheory.hittingAfter_anti u n hf.subset_preimage
