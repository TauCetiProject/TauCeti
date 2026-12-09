/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime
import Mathlib.Order.Int.ConditionallyCompleteOrder

/-!
# Basic properties and composition identities for hitting times

General order-theoretic and set-theoretic properties of Mathlib's `MeasureTheory.hittingAfter` for
arbitrary processes, without topological assumptions.

Postcomposing a process `u` with a state-space map `f` pulls back the target set in
`MeasureTheory.hittingAfter` along `f` (`MeasureTheory.hittingAfter_comp`), and whenever `f` maps
`s` into `t`, the postcomposed process hits `t` no later than the original process hits `s`
(`Set.MapsTo.hittingAfter_comp_le`). Applying an injective map (such as `Subtype.val`) to the
state space preserves the hitting time of a singleton. In discrete time, a process outside the
target at time `m` hits it after time `m` exactly when it hits it after time `m + 1`
(`MeasureTheory.hittingAfter_succ_of_notMem`), and likewise for hitting times before a horizon
(`MeasureTheory.hittingBtwn_succ_of_notMem`). The hitting time `MeasureTheory.hittingBtwn` of a
set between two times depends only on the path at the times in between
(`MeasureTheory.hittingBtwn_congr`).

Mathlib's description of a finite discrete hitting time assumes a well-founded time axis. On `ℤ`
every reached hitting time after `n` is still a first entrance time
(`MeasureTheory.exists_hittingAfter_eq_int`), it is at most `j` exactly when the process enters
the set during `[n, j]` (`MeasureTheory.hittingAfter_le_iff_int`), and it is a stopping time as
soon as the entrance events at the times `l ≥ n` are measurable at time `l`
(`MeasureTheory.isStoppingTime_hittingAfter_int`). The last condition only concerns times after
`n`, as for oscillations `‖u l - u (n - 1)‖` restarted at time `n`.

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
* `MeasureTheory.exists_hittingAfter_eq_int`, `MeasureTheory.hittingAfter_le_iff_int`,
  `MeasureTheory.isStoppingTime_hittingAfter_int`: hitting times on `ℤ`.
-/

public section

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

section IntegerTime

variable {Ω β : Type*} {u : ℤ → Ω → β} {s : Set β} {n : ℤ} {ω : Ω}

/-- On `ℤ`, a process that enters `s` after time `n` has a finite hitting time, at which it lies
in `s`. -/
theorem exists_hittingAfter_eq_int (h : ∃ l, n ≤ l ∧ u l ω ∈ s) :
    ∃ j : ℤ, hittingAfter u s n ω = j ∧ n ≤ j ∧ u j ω ∈ s := by
  classical
  have hmem := Int.csInf_mem (s := {i | n ≤ i ∧ u i ω ∈ s}) h ⟨n, fun _ hi ↦ hi.1⟩
  exact ⟨_, by simp [hittingAfter, h], hmem⟩

/-- On `ℤ`, the hitting time of `s` after time `n` is at most `j` exactly when the process enters
`s` during `[n, j]`. -/
theorem hittingAfter_le_iff_int {j : ℤ} :
    hittingAfter u s n ω ≤ j ↔ ∃ l ∈ Set.Icc n j, u l ω ∈ s := by
  constructor
  · intro hle
    have hex : ∃ l, n ≤ l ∧ u l ω ∈ s := by
      by_contra hne
      refine WithTop.coe_ne_top (a := j) (top_le_iff.1 ?_)
      rwa [← hittingAfter_eq_top_iff.2 fun l hl hls ↦ hne ⟨l, hl, hls⟩]
    obtain ⟨i, hi, hni, his⟩ := exists_hittingAfter_eq_int hex
    exact ⟨i, ⟨hni, by simpa [hi] using hle⟩, his⟩
  · rintro ⟨l, hl, hls⟩
    exact (hittingAfter_le_of_mem hl.1 hls).trans (WithTop.coe_le_coe.2 hl.2)

/-- On `ℤ`, the hitting time of `s` after time `n` is a stopping time when the entrance events at
the times `l ≥ n` are measurable at time `l`. The process need not be adapted before time `n`. -/
theorem isStoppingTime_hittingAfter_int {m : MeasurableSpace Ω} {F : Filtration ℤ m}
    (hu : ∀ l, n ≤ l → MeasurableSet[F l] {ω | u l ω ∈ s}) :
    IsStoppingTime F (hittingAfter u s n) := by
  intro j
  have heq : {ω | hittingAfter u s n ω ≤ j} = ⋃ l ∈ Set.Icc n j, {ω | u l ω ∈ s} := by
    ext ω
    simp [hittingAfter_le_iff_int]
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable _) fun l hl ↦ F.mono hl.2 _ (hu l hl.1)

end IntegerTime

end MeasureTheory

/-- If `f` maps `s` into `t`, then the post-composed process `i ↦ f (u i ·)` hits `t` after time
`n` no later than `u` hits `s` after time `n`. -/
theorem Set.MapsTo.hittingAfter_comp_le {ι Ω α β : Type*} [ConditionallyCompleteLinearOrder ι]
    {f : α → β} {s : Set α} {t : Set β} (hf : Set.MapsTo f s t) (u : ι → Ω → α) (n : ι) :
    MeasureTheory.hittingAfter (fun i ω => f (u i ω)) t n ≤
      MeasureTheory.hittingAfter u s n := by
  rw [MeasureTheory.hittingAfter_comp]
  exact MeasureTheory.hittingAfter_anti u n hf.subset_preimage
