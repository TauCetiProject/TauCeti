/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.HittingTime

/-!
# Basic properties and composition identities for hitting times

General order-theoretic and set-theoretic properties of Mathlib's `Function.hittingAfter` for
arbitrary processes, without measurability, filtration, or topological assumptions.

Postcomposing a process `u` with a state-space map `f` pulls back the target set in
`Function.hittingAfter` along `f` (`MeasureTheory.hittingAfter_comp`), and whenever `f` maps
`s` into `t`, the postcomposed process hits `t` no later than the original process hits `s`
(`Set.MapsTo.hittingAfter_comp_le`). Applying an injective map (such as `Subtype.val`) to the
state space preserves the hitting time of a singleton. In discrete time, a process outside the
target at time `m` hits it after time `m` exactly when it hits it after time `m + 1`
(`MeasureTheory.hittingAfter_succ_of_notMem`), and likewise for hitting times before a horizon
(`MeasureTheory.hittingBtwn_succ_of_notMem`). The hitting time `Function.hittingBtwn` of a
set between two times depends only on the path at the times in between
(`MeasureTheory.hittingBtwn_congr`).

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
-/

public section

namespace MeasureTheory

section Composition

variable {ι Ω α β : Type*} [Preorder ι] [InfSet ι]

/-- Hitting a set `t` after time `n` along a post-composed process `i ↦ f (u i ·)` is the same
as hitting the preimage `f ⁻¹' t` after time `n` along `u`. -/
theorem hittingAfter_comp (u : ι → Ω → α) (f : α → β) (t : Set β) (n : ι) :
    (fun ω ↦ Function.hittingAfter (fun i ↦ f (u i ω)) t n) =
      fun ω ↦ Function.hittingAfter (u · ω) (f ⁻¹' t) n :=
  rfl

/-- Applying an injective map to the values of a process preserves the hitting time of the image
singleton. -/
theorem _root_.Function.Injective.hittingAfter_singleton {f : α → β} (hf : Function.Injective f)
    (u : ι → Ω → α) (x : α) (n : ι) :
    (fun ω ↦ Function.hittingAfter (fun i ↦ f (u i ω)) {f x} n) =
      fun ω ↦ Function.hittingAfter (u · ω) {x} n := by
  rw [hittingAfter_comp, ← Set.image_singleton, hf.preimage_image]

end Composition

section Congruence

variable {ι Ω β : Type*} [Preorder ι] [InfSet ι]

/-- The hitting time of `s` between times `n` and `m` depends only on the values of the process
at the times in `[n, m]`. -/
theorem hittingBtwn_congr {u v : ι → Ω → β} {s : Set β} {n m : ι} {ω : Ω}
    (h : ∀ k, n ≤ k → k ≤ m → u k ω = v k ω) :
    Function.hittingBtwn (u · ω) s n m = Function.hittingBtwn (v · ω) s n m := by
  classical
  have hiff (k : ι) (hk : k ∈ Set.Icc n m) : u k ω ∈ s ↔ v k ω ∈ s := by rw [h k hk.1 hk.2]
  have hex : (∃ k ∈ Set.Icc n m, u k ω ∈ s) ↔ ∃ k ∈ Set.Icc n m, v k ω ∈ s :=
    exists_congr fun k ↦ and_congr_right (hiff k)
  have hset : Set.Icc n m ∩ (u · ω) ⁻¹' s = Set.Icc n m ∩ (v · ω) ⁻¹' s :=
    Set.ext fun k ↦ and_congr_right (hiff k)
  simp only [Function.hittingBtwn, hex, hset]

end Congruence

section DiscreteTime

variable {Ω β : Type*} {u : ℕ → Ω → β} {s : Set β} {m : ℕ} {ω : Ω}

/-- A process outside `s` at time `m` enters `s` after time `m` exactly when it enters it after
time `m + 1`. -/
theorem hittingAfter_succ_of_notMem (h : u m ω ∉ s) :
    Function.hittingAfter (u · ω) s (m + 1) = Function.hittingAfter (u · ω) s m := by
  refine eq_of_forall_ge_iff fun c => ?_
  induction c using WithTop.recTopCoe with
  | top => simp
  | coe i =>
    rw [Function.hittingAfter_le_iff, Function.hittingAfter_le_iff]
    refine ⟨fun ⟨j, hj, hjs⟩ => ⟨j, ⟨by grind, hj.2⟩, hjs⟩,
      fun ⟨j, hj, hjs⟩ => ⟨j, ⟨?_, hj.2⟩, hjs⟩⟩
    rcases hj.1.eq_or_lt with rfl | hlt
    · exact absurd hjs h
    · exact hlt

/-- A process outside `s` at time `m` has the same hitting time of `s` between `m` and `n` as
between `m + 1` and `n`. -/
theorem hittingBtwn_succ_of_notMem {n : ℕ} (h : u m ω ∉ s) :
    Function.hittingBtwn (u · ω) s (m + 1) n = Function.hittingBtwn (u · ω) s m n := by
  refine eq_of_forall_ge_iff fun i => ?_
  rcases lt_or_ge i n with hi | hi
  · rw [Function.hittingBtwn_le_iff_of_lt hi, Function.hittingBtwn_le_iff_of_lt hi]
    refine ⟨fun ⟨j, hj, hjs⟩ => ⟨j, ⟨by grind, hj.2⟩, hjs⟩,
      fun ⟨j, hj, hjs⟩ => ⟨j, ⟨?_, hj.2⟩, hjs⟩⟩
    rcases hj.1.eq_or_lt with rfl | hlt
    · exact absurd hjs h
    · exact hlt
  · exact iff_of_true ((Function.hittingBtwn_le _ _ _ _).trans hi)
      ((Function.hittingBtwn_le _ _ _ _).trans hi)

end DiscreteTime

end MeasureTheory

/-- If `f` maps `s` into `t`, then the post-composed process `i ↦ f (u i ·)` hits `t` after time
`n` no later than `u` hits `s` after time `n`. -/
theorem Set.MapsTo.hittingAfter_comp_le {ι Ω α β : Type*} [ConditionallyCompleteLinearOrder ι]
    {f : α → β} {s : Set α} {t : Set β} (hf : Set.MapsTo f s t) (u : ι → Ω → α) (n : ι) :
    (fun ω ↦ Function.hittingAfter (fun i ↦ f (u i ω)) t n) ≤
      (fun ω ↦ Function.hittingAfter (u · ω) s n) := by
  rw [MeasureTheory.hittingAfter_comp]
  exact fun ω ↦ Function.hittingAfter_set_antitone (u · ω) n hf.subset_preimage
