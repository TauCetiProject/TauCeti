/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Sum
public import Mathlib.Order.Monotone.Defs
import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Lattice.Indexed
import TauCeti.Data.Fin.Crossing

/-!
# Finite-stage enumerations: limits and fresh entries

An enumeration in finite stages is a sequence `A : ℕ → Finset α`. The elements **fresh** at stage
`s` are those entering in the transition to stage `s + 1`. When the stages are monotone, an element
is fresh at most once: it has a unique entry stage.

## Main definitions

* `TauCeti.Enumeration.stageLimit`: the set enumerated, the union `⋃ s, (A s : Set α)` of all
  stages, so that Mathlib's union and supremum API applies to it.
* `TauCeti.Enumeration.fresh`: the elements entering in the transition to stage `s + 1`.

## Main results

* `TauCeti.Enumeration.unique_entry_stage`: under monotone stages an element is fresh at most once.
* `TauCeti.Enumeration.exists_mem_fresh_of_notMem_of_mem`,
  `TauCeti.Enumeration.exists_ge_mem_fresh_of_mem_stageLimit`,
  `TauCeti.Enumeration.exists_mem_fresh_of_mem_stageLimit`: an element absent at stage `s` and
  present at a later stage `t` is fresh at some stage in `[s, t)`; an element of the limit outside
  `A s` is fresh at or after stage `s` when all earlier stages are contained in `A s`, so every
  element of the limit outside the first stage is fresh at some stage.
* `TauCeti.Enumeration.mem_iff_mem_of_forall_notMem_fresh`,
  `TauCeti.Enumeration.mem_iff_mem_stageLimit_of_forall_notMem_fresh`: if `x` does not enter
  between stages `s` and `t` (with `A s ⊆ A t`), or after stage `s` (with all earlier stages
  contained in `A s`), then membership of `x` at stage `s` agrees with stage `t` or the limit.
* `TauCeti.Enumeration.stageLimit_finite_iff`, `TauCeti.Enumeration.stageLimit_infinite_iff`: for
  directed stages, finiteness of the limit is equivalent to equality with a single stage, and
  infinitude is equivalent to unbounded stage cardinalities.
* `TauCeti.Enumeration.stageLimit_infinite_iff_forall_exists_fresh_nonempty`: under monotone
  stages, the limit is infinite iff fresh entries appear beyond every stage.
* `TauCeti.Enumeration.exists_forall_mem_iff_mem_stageLimit`,
  `TauCeti.Enumeration.finite_prefix_stabilizes`: under monotone stages, the stages eventually
  agree with the limit on any finite set, and in particular below any natural-number bound.
* `TauCeti.Enumeration.stageLimit_comp_of_cofinal`: under monotone stages, reindexing by a clock
  with cofinal range does not change the limit; in particular neither does shifting the stages.

## References

* R. I. Soare, *Recursively Enumerable Sets and Degrees*, Springer, 1987, Chapter VII.1.
-/

public section

namespace TauCeti

namespace Enumeration

variable {α : Type*}

/-! ### Fresh entries -/

/-- The elements entering the enumeration `A` in the transition to stage `s + 1`. -/
def fresh [DecidableEq α] (A : ℕ → Finset α) (s : ℕ) : Finset α :=
  A (s + 1) \ A s

/-- Fresh entries form the difference of the consecutive stages. -/
theorem fresh_eq_sdiff [DecidableEq α] (A : ℕ → Finset α) (s : ℕ) :
    fresh A s = A (s + 1) \ A s :=
  (rfl)

/-- Membership in `fresh`. -/
@[simp]
theorem mem_fresh [DecidableEq α] {A : ℕ → Finset α} {s : ℕ} {x : α} :
    x ∈ fresh A s ↔ x ∈ A (s + 1) ∧ x ∉ A s :=
  Finset.mem_sdiff

/-- **Unique entry stage.** Under monotone stages an element is fresh at most once: once entered, it
stays. -/
theorem unique_entry_stage [DecidableEq α] {A : ℕ → Finset α} (hA : Monotone A)
    {s t : ℕ} {x : α}
    (hs : x ∈ fresh A s) (ht : x ∈ fresh A t) : s = t := by
  rw [mem_fresh] at hs ht
  -- An earlier entry would already put the element in the later stage.
  rcases lt_trichotomy s t with h | h | h
  · exact (ht.2 (hA (Nat.succ_le_of_lt h) hs.1)).elim
  · exact h
  · exact (hs.2 (hA (Nat.succ_le_of_lt h) ht.1)).elim

/-- For increasing stages, adding the size of the fresh batch to the old size gives
the new size. -/
theorem card_fresh_add_card [DecidableEq α] {A : ℕ → Finset α} {s : ℕ}
    (h : A s ⊆ A (s + 1)) :
    (fresh A s).card + (A s).card = (A (s + 1)).card := by
  rw [fresh_eq_sdiff]
  exact Finset.card_sdiff_add_card_eq_card h

/-- An element absent at stage `s` and present at a later stage `t` is fresh at some intermediate
stage `t'` with `s ≤ t' < t`. -/
theorem exists_mem_fresh_of_notMem_of_mem [DecidableEq α] {A : ℕ → Finset α} {s t : ℕ} {x : α}
    (hst : s ≤ t) (hs : x ∉ A s) (ht : x ∈ A t) :
    ∃ t', s ≤ t' ∧ t' < t ∧ x ∈ fresh A t' := by
  obtain ⟨l, h₁, -, h₃, h₄⟩ := Fin.exists_not_castSucc_and_succ_of_le (k := t)
    (fun i => x ∈ A i.val) (a := ⟨s, Nat.lt_succ_of_le hst⟩) (b := Fin.last t)
    (Fin.le_def.2 hst) hs (by simpa only [Fin.val_last] using ht)
  simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ] at h₁ h₃ h₄
  exact ⟨l.val, h₁, l.isLt, mem_fresh.2 ⟨h₄, h₃⟩⟩

/-- **No new entry between two stages.** If `A s ⊆ A t` for `s ≤ t` and `x` does not enter at any
stage in `[s, t)`, then `x` belongs to `A s` if and only if it belongs to `A t`. -/
theorem mem_iff_mem_of_forall_notMem_fresh [DecidableEq α] {A : ℕ → Finset α} {s t : ℕ} {x : α}
    (hst : s ≤ t) (hsub : A s ⊆ A t) (h : ∀ t', s ≤ t' → t' < t → x ∉ fresh A t') :
    x ∈ A s ↔ x ∈ A t :=
  ⟨fun hs => hsub hs, fun ht => by
    by_contra hs
    obtain ⟨t', h₁, h₂, h₃⟩ := exists_mem_fresh_of_notMem_of_mem hst hs ht
    exact h t' h₁ h₂ h₃⟩

/-! ### The limit of an enumeration -/

/-- The set enumerated by the stages `A`: the union of all stages. -/
def stageLimit (A : ℕ → Finset α) : Set α :=
  ⋃ s, (A s : Set α)

/-- The limit is the union of the stages. -/
theorem stageLimit_eq_iUnion (A : ℕ → Finset α) : stageLimit A = ⋃ s, (A s : Set α) :=
  (rfl)

/-- Membership in the limit is membership at some stage. -/
@[simp]
theorem mem_stageLimit {A : ℕ → Finset α} {x : α} : x ∈ stageLimit A ↔ ∃ s, x ∈ A s := by
  simp [stageLimit_eq_iUnion]

/-- Every stage is contained in the limit. -/
theorem subset_stageLimit (A : ℕ → Finset α) (s : ℕ) : (A s : Set α) ⊆ stageLimit A := by
  rw [stageLimit_eq_iUnion]
  exact Set.subset_iUnion (fun s => (A s : Set α)) s

/-- The limit is monotone in the stages. -/
theorem stageLimit_mono {A B : ℕ → Finset α} (h : ∀ s, A s ⊆ B s) :
    stageLimit A ⊆ stageLimit B := by
  rw [stageLimit_eq_iUnion, stageLimit_eq_iUnion]
  exact Set.iUnion_mono fun s => Finset.coe_subset.2 (h s)

/-- The stagewise product of two increasing enumerations has the product of their limits. -/
theorem stageLimit_product {β : Type*} {A : ℕ → Finset α} {B : ℕ → Finset β}
    (hA : Monotone A) (hB : Monotone B) :
    stageLimit (fun s => A s ×ˢ B s) = stageLimit A ×ˢ stageLimit B := by
  simp only [stageLimit_eq_iUnion, Finset.coe_product]
  exact Set.iUnion_prod_of_monotone (fun _ _ h => Finset.coe_subset.2 (hA h))
    (fun _ _ h => Finset.coe_subset.2 (hB h))

/-- At the limit, stagewise disjoint sums retain both the left and the right tags. -/
@[simp]
theorem stageLimit_disjSum {β : Type*} (A : ℕ → Finset α) (B : ℕ → Finset β) :
    stageLimit (fun s => (A s).disjSum (B s)) =
      Sum.inl '' stageLimit A ∪ Sum.inr '' stageLimit B := by
  ext x
  cases x <;> simp [Set.mem_image]

/-- A fresh entry belongs to the limit. -/
theorem mem_stageLimit_of_mem_fresh [DecidableEq α] {A : ℕ → Finset α} {s : ℕ} {x : α}
    (hx : x ∈ fresh A s) : x ∈ stageLimit A :=
  mem_stageLimit.2 ⟨s + 1, (mem_fresh.1 hx).1⟩

/-- **An entry stage at or after `s`.** If every earlier stage is contained in `A s`, then an
element of the limit that is not in `A s` is fresh at some stage `t ≥ s`. -/
theorem exists_ge_mem_fresh_of_mem_stageLimit [DecidableEq α] {A : ℕ → Finset α} {s : ℕ} {x : α}
    (hA : ∀ r < s, A r ⊆ A s) (hx : x ∈ stageLimit A) (hxs : x ∉ A s) :
    ∃ t, s ≤ t ∧ x ∈ fresh A t := by
  obtain ⟨r, hr⟩ := mem_stageLimit.1 hx
  have hsr : s ≤ r := le_of_not_gt fun h => hxs (hA r h hr)
  obtain ⟨t, hst, -, ht⟩ := exists_mem_fresh_of_notMem_of_mem hsr hxs hr
  exact ⟨t, hst, ht⟩

/-- **An entry stage.** An element of the limit that is not in the first stage is fresh at some
stage. -/
theorem exists_mem_fresh_of_mem_stageLimit [DecidableEq α] {A : ℕ → Finset α} {x : α}
    (hx : x ∈ stageLimit A) (h0 : x ∉ A 0) : ∃ s, x ∈ fresh A s := by
  obtain ⟨s, -, hs⟩ := exists_ge_mem_fresh_of_mem_stageLimit (by simp) hx h0
  exact ⟨s, hs⟩

/-- **No new entry after stage `s`.** If every earlier stage is contained in `A s` and `x` does
not enter at or after stage `s`, then `x` belongs to `A s` if and only if it belongs to the
limit. -/
theorem mem_iff_mem_stageLimit_of_forall_notMem_fresh [DecidableEq α] {A : ℕ → Finset α}
    {s : ℕ} {x : α} (hA : ∀ r < s, A r ⊆ A s) (h : ∀ t, s ≤ t → x ∉ fresh A t) :
    x ∈ A s ↔ x ∈ stageLimit A := by
  refine ⟨fun hxs => mem_stageLimit.2 ⟨s, hxs⟩, fun hxl => ?_⟩
  by_contra hxs
  obtain ⟨t, hst, ht⟩ := exists_ge_mem_fresh_of_mem_stageLimit hA hxl hxs
  exact h t hst ht

/-- Under monotone stages, an element is in the limit exactly when it is in every late enough
stage. -/
theorem mem_stageLimit_iff_eventually {A : ℕ → Finset α} (hA : Monotone A) {x : α} :
    x ∈ stageLimit A ↔ ∃ s₀, ∀ s, s₀ ≤ s → x ∈ A s := by
  rw [mem_stageLimit]
  exact ⟨fun ⟨s₀, hx⟩ => ⟨s₀, fun _ hs => hA hs hx⟩, fun ⟨s₀, h⟩ => ⟨s₀, h s₀ le_rfl⟩⟩

/-- Every finite subset of the limit is already contained in a stage of a directed enumeration. -/
theorem exists_subset_stage_of_subset_stageLimit {A : ℕ → Finset α} (hA : Directed (· ⊆ ·) A)
    {D : Finset α} (hD : (D : Set α) ⊆ stageLimit A) : ∃ s, D ⊆ A s := by
  have hdir : Directed (· ⊆ ·) fun s => (A s : Set α) :=
    hA.mono_comp _ fun _ _ => Finset.coe_subset.mpr
  rw [stageLimit_eq_iUnion] at hD
  obtain ⟨s, hs⟩ := hdir.exists_mem_subset_of_finset_subset_biUnion hD
  exact ⟨s, Finset.coe_subset.mp hs⟩

/-- The limit of a directed enumeration is finite if and only if it equals some single stage. -/
theorem stageLimit_finite_iff {A : ℕ → Finset α} (hA : Directed (· ⊆ ·) A) :
    (stageLimit A).Finite ↔ ∃ s, stageLimit A = A s := by
  refine ⟨fun hfin => ?_, fun ⟨s, hs⟩ => hs ▸ (A s).finite_toSet⟩
  obtain ⟨s, hs⟩ := exists_subset_stage_of_subset_stageLimit hA (D := hfin.toFinset)
    hfin.coe_toFinset.subset
  exact ⟨s, Set.Subset.antisymm (hfin.toFinset_subset.mp hs) (subset_stageLimit A s)⟩

/-- Directed finite stages have unbounded cardinalities exactly when their limit is infinite. -/
theorem stageLimit_infinite_iff {A : ℕ → Finset α} (hA : Directed (· ⊆ ·) A) :
    (stageLimit A).Infinite ↔ ∀ n, ∃ s, n ≤ (A s).card := by
  constructor
  · intro h n
    obtain ⟨D, hD, hcard⟩ := h.exists_subset_card_eq n
    obtain ⟨s, hs⟩ := exists_subset_stage_of_subset_stageLimit hA hD
    exact ⟨s, hcard ▸ Finset.card_le_card hs⟩
  · intro h hfin
    obtain ⟨s, hs⟩ := h (hfin.toFinset.card + 1)
    have hle : (A s).card ≤ hfin.toFinset.card :=
      Finset.card_le_card (hfin.subset_toFinset.mpr (subset_stageLimit A s))
    omega

/-- Under monotone stages, the limit is infinite if and only if fresh entries appear beyond every
stage. -/
theorem stageLimit_infinite_iff_forall_exists_fresh_nonempty [DecidableEq α] {A : ℕ → Finset α}
    (hA : Monotone A) :
    (stageLimit A).Infinite ↔ ∀ s₀, ∃ s, s₀ ≤ s ∧ (fresh A s).Nonempty := by
  refine ⟨fun hinf s₀ => ?_, fun h hfin => ?_⟩
  · obtain ⟨x, hx, hxs₀⟩ := (hinf.sdiff (A s₀).finite_toSet).nonempty
    obtain ⟨s, hs, hxs⟩ := exists_ge_mem_fresh_of_mem_stageLimit (fun _ hr => hA hr.le) hx
      (Finset.mem_coe.not.1 hxs₀)
    exact ⟨s, hs, x, hxs⟩
  · obtain ⟨s₀, hs₀⟩ := (stageLimit_finite_iff hA.directed_le).1 hfin
    obtain ⟨s, hs, x, hx⟩ := h s₀
    exact (mem_fresh.1 hx).2 (hA hs (Finset.mem_coe.1 (hs₀ ▸ mem_stageLimit_of_mem_fresh hx)))

/-- **Finite-set stabilization.** Under monotone stages, the stages eventually agree with the
limit on any finite set `S`. -/
theorem exists_forall_mem_iff_mem_stageLimit {A : ℕ → Finset α} (hA : Monotone A)
    {S : Set α} (hS : S.Finite) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ x ∈ S, (x ∈ A s ↔ x ∈ stageLimit A) := by
  have hfin : (S ∩ stageLimit A).Finite := hS.inter_of_left _
  obtain ⟨s₀, hs₀⟩ := exists_subset_stage_of_subset_stageLimit hA.directed_le
    (D := hfin.toFinset) (hfin.coe_toFinset.symm ▸ Set.inter_subset_right)
  have hsub : S ∩ stageLimit A ⊆ A s₀ := hfin.toFinset_subset.mp hs₀
  exact ⟨s₀, fun s hs x hx =>
    ⟨fun h => subset_stageLimit A s h, fun h => hA hs (hsub ⟨hx, h⟩)⟩⟩

/-- **Finite-prefix stabilization.** Under monotone stages, the stages eventually agree with the
limit below any bound `u`. -/
theorem finite_prefix_stabilizes {A : ℕ → Finset ℕ} (hA : Monotone A) (u : ℕ) :
    ∃ s₀, ∀ s, s₀ ≤ s → ∀ x, x < u → (x ∈ A s ↔ x ∈ stageLimit A) := by
  obtain ⟨s₀, hs₀⟩ := exists_forall_mem_iff_mem_stageLimit hA (Finset.range u).finite_toSet
  exact ⟨s₀, fun s hs x hx => hs₀ s hs x (Finset.mem_coe.2 (Finset.mem_range.2 hx))⟩

/-- **Reindexing by a clock with cofinal range.** Under monotone stages, reading the stages along a
clock `c` whose range is cofinal, so that every stage is at most some value of `c`, gives the same
limit. The clock need not increase: it may return to small stages infinitely often. -/
theorem stageLimit_comp_of_cofinal {A : ℕ → Finset α} (hA : Monotone A) {c : ℕ → ℕ}
    (hc : ∀ s, ∃ t, s ≤ c t) : stageLimit (A ∘ c) = stageLimit A := by
  rw [stageLimit_eq_iUnion, stageLimit_eq_iUnion]
  exact Monotone.iSup_comp_eq (f := fun s => (A s : Set α))
    (fun _ _ h => Finset.coe_subset.2 (hA h)) hc

/-- **Stage shifts.** Under monotone stages, dropping the first `k` stages does not change the
limit. -/
theorem stageLimit_shift {A : ℕ → Finset α} (hA : Monotone A) (k : ℕ) :
    stageLimit (fun s => A (s + k)) = stageLimit A := by
  simpa only [Function.comp_def] using
    stageLimit_comp_of_cofinal hA (c := (· + k)) fun s => ⟨s, Nat.le_add_right s k⟩

end Enumeration

end TauCeti
