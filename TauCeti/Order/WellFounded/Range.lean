/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.WellFounded

/-!
# Equality of sequences determined by range and strict monotonicity through a key

Let `d : α → β` be a map into a preorder `β`, and let `f, g : ι → α` be indexed by a well-ordered
type `ι`. If `d ∘ f` and `d ∘ g` are both strictly monotone (or both strictly antitone), then
`f` and `g` have the same range if and only if `f = g`.

Unlike `StrictMono.range_inj_of_wellFoundedLT`, the codomain `α` carries no order and `d` need not
be globally injective: pushing `range f = range g` through `d` yields `d ∘ f = d ∘ g`, and
injectivity of `d ∘ g` then identifies `f i` with `g i` at every index `i`.

## Main results

* `StrictMono.comp_range_inj_of_wellFoundedLT`, `StrictMono.comp_range_inj_of_wellFoundedGT`:
  equal range characterizes equality when `d ∘ f` and `d ∘ g` are strictly monotone.
* `StrictAnti.comp_range_inj_of_wellFoundedLT`, `StrictAnti.comp_range_inj_of_wellFoundedGT`:
  equal range characterizes equality when `d ∘ f` and `d ∘ g` are strictly antitone.
-/

public section

open Set

/-- Two maps `f, g : ι → α` from a well-ordered type whose compositions with `d : α → β` are
strictly monotone have the same range if and only if they are equal. -/
@[to_dual]
theorem StrictMono.comp_range_inj_of_wellFoundedLT {ι α β : Type*}
    [LinearOrder ι] [WellFoundedLT ι] [Preorder β] {d : α → β} {f g : ι → α}
    (hf : StrictMono (d ∘ f)) (hg : StrictMono (d ∘ g)) :
    range f = range g ↔ f = g := by
  refine ⟨fun hrange ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hdeq : d ∘ f = d ∘ g :=
    (hf.range_inj_of_wellFoundedLT hg).1 (by rw [range_comp, range_comp, hrange])
  funext i
  obtain ⟨j, hj⟩ : f i ∈ range g := hrange ▸ mem_range_self i
  have hji : j = i := hg.injective (by simpa [Function.comp_def, hj] using congrFun hdeq i)
  rw [← hj, hji]

/-- Two maps `f, g : ι → α` from a well-ordered type whose compositions with `d : α → β` are
strictly antitone have the same range if and only if they are equal. -/
@[to_dual]
theorem StrictAnti.comp_range_inj_of_wellFoundedLT {ι α β : Type*}
    [LinearOrder ι] [WellFoundedLT ι] [Preorder β] {d : α → β} {f g : ι → α}
    (hf : StrictAnti (d ∘ f)) (hg : StrictAnti (d ∘ g)) :
    range f = range g ↔ f = g :=
  StrictMono.comp_range_inj_of_wellFoundedLT (β := βᵒᵈ) hf.dual_right hg.dual_right
