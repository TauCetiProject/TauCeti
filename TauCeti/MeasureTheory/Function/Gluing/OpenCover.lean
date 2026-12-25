/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Topology.Sets.Opens
public import Mathlib.Topology.Compactness.Lindelof

/-!
# Functions given almost everywhere on the members of an open cover

In a hereditarily Lindelöf space, for instance a second-countable one, let `(V i)` be a family of
open sets, possibly uncountable. A property holds almost everywhere on the union of the `V i`
exactly when it holds almost everywhere on each of them. Functions `w i` on the `V i` which agree
almost everywhere on the overlaps come from a single function. Neither statement asks for any
measurability, of the functions or of the open sets.

Statements "almost everywhere on `V`" are written `∀ᵐ x ∂μ, x ∈ V → p x`. When the open sets are
measurable, `MeasureTheory.ae_restrict_iff'` translates between this form and the restricted
measure `μ.restrict V`.

## Main results

* `TauCeti.ae_mem_iSup_iff`: almost everywhere on a union of open sets.
* `TauCeti.exists_forall_ae_mem_eq`: gluing functions along an open cover.
-/

public section

namespace TauCeti

open MeasureTheory TopologicalSpace

variable {X ι : Type*} [TopologicalSpace X] [HereditarilyLindelofSpace X]
  [MeasurableSpace X] {μ : Measure X}

/-- In a hereditarily Lindelöf space, a property holds almost everywhere on the union of a family of
open sets, possibly uncountable, exactly when it holds almost everywhere on each of them. -/
theorem ae_mem_iSup_iff {V : ι → Opens X} {p : X → Prop} :
    (∀ᵐ x ∂μ, x ∈ ⨆ i, V i → p x) ↔ ∀ i, ∀ᵐ x ∂μ, x ∈ V i → p x := by
  refine ⟨fun h i => h.mono fun x hx hxi => hx (Opens.mem_iSup.2 ⟨i, hxi⟩), fun h => ?_⟩
  obtain ⟨T, hTc, hT⟩ := eq_open_union_countable (fun i => (V i : Set X)) fun i => (V i).isOpen
  have := hTc.to_subtype
  filter_upwards [ae_all_iff.2 fun i : T => h i] with x hx hxV
  rw [← SetLike.mem_coe, Opens.coe_iSup, ← hT] at hxV
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hxV
  exact hx ⟨i, hi⟩ hxi

/-- **Gluing along an open cover.** In a hereditarily Lindelöf space, let the functions `w i`
agree almost everywhere on the overlaps `V i ∩ V j` of a family of open sets, possibly uncountable.
Then a single function agrees almost everywhere on each `V i` with `w i`. The functions may be
dependent, such as sections of a bundle. -/
theorem exists_forall_ae_mem_eq {Y : X → Type*} [∀ x, Nonempty (Y x)] (V : ι → Opens X)
    (w : ι → ∀ x, Y x)
    (h : ∀ i j, ∀ᵐ x ∂μ, x ∈ V i → x ∈ V j → w i x = w j x) :
    ∃ w' : ∀ x, Y x, ∀ i, ∀ᵐ x ∂μ, x ∈ V i → w' x = w i x := by
  classical
  obtain ⟨T, hTc, hT⟩ := eq_open_union_countable (fun i => (V i : Set X)) fun i => (V i).isOpen
  have := hTc.to_subtype
  -- At `x`, take the value of some `w i` with `i` in the countable subcover `T` and `x ∈ V i`.
  refine ⟨fun x => if hx : ∃ i : T, x ∈ V i then w hx.choose x else Classical.arbitrary (Y x),
    fun j => ?_⟩
  filter_upwards [ae_all_iff.2 fun i : T => h i j] with x hx hxj
  have hxT : x ∈ ⋃ i ∈ T, (V i : Set X) := hT ▸ Set.mem_iUnion.2 ⟨j, hxj⟩
  obtain ⟨i, hi, hxi⟩ := Set.mem_iUnion₂.1 hxT
  have hex : ∃ i : T, x ∈ V i := ⟨⟨i, hi⟩, hxi⟩
  rw [dite_eq_left hex]
  exact hx _ hex.choose_spec hxj

end TauCeti
