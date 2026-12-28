/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
public import Mathlib.Order.Preorder.Chain
public import Mathlib.Order.Cover
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.Interval.Set.Defs

import Mathlib.Order.Grade
import Mathlib.Order.LatticeIntervals
import TauCeti.Order.Chain
import TauCeti.Order.Interval.Set.OrdConnected

/-!
# Maximal chains and saturated chains

A chain of a partial order is maximal exactly when it contains every element comparable to all of
its members. For a finite chain running from a minimal to a maximal element this is a condition on
consecutive members: the chain is maximal exactly when it is *saturated*, that is when any two
members `x < y` with no member strictly between them satisfy `x ⋖ y`. In particular the maximal
chains of an interval `[a, b]` are recognized by covers alone.

## Main results

* `TauCeti.isMaxChain_le_iff_forall`: a chain is maximal when it contains every element comparable
  to all of its members.
* `IsMaxChain.isMin_of_isLeast`, `IsMaxChain.isMax_of_isGreatest`: the ends of a maximal chain are
  minimal and maximal in the whole order.
* `IsChain.isMaxChain_iff_covBy`: a finite chain from a minimal to a maximal element is maximal
  exactly when it is saturated.
* `IsChain.isMaxChain_Icc_iff_covBy`: a finite chain from `a` to `b` is a maximal chain of `[a, b]`
  exactly when it is saturated.
* `IsMaxChain.image_val_union_image_val`: a maximal chain of `Set.Iic t` and a maximal chain of
  `Set.Ici t` together form a maximal chain.
* `IsMaxChain.isMin_or_exists_covBy`, `IsMaxChain.isMax_or_exists_covBy`: an element of a finite
  maximal chain is minimal or covers an element of the chain, and dually.
* `IsMaxChain.insert_image_inclusion`: if `s ⋖ t`, adding `t` to a maximal chain of `Set.Iic s`
  gives a maximal chain of `Set.Iic t`.
* `TauCeti.wellFoundedGT_of_forall_isMaxChain_finite`: `>` is well-founded if all maximal chains
  are finite.
* `TauCeti.isStronglyCoatomic_of_forall_isMaxChain_finite`: an order is strongly coatomic if the
  maximal chains of its principal ideals are finite.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.1.
* The statements about comparable elements and about splitting a maximal chain at one of its
  members are adapted from `EnumerativeCombinatorics/Poset/MaximalChain.lean` and
  `EnumerativeCombinatorics/Poset/Graded.lean` by Colin Defant in
  [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
-/

public section

open Set

/-- A chain is maximal exactly when it contains every element comparable to all of its members. -/
theorem TauCeti.isMaxChain_le_iff_forall {α : Type*} [Preorder α] {C : Set α} :
    IsMaxChain (· ≤ ·) C ↔
      IsChain (· ≤ ·) C ∧ ∀ x, (∀ y ∈ C, x ≤ y ∨ y ≤ x) → x ∈ C := by
  refine ⟨fun hC => ⟨hC.1, fun x hx => ?_⟩, fun ⟨hC, h⟩ => ⟨hC, fun D hD hCD => ?_⟩⟩
  · exact (Flag.mem_iff_forall_le_or_ge (s := .ofIsMaxChain C hC)).2 hx
  · exact hCD.antisymm fun x hx => h x fun y hy => hD.total hx (hCD hy)

open TauCeti

section Preorder

variable {α : Type*} [Preorder α] {C : Set α} {a : α}

/-- The least element of a maximal chain is minimal in the whole order. -/
theorem IsMaxChain.isMin_of_isLeast (hC : IsMaxChain (· ≤ ·) C) (ha : IsLeast C a) : IsMin a :=
  fun _ hx => ha.2 ((isMaxChain_le_iff_forall.1 hC).2 _ fun _ hy => .inl (hx.trans (ha.2 hy)))

/-- The greatest element of a maximal chain is maximal in the whole order. -/
theorem IsMaxChain.isMax_of_isGreatest (hC : IsMaxChain (· ≤ ·) C) (ha : IsGreatest C a) :
    IsMax a :=
  fun _ hx => ha.2 ((isMaxChain_le_iff_forall.1 hC).2 _ fun _ hy => .inr ((ha.2 hy).trans hx))

/-- A maximal chain of `Set.Iic t` and a maximal chain of `Set.Ici t` together form a maximal chain
of the whole order. -/
theorem IsMaxChain.image_val_union_image_val {t : α} {C : Set (Iic t)} {D : Set (Ici t)}
    (hC : IsMaxChain (· ≤ ·) C) (hD : IsMaxChain (· ≤ ·) D) :
    IsMaxChain (· ≤ ·) (Subtype.val '' C ∪ Subtype.val '' D) := by
  have htC : (⟨t, le_rfl⟩ : Iic t) ∈ C := hC.top_mem
  refine isMaxChain_le_iff_forall.2 ⟨?_, fun x hx => ?_⟩
  · rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) _ (⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩) -
    · exact hC.1.total hx hy
    · exact .inl (x.property.trans y.property)
    · exact .inr (y.property.trans x.property)
    · exact hD.1.total hx hy
  · rcases hx t (.inl ⟨_, htC, rfl⟩) with h | h
    · exact .inl ⟨⟨x, h⟩, (isMaxChain_le_iff_forall.1 hC).2 _ fun y hy =>
        hx y (.inl ⟨y, hy, rfl⟩), rfl⟩
    · exact .inr ⟨⟨x, h⟩, (isMaxChain_le_iff_forall.1 hD).2 _ fun y hy =>
        hx y (.inr ⟨y, hy, rfl⟩), rfl⟩

/-- If all maximal chains of an order are finite, then `>` is well-founded. -/
theorem TauCeti.wellFoundedGT_of_forall_isMaxChain_finite
    (h : ∀ C : Set α, IsMaxChain (· ≤ ·) C → C.Finite) : WellFoundedGT α := by
  refine wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ => ?_⟩
  -- the range of an infinite ascending sequence extends to an infinite maximal chain
  have hmono : StrictMono f := strictMono_nat_of_lt_succ hf
  obtain ⟨C, hC, hsub⟩ := hmono.monotone.isChain_range.exists_maxChain
  exact infinite_range_of_injective hmono.injective ((h C hC).subset hsub)

/-- If the maximal chains of all principal ideals are finite, then the order is strongly
coatomic: some `u` with `a ≤ u` is covered by `t` whenever `a < t`. -/
theorem TauCeti.isStronglyCoatomic_of_forall_isMaxChain_finite
    (h : ∀ (t : α) (C : Set (Iic t)), IsMaxChain (· ≤ ·) C → C.Finite) :
    IsStronglyCoatomic α where
  exists_covBy_le_of_gt t a hat := by
    let a' : Iic t := ⟨a, hat.le⟩
    let t' : Iic t := ⟨t, le_rfl⟩
    obtain ⟨C, hC, hsub⟩ := (IsChain.singleton (r := (· ≤ ·)) (a := a')).exists_maxChain
    have hmem := (isMaxChain_le_iff_forall.1 hC).2
    -- the greatest element of the chain below `t` is covered by `t`
    obtain ⟨u, ⟨-, hut⟩, humax⟩ := (hC.isChain.mono (sep_subset C (· < t'))).exists_isGreatest
      ((h t C hC).sep _) ⟨a', hsub rfl, hat⟩
    refine ⟨u, ⟨hut, fun z huz hzt => ?_⟩, humax ⟨hsub rfl, hat⟩⟩
    refine huz.not_ge (humax (a := ⟨z, hzt.le⟩) ⟨hmem _ fun y hy => ?_, hzt⟩)
    by_cases hyt : y < t'
    · exact .inr ((humax ⟨hy, hyt⟩).trans huz.le)
    · exact .inl (hzt.le.trans (hC.isChain.le_of_not_gt hy
        hC.top_mem hyt))

end Preorder

section PartialOrder

variable {α : Type*} [PartialOrder α] {a b : α}

/-- An element of a finite maximal chain is minimal in the whole order or covers an element of the
chain. -/
theorem IsMaxChain.isMin_or_exists_covBy {C : Set α} (hC : IsMaxChain (· ≤ ·) C)
    (hfin : C.Finite) (ha : a ∈ C) : IsMin a ∨ ∃ x ∈ C, x ⋖ a := by
  by_cases h : ∃ c ∈ C, c < a
  · obtain ⟨x, ⟨hx, hxa⟩, hge⟩ := (hC.isChain.mono (sep_subset C (· < a))).exists_isGreatest
      (hfin.sep _) h
    refine .inr ⟨x, hx, hxa, fun z hxz hza => ?_⟩
    -- An element strictly between `x` and `a` is comparable to all of `C`, so it lies in `C`.
    have hz : z ∈ C := (isMaxChain_le_iff_forall.mp hC).2 z fun c hc => by
      by_cases hca : c < a
      · exact .inr ((hge ⟨hc, hca⟩).trans hxz.le)
      · exact .inl (hza.le.trans ((hC.isChain.total ha hc).elim id
          fun h => (h.eq_or_lt.resolve_right hca).ge))
    exact hxz.not_ge (hge ⟨hz, hza⟩)
  · refine .inl (hC.isMin_of_isLeast ⟨ha, fun c hc => ?_⟩)
    exact (hC.isChain.total ha hc).elim id fun hca => (hca.eq_or_lt.resolve_right
      fun hlt => h ⟨c, hc, hlt⟩).ge

/-- An element of a finite maximal chain is maximal in the whole order or is covered by an element
of the chain. -/
theorem IsMaxChain.isMax_or_exists_covBy {C : Set α} (hC : IsMaxChain (· ≤ ·) C)
    (hfin : C.Finite) (ha : a ∈ C) : IsMax a ∨ ∃ x ∈ C, a ⋖ x := by
  by_cases h : ∃ c ∈ C, a < c
  · obtain ⟨x, ⟨hx, hax⟩, hle⟩ := (hC.isChain.mono (sep_subset C (a < ·))).exists_isLeast
      (hfin.sep _) h
    refine .inr ⟨x, hx, hax, fun z haz hzx => ?_⟩
    -- An element strictly between `a` and `x` is comparable to all of `C`, so it lies in `C`.
    have hz : z ∈ C := (isMaxChain_le_iff_forall.mp hC).2 z fun c hc => by
      by_cases hac : a < c
      · exact .inl (hzx.le.trans (hle ⟨hc, hac⟩))
      · exact .inr (((hC.isChain.total hc ha).elim id
          fun h => (h.eq_or_lt.resolve_right hac).ge).trans haz.le)
    exact hzx.not_ge (hle ⟨hz, haz⟩)
  · refine .inl (hC.isMax_of_isGreatest ⟨ha, fun c hc => ?_⟩)
    exact (hC.isChain.total hc ha).elim id fun hac => (hac.eq_or_lt.resolve_right
      fun hlt => h ⟨c, hc, hlt⟩).ge

/-- A finite chain from a minimal to a maximal element is a maximal chain exactly when it is
saturated: any two of its elements with no element of the chain strictly between them are related
by `⋖`. -/
theorem IsChain.isMaxChain_iff_covBy {C : Set α} (hC : IsChain (· ≤ ·) C) (hfin : C.Finite)
    (ha : a ∈ C) (hb : b ∈ C) (hamin : IsMin a) (hbmax : IsMax b) :
    IsMaxChain (· ≤ ·) C ↔
      ∀ x ∈ C, ∀ y ∈ C, x < y → (∀ z ∈ C, x < z → ¬z < y) → x ⋖ y := by
  refine ⟨fun h x hx y hy hxy hxy' => ?_, fun h => isMaxChain_le_iff_forall.2 ⟨hC, fun z hz => ?_⟩⟩
  · -- `x ⋖ y` holds in the chain, and covers in a maximal chain are covers of the whole order
    exact Flag.coe_covBy_coe (s := .ofIsMaxChain C h) (a := ⟨x, hx⟩) (b := ⟨y, hy⟩) |>.2
      ⟨hxy, fun z hxz hzy => hxy' z z.property hxz hzy⟩
  · -- otherwise `z` lies strictly between two consecutive elements `x`, `y` of the chain
    by_contra hzC
    have hlt {c : α} (hc : c ∈ C) (h : c ≤ z) : c < z := h.lt_of_ne (ne_of_mem_of_not_mem hc hzC)
    have hgt {c : α} (hc : c ∈ C) (h : z ≤ c) : z < c := h.lt_of_ne' (ne_of_mem_of_not_mem hc hzC)
    obtain ⟨x, ⟨hx, hxz⟩, hxmax⟩ := (hC.mono (sep_subset C (· ≤ z))).exists_isGreatest
      (hfin.sep _) ⟨a, ha, (hz a ha).elim (fun h => hamin h) id⟩
    obtain ⟨y, ⟨hy, hzy⟩, hymin⟩ := (hC.mono (sep_subset C (z ≤ ·))).exists_isLeast
      (hfin.sep _) ⟨b, hb, (hz b hb).elim id fun h => hbmax h⟩
    refine (h x hx y hy (hxz.trans_lt (hgt hy hzy)) fun c hc hxc hcy => ?_).2
      (hlt hx hxz) (hgt hy hzy)
    rcases hz c hc with h | h
    · exact hcy.not_ge (hymin ⟨hc, h⟩)
    · exact hxc.not_ge (hxmax ⟨hc, h⟩)

/-- A finite chain with least element `a` and greatest element `b` is a maximal chain of `[a, b]`
exactly when it is saturated: any two of its elements with no element of the chain strictly between
them are related by `⋖`. -/
theorem IsChain.isMaxChain_Icc_iff_covBy {C : Finset α} (hC : IsChain (· ≤ ·) (C : Set α))
    (ha : a ∈ C) (hb : b ∈ C) (hCab : ∀ x ∈ C, a ≤ x ∧ x ≤ b) :
    IsMaxChain (· ≤ ·) {x : Icc a b | (x : α) ∈ C} ↔
      ∀ x ∈ C, ∀ y ∈ C, x < y → (∀ z ∈ C, x < z → ¬z < y) → x ⋖ y := by
  have hab : a ≤ b := (hCab b hb).1
  rw [IsChain.isMaxChain_iff_covBy (C := {x : Icc a b | (x : α) ∈ C})
    (a := ⟨a, left_mem_Icc.2 hab⟩) (b := ⟨b, right_mem_Icc.2 hab⟩)
    (fun x hx y hy _ => hC.total hx hy) (C.finite_toSet.preimage Subtype.val_injective.injOn)
    ha hb (fun x _ => x.property.1) (fun x _ => x.property.2)]
  refine ⟨fun h x hx y hy hxy hxy' => ?_, fun h x hx y hy hxy hxy' => ?_⟩
  · exact OrdConnected.coe_covBy_coe.2 (h ⟨x, hCab x hx⟩ hx ⟨y, hCab y hy⟩ hy hxy
      fun z hz => hxy' z hz)
  · exact OrdConnected.coe_covBy_coe.1 (h x hx y hy hxy fun z hz => hxy' ⟨z, hCab z hz⟩ hz)

/-- If `s ⋖ t`, a maximal chain of `Set.Iic s` becomes a maximal chain of `Set.Iic t` when `t` is
added to it. -/
theorem IsMaxChain.insert_image_inclusion {s t : α} (hst : s ⋖ t) {C : Set (Iic s)}
    (hC : IsMaxChain (· ≤ ·) C) :
    IsMaxChain (· ≤ ·)
      (insert (⟨t, le_rfl⟩ : Iic t) (inclusion (Iic_subset_Iic.2 hst.le) '' C)) := by
  have hsC : (⟨s, le_rfl⟩ : Iic s) ∈ C := hC.top_mem
  refine isMaxChain_le_iff_forall.2 ⟨IsChain.insert ?_ fun y _ _ => .inr y.property, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
    exact hC.isChain.total hx hy
  · by_cases hxs : (x : α) ≤ s
    · exact .inr ⟨⟨x, hxs⟩, (isMaxChain_le_iff_forall.1 hC).2 _ fun y hy =>
        hx _ (.inr ⟨y, hy, rfl⟩), rfl⟩
    · have hsx : s ≤ x := (hx _ (.inr ⟨_, hsC, rfl⟩)).resolve_left hxs
      exact .inl (Subtype.ext
        ((hst.eq_or_eq hsx x.property).resolve_left fun h => hxs h.le))

end PartialOrder
