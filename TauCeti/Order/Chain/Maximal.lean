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
* `IsMaxChain.preimage_val_Ici`, `IsMaxChain.preimage_val_Iic`: a maximal chain is a maximal chain
  of the elements above its least element, and dually.
* `IsChain.isMaxChain_iff_covBy`: a finite chain from a minimal to a maximal element is maximal
  exactly when it is saturated.
* `IsChain.isMaxChain_Icc_iff_covBy`: a finite chain from `a` to `b` is a maximal chain of `[a, b]`
  exactly when it is saturated.
* `IsMaxChain.image_val_union_image_val`: a maximal chain of `Set.Iic t` and a maximal chain of
  `Set.Ici t` together form a maximal chain.
* `IsMaxChain.isMin_or_exists_covBy`, `IsMaxChain.isMax_or_exists_covBy`: an element of a finite
  maximal chain is minimal or covers an element of the chain, and dually.
* `IsMaxChain.forall_lt_and_forall_gt_iff`: the elements that can take the place of a member `a` of
  a maximal chain are those above every member below `a` and below every member above `a`.
* `IsChain.forall_lt_imp_lt_iff_of_covBy`, `IsChain.forall_gt_imp_gt_iff_of_covBy`: if `b` covers a
  member `a` of a chain, only `a` has to be compared to be above every member below `b`, and dually.
* `IsChain.setOfPred_forall_lt_and_forall_gt_eq_Ioo` and its variants with `Set.Iio`, `Set.Ioi` and
  `Set.univ`: the elements above everything in a chain below `y` and below everything in it above
  `y` form the interval between the neighbours of `y`, or a ray or the whole order if `y` is minimal
  or maximal.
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

/-- A maximal chain with least element `a` is a maximal chain of the elements above `a`. -/
theorem IsMaxChain.preimage_val_Ici (hC : IsMaxChain (· ≤ ·) C) (ha : IsLeast C a) :
    IsMaxChain (· ≤ ·) (Subtype.val ⁻¹' C : Set (Ici a)) :=
  isMaxChain_le_iff_forall.2 ⟨fun _ hx _ hy hxy => hC.1 hx hy (Subtype.val_injective.ne hxy),
    fun _ hx => (isMaxChain_le_iff_forall.1 hC).2 _ fun y hy => hx ⟨y, ha.2 hy⟩ hy⟩

/-- A maximal chain with greatest element `a` is a maximal chain of the elements below `a`. -/
theorem IsMaxChain.preimage_val_Iic (hC : IsMaxChain (· ≤ ·) C) (ha : IsGreatest C a) :
    IsMaxChain (· ≤ ·) (Subtype.val ⁻¹' C : Set (Iic a)) :=
  isMaxChain_le_iff_forall.2 ⟨fun _ hx _ hy hxy => hC.1 hx hy (Subtype.val_injective.ne hxy),
    fun _ hx => (isMaxChain_le_iff_forall.1 hC).2 _ fun y hy => hx ⟨y, ha.2 hy⟩ hy⟩

/-- If `b` covers an element `a` of a chain, then an element lies above everything in the chain
below `b` if and only if it lies above `a`. -/
theorem IsChain.forall_lt_imp_lt_iff_of_covBy (hC : IsChain (· ≤ ·) C) {b w : α} (ha : a ∈ C)
    (hab : a ⋖ b) : (∀ c ∈ C, c < b → c < w) ↔ a < w := by
  refine ⟨fun h => h a ha hab.lt, fun h c hc hcb => lt_of_le_of_lt ?_ h⟩
  by_contra hca
  exact hab.2 (hC.lt_of_not_ge hc ha hca) hcb

/-- If `a` is covered by an element `b` of a chain, then an element lies below everything in the
chain above `a` if and only if it lies below `b`. -/
theorem IsChain.forall_gt_imp_gt_iff_of_covBy (hC : IsChain (· ≤ ·) C) {b w : α} (hb : b ∈ C)
    (hab : a ⋖ b) : (∀ c ∈ C, a < c → w < c) ↔ w < b := by
  refine ⟨fun h => h b hb hab.lt, fun h c hc hac => lt_of_lt_of_le h ?_⟩
  by_contra hbc
  exact hab.2 hac (hC.lt_of_not_ge hb hc hbc)

/-- Let `x ⋖ y ⋖ z` with `x` and `z` in a chain. The elements above everything in the chain below
`y` and below everything in the chain above `y` are those strictly between `x` and `z`. -/
theorem IsChain.setOfPred_forall_lt_and_forall_gt_eq_Ioo (hC : IsChain (· ≤ ·) C) {x y z : α}
    (hx : x ∈ C) (hz : z ∈ C) (hxy : x ⋖ y) (hyz : y ⋖ z) :
    {w | (∀ c ∈ C, c < y → c < w) ∧ ∀ c ∈ C, y < c → w < c} = Ioo x z := by
  ext w
  exact and_congr (hC.forall_lt_imp_lt_iff_of_covBy hx hxy)
    (hC.forall_gt_imp_gt_iff_of_covBy hz hyz)

/-- Let `y` be minimal and covered by an element `z` of a chain. The elements above everything in
the chain below `y` and below everything in the chain above `y` are those below `z`. -/
theorem IsChain.setOfPred_forall_lt_and_forall_gt_eq_Iio (hC : IsChain (· ≤ ·) C) {y z : α}
    (hy : IsMin y) (hz : z ∈ C) (hyz : y ⋖ z) :
    {w | (∀ c ∈ C, c < y → c < w) ∧ ∀ c ∈ C, y < c → w < c} = Iio z := by
  ext w
  exact (and_iff_right fun _ _ hcy => absurd hcy hy.not_lt).trans
    (hC.forall_gt_imp_gt_iff_of_covBy hz hyz)

/-- Let `y` be maximal and cover an element `x` of a chain. The elements above everything in the
chain below `y` and below everything in the chain above `y` are those above `x`. -/
theorem IsChain.setOfPred_forall_lt_and_forall_gt_eq_Ioi (hC : IsChain (· ≤ ·) C) {x y : α}
    (hy : IsMax y) (hx : x ∈ C) (hxy : x ⋖ y) :
    {w | (∀ c ∈ C, c < y → c < w) ∧ ∀ c ∈ C, y < c → w < c} = Ioi x := by
  ext w
  exact (and_iff_left fun _ _ hyc => absurd hyc hy.not_lt).trans
    (hC.forall_lt_imp_lt_iff_of_covBy hx hxy)

/-- If `y` is both minimal and maximal, then every element lies above everything in `C` below `y`
and below everything in `C` above `y`, for any set `C`. -/
theorem IsMin.setOfPred_forall_lt_and_forall_gt_eq_univ {y : α} (hy : IsMin y) (hy' : IsMax y)
    (C : Set α) : {w | (∀ c ∈ C, c < y → c < w) ∧ ∀ c ∈ C, y < c → w < c} = univ :=
  eq_univ_of_forall fun _ =>
    ⟨fun _ _ hcy => absurd hcy hy.not_lt, fun _ _ hyc => absurd hyc hy'.not_lt⟩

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
  let s : Flag α := .ofIsMaxChain C hC
  have : Finite s := hfin.to_subtype
  refine (em (IsMin (⟨a, ha⟩ : s))).imp Flag.isMin_coe.2 fun h => ?_
  obtain ⟨x, hx⟩ := exists_covBy_of_wellFoundedGT h
  exact ⟨x, x.property, Flag.coe_covBy_coe.2 hx⟩

/-- An element of a finite maximal chain is maximal in the whole order or is covered by an element
of the chain. -/
theorem IsMaxChain.isMax_or_exists_covBy {C : Set α} (hC : IsMaxChain (· ≤ ·) C)
    (hfin : C.Finite) (ha : a ∈ C) : IsMax a ∨ ∃ x ∈ C, a ⋖ x := by
  let s : Flag α := .ofIsMaxChain C hC
  have : Finite s := hfin.to_subtype
  refine (em (IsMax (⟨a, ha⟩ : s))).imp Flag.isMax_coe.2 fun h => ?_
  obtain ⟨x, hx⟩ := exists_covBy_of_wellFoundedLT h
  exact ⟨x, x.property, Flag.coe_covBy_coe.2 hx⟩

/-- Let `a` be an element of a maximal chain `C`. An element lies above everything in `C` below `a`
and below everything in `C` above `a` if and only if it can take the place of `a`, that is, if it is
not in `C \ {a}` and is comparable to every element of `C \ {a}`. -/
theorem IsMaxChain.forall_lt_and_forall_gt_iff {C : Set α} (hC : IsMaxChain (· ≤ ·) C)
    (ha : a ∈ C) {w : α} :
    ((∀ c ∈ C, c < a → c < w) ∧ ∀ c ∈ C, a < c → w < c) ↔
      w ∉ C \ {a} ∧ ∀ c ∈ C \ {a}, w ≤ c ∨ c ≤ w := by
  obtain ⟨hchain, hmax⟩ := isMaxChain_le_iff_forall.mp hC
  refine ⟨fun ⟨hlo, hhi⟩ => ⟨fun hw => ?_, fun c hc => ?_⟩, fun ⟨hw, hcomp⟩ => ?_⟩
  · obtain ⟨hwC, hne⟩ := mem_sdiff_singleton.mp hw
    rcases hchain.total hwC ha with h | h
    · exact (hlo w hwC (h.lt_of_ne hne)).false
    · exact (hhi w hwC (h.lt_of_ne' hne)).false
  · obtain ⟨hcC, hne⟩ := mem_sdiff_singleton.mp hc
    rcases hchain.total hcC ha with h | h
    · exact .inr (hlo c hcC (h.lt_of_ne hne)).le
    · exact .inl (hhi c hcC (h.lt_of_ne' hne)).le
  · have mem_of (hwa : w ≤ a ∨ a ≤ w) : w ∈ C := hmax w fun c hc => by
      by_cases hca : c = a
      · exact hca ▸ hwa
      · exact hcomp c (mem_sdiff_singleton.mpr ⟨hc, hca⟩)
    refine ⟨fun c hc hca => ?_, fun c hc hac => ?_⟩
    · have hc' := mem_sdiff_singleton.mpr ⟨hc, hca.ne⟩
      have hne : c ≠ w := ne_of_mem_of_not_mem hc' hw
      refine ((hcomp c hc').resolve_left fun hwc => ?_).lt_of_ne hne
      exact hw (mem_sdiff_singleton.mpr
        ⟨mem_of (.inl (hwc.trans hca.le)), (hwc.trans_lt hca).ne⟩)
    · have hc' := mem_sdiff_singleton.mpr ⟨hc, hac.ne'⟩
      have hne : c ≠ w := ne_of_mem_of_not_mem hc' hw
      refine ((hcomp c hc').resolve_right fun hcw => ?_).lt_of_ne' hne
      exact hw (mem_sdiff_singleton.mpr
        ⟨mem_of (.inr (hac.le.trans hcw)), (hac.trans_le hcw).ne'⟩)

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
