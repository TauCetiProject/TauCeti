/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.Cover
public import Mathlib.Order.Grade
public import Mathlib.Order.Interval.Set.OrdConnected

import Mathlib.Order.Lattice.Nat

/-!
# Gluing, images and endpoints of order-connected sets

In a linear order, the part of an order-connected set `s` at or below a point `p` and the part of
an order-connected set `t` above `p` glue to an order-connected set, provided `p` lies in both sets
whenever both parts are nonempty. This complements Mathlib's `Set.OrdConnected.inter`, which
intersects order-connected sets; the union of two order-connected sets is order connected only
when nothing between them is missing, and the condition at `p` closes the possible gap at the join.
In particular two order-connected sets that meet have an order-connected union, and so does a
finite sequence of order-connected sets each meeting the next; two that do not meet lie one
entirely below the other. These facts are what make intersection graphs of order-connected sets
(interval graphs) chordal, with comparability graphs as complements.

An order embedding whose range is order-connected, such as the inclusion of `ℝ` in `EReal`, maps
order-connected sets to order-connected sets, and it maps each closed interval `[a, b]` bijectively
onto the interval between the images of `a` and `b`, so the two have equally many elements. A
function `f` nondecreasing on an order-connected set that maps each closed interval `[c, d]` with
ends in the set onto `[f c, f d]` also has order-connected image. If `f` maps each such `[c, d]`
bijectively onto `[f c, f d]`, then it is strictly increasing on the set, and the image of the set
is order-connected iff the set is. From any point of an order-connected set, one can move
up to its least upper bound or down to its greatest lower bound while remaining in the set, though
the bound itself need not belong to the set. In a complete linear order this gives every point
strictly between its infimum and its supremum. Mathlib's
`IsConnected.Ioo_csInf_csSup_subset` is the topological, conditionally complete form of this.
In any preorder, the covering relation of an order-connected set is that of the ambient order. Hence
an order-connected set, for instance an interval, inherits any grading of the ambient order.

An order-connected set in a product `α × β` contains, with any two points `a ≤ b`, the corner
`(b.1, a.2)` of the rectangle they span. So one can go from `a` to `b` inside the set by changing
one coordinate at a time, and a function on the set that weakly increases in each coordinate
separately is monotone.

For a family of order-connected sets and points `a ≤ b ≤ c ≤ d`, counting the members by which of
the points they contain gives an inclusion–exclusion identity: this is how the rectangle measure of
a persistence module counts the bars crossing a rectangle.

## Main results

* `Set.OrdConnected.inter_Iic_union_inter_Ioi`: gluing `s ∩ Iic p` to `t ∩ Ioi p`.
* `Set.OrdConnected.union`, `Set.ordConnected_biUnion_le`: the union of two order-connected sets
  that meet, and of a finite sequence of them each meeting the next, is order-connected.
* `Set.OrdConnected.forall_lt_or_forall_gt_of_disjoint`: of two disjoint order-connected sets, one
  lies entirely below the other.
* `Set.OrdConnected.subset_Icc_of_notMem`: an order-connected set which contains a point of `[a, b]`
  but neither endpoint lies in `[a, b]`.
* `OrderEmbedding.ordConnected_image`: images under an order embedding with order-connected range.
* `Set.OrdConnected.coe_covBy_coe`: elements of an order-connected set cover each other in the
  set exactly when they do in the ambient order.
* `Set.OrdConnected.apply_le_apply_of_le`: a function on an order-connected set in a product that
  weakly increases in each coordinate separately is monotone.
* `OrderEmbedding.ncard_Icc_apply`: an order embedding with order-connected range preserves
  the cardinality of closed intervals.
* `MonotoneOn.ordConnected_image_of_forall_surjOn_Icc`: images of order-connected sets under
  nondecreasing functions that map closed intervals onto closed intervals.
* `Set.strictMonoOn_of_forall_bijOn_Icc` and `Set.ordConnected_image_iff_of_forall_bijOn_Icc`: a
  function that maps closed intervals `[c, d]` bijectively onto `[f c, f d]` is strictly increasing,
  and the image of a set under it is order-connected iff the set is.
* `Set.OrdConnected.Ico_subset_of_isLUB`, `Set.OrdConnected.Ioc_subset_of_isGLB`:
  half-open intervals from a member to the supremum or infimum.
* `Set.OrdConnected.eq_Ici_of_isLeast`, `Set.OrdConnected.eq_Iic_of_isGreatest`: an order-connected
  set with a least element that is not bounded above is a half-line, and dually.
* `Set.OrdConnected.Ioo_sInf_sSup_subset`: `Ioo (sInf s) (sSup s) ⊆ s`.
* `Set.OrdConnected.instGradeOrder`, `Set.Iic.instGradeMinOrder`, `Set.Ici.instGradeMaxOrder`: the
  gradings of order-connected sets, principal ideals and principal filters by the ambient grade.
* `Set.OrdConnected.mem_and_add_mem_of_forall_exists`,
  `Set.OrdConnected.add_mem_of_forall_exists`: translates by `ε` lie in order-connected sets
  `s` and `t` whose points `x` have points `y` of the other set with `y ≤ x + ε`, or with
  `x ≤ y + ε`, as stated in each lemma.
* `Set.encard_mem_mem_notMem_notMem_add`: inclusion–exclusion for the members of a family of
  order-connected sets containing given points `a ≤ b ≤ c ≤ d`.
-/

public section

/-- In an order-connected set, one element covers another exactly when it does so in the ambient
order. -/
@[simp, norm_cast, to_dual self]
theorem Set.OrdConnected.coe_covBy_coe {α : Type*} [Preorder α] {s : Set α}
    [hs : s.OrdConnected] {a b : s} : (a : α) ⋖ b ↔ a ⋖ b :=
  Set.OrdConnected.apply_covBy_apply_iff (OrderEmbedding.subtype (· ∈ s)) (by simpa using hs)

/-- With two points `a ≤ b`, an order-connected set in a product contains the point with the first
coordinate of `b` and the second coordinate of `a`. -/
theorem Set.OrdConnected.mk_mem_of_le {α β : Type*} [Preorder α] [Preorder β] {s : Set (α × β)}
    (hs : s.OrdConnected) {a b : α × β} (ha : a ∈ s) (hb : b ∈ s) (hab : a ≤ b) :
    (b.1, a.2) ∈ s :=
  hs.out ha hb ⟨⟨hab.1, le_rfl⟩, ⟨le_rfl, hab.2⟩⟩

/-- Let the injection `p` into a product identify its domain with an order-connected set. If `g`
weakly increases whenever one coordinate of `p` is fixed and the other strictly increases, then
`g a ≤ g b` for all `p a ≤ p b`. -/
theorem Set.OrdConnected.apply_le_apply_of_le {ι α β σ : Type*} [PartialOrder α] [PartialOrder β]
    [Preorder σ] {p : ι → α × β} (hpc : (Set.range p).OrdConnected) (hp : Function.Injective p)
    {g : ι → σ} (h₂ : ∀ c d, (p c).1 = (p d).1 → (p c).2 < (p d).2 → g c ≤ g d)
    (h₁ : ∀ c d, (p c).2 = (p d).2 → (p c).1 < (p d).1 → g c ≤ g d) {a b : ι}
    (hab : p a ≤ p b) : g a ≤ g b := by
  -- Pass through the point with the first coordinate of `p b` and the second coordinate of `p a`.
  obtain ⟨c, hc⟩ := hpc.mk_mem_of_le (Set.mem_range_self a) (Set.mem_range_self b) hab
  trans g c
  · obtain h | h := hab.1.eq_or_lt
    · exact (congrArg g (hp (by rw [hc, ← h]) : a = c)).le
    · exact h₁ a c (by rw [hc]) (by rwa [hc])
  · obtain h | h := hab.2.eq_or_lt
    · exact (congrArg g (hp (by rw [hc, h]) : c = b)).le
    · exact h₂ c b (by rw [hc]) (by rwa [hc])

namespace Set

variable {α : Type*} [LinearOrder α] {s t : Set α} {p : α}

/-- Let `s` and `t` be order-connected sets in a linear order, and suppose that `p` lies in both
`s` and `t` whenever `s` has a point at or below `p` and `t` has a point above `p`. Then gluing
the part of `s` at or below `p` to the part of `t` above `p` gives an order-connected set.

The condition at `p` cannot be dropped: in `ℕ`, `s = {0}`, `t = {2}` and `p = 1` glue to
`{0, 2}`. -/
theorem OrdConnected.inter_Iic_union_inter_Ioi (hs : s.OrdConnected) (ht : t.OrdConnected)
    (hp : (s ∩ Iic p).Nonempty → (t ∩ Ioi p).Nonempty → p ∈ s ∩ t) :
    (s ∩ Iic p ∪ t ∩ Ioi p).OrdConnected := by
  refine ⟨?_⟩
  rintro i (⟨his, hip⟩ | ⟨hit, hpi⟩) k (⟨hks, hkp⟩ | ⟨hkt, hpk⟩) j ⟨hij, hjk⟩
  · exact Or.inl ⟨hs.out his hks ⟨hij, hjk⟩, hjk.trans hkp⟩
  · obtain ⟨hps, hpt⟩ := hp ⟨i, his, hip⟩ ⟨k, hkt, hpk⟩
    rcases le_or_gt j p with hjp | hpj
    · exact Or.inl ⟨hs.out his hps ⟨hij, hjp⟩, hjp⟩
    · exact Or.inr ⟨ht.out hpt hkt ⟨hpj.le, hjk⟩, hpj⟩
  · exact absurd (hij.trans hjk) (hkp.trans_lt hpi).not_ge
  · exact Or.inr ⟨ht.out hit hkt ⟨hij, hjk⟩, hpi.trans_le hij⟩

/-- In a linear order, the union of two order-connected sets that meet is order-connected. -/
theorem OrdConnected.union (hs : s.OrdConnected) (ht : t.OrdConnected) (hst : (s ∩ t).Nonempty) :
    (s ∪ t).OrdConnected := by
  obtain ⟨x, hxs, hxt⟩ := hst
  refine ordConnected_of_uIcc_subset_left (x := x) fun y hy ↦ ?_
  rcases hy with hy | hy
  · exact (hs.uIcc_subset hxs hy).trans subset_union_left
  · exact (ht.uIcc_subset hxt hy).trans subset_union_right

/-- In a linear order, the union of a finite sequence `s 0, …, s n` of order-connected sets, each
of which meets the next, is order-connected. -/
theorem ordConnected_biUnion_le {s : ℕ → Set α} {n : ℕ} (hs : ∀ i ≤ n, (s i).OrdConnected)
    (h : ∀ i < n, (s i ∩ s (i + 1)).Nonempty) : (⋃ i ≤ n, s i).OrdConnected := by
  induction n with
  | zero => simpa using hs 0 le_rfl
  | succ n ih =>
    rw [biUnion_le_succ]
    refine (ih (fun i hi ↦ hs i (by lia)) fun i hi ↦ h i (by lia)).union (hs _ le_rfl) ?_
    obtain ⟨x, hx, hx'⟩ := h n n.lt_succ_self
    exact ⟨x, mem_iUnion₂.2 ⟨n, le_rfl, hx⟩, hx'⟩

/-- In a linear order, of two disjoint order-connected sets one lies entirely below the other. -/
theorem OrdConnected.forall_lt_or_forall_gt_of_disjoint (hs : s.OrdConnected)
    (ht : t.OrdConnected) (hst : Disjoint s t) :
    (∀ x ∈ s, ∀ y ∈ t, x < y) ∨ ∀ x ∈ s, ∀ y ∈ t, y < x := by
  refine or_iff_not_imp_left.2 fun h x hx y hy ↦ ?_
  push Not at h
  obtain ⟨a, ha, b, hb, hba⟩ := h
  by_contra! hxy
  rcases le_or_gt b x with hbx | hxb
  · exact disjoint_left.1 hst hx (ht.out hb hy ⟨hbx, hxy⟩)
  · exact disjoint_left.1 hst (hs.out hx ha ⟨hxb.le, hba⟩) hb

/-- In a linear order, an order-connected set which contains a point of `[a, b]` but neither `a` nor
`b` lies in `[a, b]`. -/
theorem OrdConnected.subset_Icc_of_notMem (hs : s.OrdConnected) {a b x : α} (ha : a ∉ s)
    (hb : b ∉ s) (hx : x ∈ s) (hxab : x ∈ Icc a b) : s ⊆ Icc a b := fun _ hy ↦
  ⟨le_of_not_gt fun h ↦ ha (hs.out hy hx ⟨h.le, hxab.1⟩),
    le_of_not_gt fun h ↦ hb (hs.out hx hy ⟨hxab.2, h.le⟩)⟩

/-- An order-connected set contains the interval from any member up to, but excluding,
its least upper bound. -/
theorem OrdConnected.Ico_subset_of_isLUB (hs : s.OrdConnected) {a b : α}
    (ha : a ∈ s) (hb : IsLUB s b) : Ico a b ⊆ s := by
  intro x hx
  obtain ⟨c, hc, hxc⟩ := (lt_isLUB_iff hb).1 hx.2
  exact hs.out ha hc ⟨hx.1, hxc.le⟩

/-- An order-connected set contains the interval from any member down to, but excluding,
its greatest lower bound. -/
theorem OrdConnected.Ioc_subset_of_isGLB (hs : s.OrdConnected) {a b : α}
    (hb : b ∈ s) (ha : IsGLB s a) : Ioc a b ⊆ s :=
  fun _ hx ↦ hs.dual.Ico_subset_of_isLUB (a := OrderDual.toDual b) hb ha ⟨hx.2, hx.1⟩

/-- An order-connected set with least element `a` that is not bounded above is `[a, ∞)`. -/
theorem OrdConnected.eq_Ici_of_isLeast (hs : s.OrdConnected) {a : α} (ha : IsLeast s a)
    (hb : ¬BddAbove s) : s = Ici a :=
  Subset.antisymm ha.2 fun x hx ↦
    let ⟨_, hy, hxy⟩ := not_bddAbove_iff.1 hb x
    hs.out ha.1 hy ⟨hx, hxy.le⟩

/-- An order-connected set with greatest element `a` that is not bounded below is `(-∞, a]`. -/
theorem OrdConnected.eq_Iic_of_isGreatest (hs : s.OrdConnected) {a : α} (ha : IsGreatest s a)
    (hb : ¬BddBelow s) : s = Iic a :=
  hs.dual.eq_Ici_of_isLeast (a := OrderDual.toDual a) ha hb

/-- In a complete linear order, an order-connected set contains every point strictly between its
infimum and its supremum. -/
theorem OrdConnected.Ioo_sInf_sSup_subset {α : Type*} [CompleteLinearOrder α] {s : Set α}
    (hs : s.OrdConnected) : Ioo (sInf s) (sSup s) ⊆ s := fun _ hx ↦
  let ⟨_, hy, hyx⟩ := sInf_lt_iff.1 hx.1
  hs.Ico_subset_of_isLUB hy (isLUB_sSup s) ⟨hyx.le, hx.2⟩

section Grade

variable {𝕆 α : Type*} [Preorder 𝕆] [Preorder α]

/-- An order-connected set, for instance an interval, inherits the grading of its ambient order. -/
instance OrdConnected.instGradeOrder [GradeOrder 𝕆 α] (S : Set α) [S.OrdConnected] :
    GradeOrder 𝕆 S :=
  .liftRight Subtype.val (Subtype.val_strictMono _) fun _ _ ↦ OrdConnected.coe_covBy_coe.2

/-- The grade of an element of an order-connected set is its grade in the ambient order. -/
@[simp, norm_cast]
theorem OrdConnected.grade_coe [GradeOrder 𝕆 α] {S : Set α} [S.OrdConnected] (a : S) :
    grade 𝕆 (a : α) = grade 𝕆 a := (rfl)

/-- An element of a principal ideal is minimal there exactly when it is minimal in the whole
order. -/
@[to_dual (attr := simp) /-- An element of a principal filter is maximal there exactly when it is
maximal in the whole order. -/]
theorem Iic.isMin_coe {t : α} {a : Iic t} : IsMin (a : α) ↔ IsMin a :=
  ⟨fun h _ hb ↦ h hb, fun h b hb ↦ h (b := ⟨b, hb.trans a.property⟩) hb⟩

/-- A principal ideal inherits a grading in which minimal elements have minimal grades. -/
@[to_dual /-- A principal filter inherits a grading in which maximal elements have maximal
grades. -/]
instance Iic.instGradeMinOrder [GradeMinOrder 𝕆 α] (t : α) : GradeMinOrder 𝕆 (Iic t) :=
  .liftRight Subtype.val (Subtype.val_strictMono _) (fun _ _ ↦ OrdConnected.coe_covBy_coe.2)
    fun _ ↦ Iic.isMin_coe.2

end Grade

/-- Let `s` and `t` be order-connected, suppose that every `x ∈ s` has some `y ∈ t` with
`y ≤ x + ε`, and that every `x ∈ t` has some `y ∈ s` with `x ≤ y + ε`. If `x ≤ y`, `x ∈ s` and
`y + ε ∈ t`, then `y ∈ s` and `x + ε ∈ t`. For sets of reals, this makes the partial identities
`s_x → t_{x+ε}` between interval modules natural in `x`. -/
theorem OrdConnected.mem_and_add_mem_of_forall_exists {α : Type*} [Add α] [Preorder α]
    [AddRightMono α] [AddRightReflectLE α] {s t : Set α} {ε : α} (hs : s.OrdConnected)
    (ht : t.OrdConnected) (h₁ : ∀ x ∈ s, ∃ y ∈ t, y ≤ x + ε) (h₂ : ∀ x ∈ t, ∃ y ∈ s, x ≤ y + ε)
    {x y : α} (hxy : x ≤ y) (hx : x ∈ s) (hy : y + ε ∈ t) : y ∈ s ∧ x + ε ∈ t := by
  obtain ⟨u, hu, hyu⟩ := h₂ _ hy
  obtain ⟨v, hv, hvx⟩ := h₁ _ hx
  exact ⟨hs.out hx hu ⟨hxy, (add_le_add_iff_right ε).1 hyu⟩,
    ht.out hv hy ⟨hvx, (add_le_add_iff_right ε).2 hxy⟩⟩

/-- Let `t` be order-connected, and suppose that every `x ∈ s` has some `y ∈ t` with `y ≤ x + ε`
and some `z ∈ t` with `x ≤ z + ε`. If `x ∈ s` and `x + ε + ε ∈ s`, then `x + ε ∈ t`. For sets of
reals, this makes the composite partial identity `s_x → t_{x+ε} → s_{x+2ε}` of interval modules
the structure map of the interval module of `s`. -/
theorem OrdConnected.add_mem_of_forall_exists {α : Type*} [Add α] [Preorder α]
    [AddRightMono α] [AddRightReflectLE α] {s t : Set α} {ε : α} (ht : t.OrdConnected)
    (h₁ : ∀ x ∈ s, ∃ y ∈ t, y ≤ x + ε) (h₂ : ∀ x ∈ s, ∃ y ∈ t, x ≤ y + ε) {x : α}
    (hx : x ∈ s) (hx' : x + ε + ε ∈ s) : x + ε ∈ t := by
  obtain ⟨u, hu, hux⟩ := h₁ _ hx
  obtain ⟨v, hv, hxv⟩ := h₂ _ hx'
  exact ht.out hu hv ⟨hux, (add_le_add_iff_right ε).1 hxv⟩

/-- Inclusion–exclusion for a family of order-connected sets and points `a ≤ b ≤ c ≤ d`: the
members containing `b` and `c` split into those containing `a` and `c`, those containing `b` and
`d`, and those containing neither `a` nor `d`; the first two kinds overlap in the members
containing `a` and `d`. -/
theorem encard_mem_mem_notMem_notMem_add {ι α : Type*} [Preorder α] {J : ι → Set α}
    (hJ : ∀ j, (J j).OrdConnected) {a b c d : α} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    {j | b ∈ J j ∧ c ∈ J j ∧ a ∉ J j ∧ d ∉ J j}.encard +
        ({j | a ∈ J j ∧ c ∈ J j}.encard + {j | b ∈ J j ∧ d ∈ J j}.encard) =
      {j | b ∈ J j ∧ c ∈ J j}.encard + {j | a ∈ J j ∧ d ∈ J j}.encard := by
  have hsub : {j | a ∈ J j ∧ c ∈ J j} ∪ {j | b ∈ J j ∧ d ∈ J j} ⊆ {j | b ∈ J j ∧ c ∈ J j} := by
    rintro j (⟨ha, hc⟩ | ⟨hb, hd⟩)
    · exact ⟨(hJ j).out ha hc ⟨hab, hbc⟩, hc⟩
    · exact ⟨hb, (hJ j).out hb hd ⟨hbc, hcd⟩⟩
  have hdiff : {j | b ∈ J j ∧ c ∈ J j} \ ({j | a ∈ J j ∧ c ∈ J j} ∪ {j | b ∈ J j ∧ d ∈ J j}) =
      {j | b ∈ J j ∧ c ∈ J j ∧ a ∉ J j ∧ d ∉ J j} := by
    ext j
    simp only [mem_sdiff, mem_union, mem_ofPred_eq]
    tauto
  have hinter : {j | a ∈ J j ∧ c ∈ J j} ∩ {j | b ∈ J j ∧ d ∈ J j} = {j | a ∈ J j ∧ d ∈ J j} := by
    ext j
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨h.1.1, h.2.2⟩, fun h ↦ ⟨⟨h.1, (hJ j).out h.1 h.2 ⟨hab.trans hbc, hcd⟩⟩,
      (hJ j).out h.1 h.2 ⟨hab, hbc.trans hcd⟩, h.2⟩⟩
  rw [← encard_union_add_encard_inter, hinter, ← add_assoc, ← hdiff,
    encard_sdiff_add_encard_of_subset hsub]

end Set

namespace OrderEmbedding

/-- An order embedding whose range is order-connected maps order-connected sets to
order-connected sets. -/
theorem ordConnected_image {α β : Type*} [Preorder α] [Preorder β] (e : α ↪o β)
    (he : (Set.range e).OrdConnected) {s : Set α} (hs : s.OrdConnected) :
    (e '' s).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ z hz
  obtain ⟨w, rfl⟩ := he.out ⟨x, rfl⟩ ⟨y, rfl⟩ hz
  exact ⟨w, hs.out hx hy ⟨e.le_iff_le.1 hz.1, e.le_iff_le.1 hz.2⟩, rfl⟩

/-- If an order embedding `f` has order-connected range, then the interval `[f a, f b]` has as many
elements as `[a, b]`. -/
theorem ncard_Icc_apply {α β : Type*} [Preorder α] [Preorder β] (f : α ↪o β)
    (hf : (Set.range f).OrdConnected) (a b : α) :
    (Set.Icc (f a) (f b)).ncard = (Set.Icc a b).ncard := by
  rw [← f.image_Icc hf, Set.ncard_image_of_injective _ f.injective]

end OrderEmbedding

namespace MonotoneOn

open Set

/-- If `f` is nondecreasing on an order-connected set `s` and maps every closed interval `[c, d]`
with `c < d` in `s` onto `[f c, f d]`, then `f '' s` is order-connected. -/
theorem ordConnected_image_of_forall_surjOn_Icc {α β : Type*} [LinearOrder α] [PartialOrder β]
    {f : α → β} {s : Set α} (hf : MonotoneOn f s)
    (h : ∀ c ∈ s, ∀ d ∈ s, c < d → SurjOn f (Icc c d) (Icc (f c) (f d))) (hs : s.OrdConnected) :
    (f '' s).OrdConnected := by
  refine ⟨?_⟩
  rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ y hy
  rcases lt_or_ge c d with hcd | hdc
  · exact image_mono (hs.out hc hd) (h c hc d hd hcd hy)
  · exact ⟨c, hc, hy.1.antisymm (hy.2.trans (hf hd hc hdc))⟩

end MonotoneOn

namespace Set

/-- If `f` maps every closed interval `[c, d]` with `c < d` in `s` bijectively onto `[f c, f d]`,
then `f` is strictly increasing on `s`. -/
theorem strictMonoOn_of_forall_bijOn_Icc {α β : Type*} [Preorder α] [PartialOrder β] {f : α → β}
    {s : Set α} (h : ∀ c ∈ s, ∀ d ∈ s, c < d → BijOn f (Icc c d) (Icc (f c) (f d))) :
    StrictMonoOn f s := fun c hc d hd hcd ↦
  have hbij := h c hc d hd hcd
  (hbij.mapsTo (left_mem_Icc.2 hcd.le)).2.lt_of_ne fun e ↦
    hcd.ne (hbij.injOn (left_mem_Icc.2 hcd.le) (right_mem_Icc.2 hcd.le) e)

/-- If `f` maps every closed interval `[c, d]` with `c < d` in `s` bijectively onto `[f c, f d]`,
then `f '' s` is order-connected iff `s` is. -/
theorem ordConnected_image_iff_of_forall_bijOn_Icc {α β : Type*} [LinearOrder α] [PartialOrder β]
    {f : α → β} {s : Set α}
    (h : ∀ c ∈ s, ∀ d ∈ s, c < d → BijOn f (Icc c d) (Icc (f c) (f d))) :
    (f '' s).OrdConnected ↔ s.OrdConnected := by
  have hf := strictMonoOn_of_forall_bijOn_Icc h
  refine ⟨fun hs ↦ ⟨fun c hc d hd x hx ↦ ?_⟩,
    hf.monotoneOn.ordConnected_image_of_forall_surjOn_Icc
      fun c hc d hd hcd ↦ (h c hc d hd hcd).surjOn⟩
  rcases (hx.1.trans hx.2).eq_or_lt with rfl | hcd
  · rwa [← le_antisymm hx.1 hx.2]
  have hbij := h c hc d hd hcd
  have hfx := hbij.mapsTo hx
  obtain ⟨y, hy, hyx⟩ := hs.out (mem_image_of_mem f hc) (mem_image_of_mem f hd) hfx
  rw [← hyx] at hfx
  rwa [← hbij.injOn ⟨(hf.le_iff_le hc hy).1 hfx.1, (hf.le_iff_le hy hd).1 hfx.2⟩ hx hyx]

end Set
