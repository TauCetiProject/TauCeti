/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.Grade
public import Mathlib.Order.Preorder.Chain

import TauCeti.Order.Chain
import TauCeti.Order.Chain.Maximal
import TauCeti.Order.Grade.Height
import TauCeti.Order.KrullDimension

/-!
# Maximal chains of graded posets

In a poset graded by `ℕ` the grade restricts to a bijection from a maximal chain with least element
`a` and greatest element `b` onto the numbers from `grade ℕ a` to `grade ℕ b`. Hence all maximal
chains of an interval `[a, b]` have `grade ℕ b - grade ℕ a + 1` elements, and all maximal chains of
a principal ideal `Set.Iic t` have `grade ℕ t + 1` elements when minimal elements have grade zero.

Conversely the sizes of maximal chains detect gradings. A poset has a grading with minimal elements
in grade zero exactly when, for each `t`, the maximal chains of `Set.Iic t` all have the same finite
number of elements; and all maximal chains of a finite nonempty poset have `n + 1` elements exactly
when it has such a grading in which every maximal element has grade `n`, that is, when it is *graded
of rank `n`*.

## Main results

* `IsMaxChain.ncard_eq_grade_sub_grade_add_one`: the size of a maximal chain in terms of the grades
  of its ends.
* `IsMaxChain.ncard_eq_of_Icc`, `IsMaxChain.ncard_eq_of_Iic`: the sizes of the maximal chains of
  intervals and of principal ideals.
* `TauCeti.nonempty_gradeMinOrder_iff_forall_Iic`, `TauCeti.nonempty_gradeMinOrder_iff`: the
  existence of a grading in terms of maximal chains of principal ideals.
* `TauCeti.forall_isMaxChain_ncard_eq_iff`: the characterization of posets graded of rank `n`.
* `TauCeti.isMaxChain_iff_card_eq_grade_top_add_one`: in a bounded graded poset the maximal chains
  are the chains with `grade ℕ ⊤ + 1` elements that contain `⊥` and `⊤`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.1, p. 281.
* The characterizations are adapted from `EnumerativeCombinatorics/Poset/Graded.lean` by Colin
  Defant in [AxiomMath/EnumerativeCombinatorics](https://github.com/AxiomMath/EnumerativeCombinatorics),
  commit `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa` (Apache-2.0).
-/

public section

open Set

namespace IsMaxChain

variable {P : Type*} [PartialOrder P] {C : Set P} {a b : P}

/-- A maximal chain of a poset graded by `ℕ` with least element `a` and greatest element `b` has
`grade ℕ b - grade ℕ a + 1` elements. -/
theorem ncard_eq_grade_sub_grade_add_one [GradeOrder ℕ P] (hC : IsMaxChain (· ≤ ·) C)
    (ha : IsLeast C a) (hb : IsGreatest C b) : C.ncard = grade ℕ b - grade ℕ a + 1 := by
  classical
  -- the chain is a linear order graded by the grade of `P`, so its size is its length plus one
  let s : Flag P := .ofIsMaxChain C hC
  let x : s := ⟨a, ha.1⟩
  let y : s := ⟨b, hb.1⟩
  have huniv : Icc x y = univ := eq_univ_of_forall fun z => ⟨ha.2 z.property, hb.2 z.property⟩
  have hdim := TauCeti.krullDim_Icc_eq_grade_sub_grade (show x ≤ y from ha.2 hb.1)
  rw [huniv, Order.krullDim_eq_of_orderIso OrderIso.Set.univ,
    Order.krullDim_eq_natCast_iff_natCard_eq, ← Flag.grade_coe, ← Flag.grade_coe] at hdim
  exact (Nat.card_coe_set_eq C).symm.trans hdim

/-- In a poset graded by `ℕ` with minimal elements in grade zero, a maximal chain with greatest
element `b` has `grade ℕ b + 1` elements. -/
theorem ncard_eq_grade_add_one [GradeMinOrder ℕ P] (hC : IsMaxChain (· ≤ ·) C)
    (hb : IsGreatest C b) : C.ncard = grade ℕ b + 1 := by
  obtain ⟨a, ha⟩ := hC.isChain.exists_isLeast_of_wellFoundedLT ⟨b, hb.1⟩
  have ha0 : grade ℕ a = 0 := isMin_iff_eq_bot.1 ((hC.isMin_of_isLeast ha).grade ℕ)
  rw [hC.ncard_eq_grade_sub_grade_add_one ha hb, ha0, Nat.sub_zero]

/-- Every maximal chain of the interval `[a, b]` of a poset graded by `ℕ` has
`grade ℕ b - grade ℕ a + 1` elements. -/
theorem ncard_eq_of_Icc [GradeOrder ℕ P] (hab : a ≤ b) {C : Set (Icc a b)}
    (hC : IsMaxChain (· ≤ ·) C) : C.ncard = grade ℕ b - grade ℕ a + 1 := by
  have hmem := (isMaxChain_le_iff_forall.1 hC).2
  let _ : GradeOrder ℕ (Icc a b) := .liftRight Subtype.val (Subtype.val_strictMono _)
    fun _ _ => ordConnected_Icc.coe_covBy_coe.2
  exact hC.ncard_eq_grade_sub_grade_add_one (a := ⟨a, left_mem_Icc.2 hab⟩)
    (b := ⟨b, right_mem_Icc.2 hab⟩)
    ⟨hmem _ fun y _ => .inl y.property.1, fun y _ => y.property.1⟩
    ⟨hmem _ fun y _ => .inr y.property.2, fun y _ => y.property.2⟩

/-- Every maximal chain of the principal ideal of `t`, in a poset graded by `ℕ` with minimal
elements in grade zero, has `grade ℕ t + 1` elements. -/
theorem ncard_eq_of_Iic [GradeMinOrder ℕ P] {t : P} {C : Set (Iic t)}
    (hC : IsMaxChain (· ≤ ·) C) : C.ncard = grade ℕ t + 1 := by
  let _ : GradeMinOrder ℕ (Iic t) := .liftRight Subtype.val (Subtype.val_strictMono _)
    (fun _ _ => ordConnected_Iic.coe_covBy_coe.2)
    fun x hx y hy => hx (b := ⟨y, hy.trans x.property⟩) hy
  exact hC.ncard_eq_grade_add_one (b := ⟨t, le_rfl⟩)
    ⟨(isMaxChain_le_iff_forall.1 hC).2 _ fun y _ => .inr y.property, fun y _ => y.property⟩

/-- If `s ⋖ t`, a maximal chain of `Set.Iic s` becomes a maximal chain of `Set.Iic t` when `t` is
added to it. -/
private theorem insert_image_inclusion {s t : P} (hst : s ⋖ t) {C : Set (Iic s)}
    (hC : IsMaxChain (· ≤ ·) C) :
    IsMaxChain (· ≤ ·)
      (insert (⟨t, le_rfl⟩ : Iic t) (inclusion (Iic_subset_Iic.2 hst.le) '' C)) := by
  have hsC : (⟨s, le_rfl⟩ : Iic s) ∈ C :=
    (isMaxChain_le_iff_forall.1 hC).2 _ fun y _ => .inr y.property
  refine isMaxChain_le_iff_forall.2 ⟨IsChain.insert ?_ fun y _ _ => .inr y.property, fun x hx => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ -
    exact hC.isChain.total hx hy
  · by_cases hxs : (x : P) ≤ s
    · exact .inr ⟨⟨x, hxs⟩, (isMaxChain_le_iff_forall.1 hC).2 _ fun y hy =>
        hx _ (.inr ⟨y, hy, rfl⟩), rfl⟩
    · have hsx : s ≤ x := (hx _ (.inr ⟨_, hsC, rfl⟩)).resolve_left hxs
      exact .inl (Subtype.ext
        ((hst.eq_or_eq hsx x.property).resolve_left fun h => hxs h.le))

end IsMaxChain

namespace TauCeti

variable {P : Type*} [PartialOrder P]

/-- If the maximal chains of all principal ideals are finite and nonempty, then the order is
strongly coatomic: some `u` with `a ≤ u` is covered by `t` whenever `a < t`. -/
private theorem isStronglyCoatomic_of_ncard_ne_zero
    (h : ∀ (t : P) (C : Set (Iic t)), IsMaxChain (· ≤ ·) C → C.ncard ≠ 0) :
    IsStronglyCoatomic P where
  exists_covBy_le_of_gt t a hat := by
    let a' : Iic t := ⟨a, hat.le⟩
    let t' : Iic t := ⟨t, le_rfl⟩
    obtain ⟨C, hC, hsub⟩ := (IsChain.singleton (r := (· ≤ ·)) (a := a')).exists_maxChain
    have hmem := (isMaxChain_le_iff_forall.1 hC).2
    have hfin : C.Finite := finite_of_ncard_ne_zero (h t C hC)
    -- the greatest element of the chain below `t` is covered by `t`
    obtain ⟨u, ⟨-, hut⟩, humax⟩ := (hC.isChain.mono (sep_subset C (· < t'))).exists_isGreatest
      (hfin.sep _) ⟨a', hsub rfl, hat⟩
    refine ⟨u, ⟨hut, fun z huz hzt => ?_⟩, humax ⟨hsub rfl, hat⟩⟩
    refine huz.not_ge (humax (a := ⟨z, hzt.le⟩) ⟨hmem _ fun y hy => ?_, hzt⟩)
    by_cases hyt : y < t'
    · exact .inr ((humax ⟨hy, hyt⟩).trans huz.le)
    · exact .inl (hzt.le.trans (hC.isChain.le_of_not_gt hy
        (hmem t' fun y _ => .inr y.property) hyt))

/-- A poset has a grading by `ℕ` with minimal elements in grade zero exactly when, for every `t`,
the maximal chains of the principal ideal of `t` are finite and all have the same number of
elements. -/
theorem nonempty_gradeMinOrder_iff_forall_Iic :
    Nonempty (GradeMinOrder ℕ P) ↔
      ∀ t : P, ∃ n : ℕ, ∀ C : Set (Iic t), IsMaxChain (· ≤ ·) C → C.ncard = n + 1 := by
  refine ⟨fun ⟨_⟩ t => ⟨grade ℕ t, fun C hC => hC.ncard_eq_of_Iic⟩, fun h => ?_⟩
  choose ρ hρ using h
  have : IsStronglyCoatomic P := isStronglyCoatomic_of_ncard_ne_zero fun t C hC => by
    rw [hρ t C hC]
    exact Nat.succ_ne_zero _
  have hex (t : P) : ∃ C : Set (Iic t), IsMaxChain (· ≤ ·) C :=
    (IsChain.empty (r := (· ≤ ·))).exists_maxChain.imp fun _ => And.left
  refine ⟨.ofCovBy ρ (fun s hs => ?_) fun s t hst => ?_⟩
  · -- the principal ideal of a minimal element has one element
    obtain ⟨C, hC⟩ := hex s
    have : Subsingleton (Iic s) := ⟨fun x y =>
      Subtype.ext ((hs.eq_of_le x.property).trans (hs.eq_of_le y.property).symm)⟩
    have := ncard_le_one_of_subsingleton C
    have := hρ s C hC
    omega
  · obtain ⟨C, hC⟩ := hex s
    have hCfin : C.Finite := finite_of_ncard_ne_zero (by rw [hρ s C hC]; exact Nat.succ_ne_zero _)
    have hcard := hρ t _ (hC.insert_image_inclusion hst)
    rw [ncard_insert_of_notMem _ (hCfin.image _),
      ncard_image_of_injective _ (inclusion_injective _), hρ s C hC] at hcard
    · omega
    · rintro ⟨x, -, hx⟩
      exact hst.lt.not_ge ((congrArg Subtype.val hx).ge.trans x.property)

/-- A poset with finite principal ideals has a grading by `ℕ` with minimal elements in grade zero
exactly when, for every `t`, all maximal chains of the principal ideal of `t` have the same number
of elements. -/
theorem nonempty_gradeMinOrder_iff (hP : ∀ t : P, (Iic t).Finite) :
    Nonempty (GradeMinOrder ℕ P) ↔
      ∀ t : P, ∀ C D : Set (Iic t), IsMaxChain (· ≤ ·) C → IsMaxChain (· ≤ ·) D →
        C.ncard = D.ncard := by
  refine ⟨fun ⟨_⟩ t C D hC hD => hC.ncard_eq_of_Iic.trans hD.ncard_eq_of_Iic.symm, fun h => ?_⟩
  refine nonempty_gradeMinOrder_iff_forall_Iic.2 fun t => ?_
  obtain ⟨C, hC, -⟩ := (IsChain.empty (α := Iic t) (r := (· ≤ ·))).exists_maxChain
  have : Finite (Iic t) := hP t
  have hpos : 0 < C.ncard := (ncard_pos).2 (hC.nonempty_iff.1 ⟨⟨t, le_rfl⟩⟩)
  exact ⟨C.ncard - 1, fun D hD => by rw [h t D C hD hC]; omega⟩

/-- If all maximal chains of a poset have `n + 1` elements, then the poset has a grading by `ℕ` with
minimal elements in grade zero. -/
private theorem nonempty_gradeMinOrder_of_ncard_eq {n : ℕ}
    (h : ∀ C : Set P, IsMaxChain (· ≤ ·) C → C.ncard = n + 1) : Nonempty (GradeMinOrder ℕ P) := by
  refine nonempty_gradeMinOrder_iff_forall_Iic.2 fun t => ?_
  -- a fixed maximal chain `D` above `t` completes every maximal chain `C` below `t`
  obtain ⟨D, hD, -⟩ := (IsChain.empty (α := Ici t) (r := (· ≤ ·))).exists_maxChain
  refine ⟨n + 1 - D.ncard, fun C hC => ?_⟩
  have htC : (⟨t, le_rfl⟩ : Iic t) ∈ C :=
    (isMaxChain_le_iff_forall.1 hC).2 _ fun y _ => .inr y.property
  have htD : (⟨t, le_rfl⟩ : Ici t) ∈ D :=
    (isMaxChain_le_iff_forall.1 hD).2 _ fun y _ => .inl y.property
  have hcard := h _ (hC.image_val_union_image_val hD)
  have hfin := finite_of_ncard_ne_zero (hcard.trans_ne n.succ_ne_zero)
  have hCfin := hfin.subset subset_union_left
  have hinter : Subtype.val '' C ∩ Subtype.val '' D = {t} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨⟨_, htC, rfl⟩, ⟨_, htD, rfl⟩⟩)
    rintro _ ⟨⟨x, -, rfl⟩, ⟨y, -, hy⟩⟩
    exact le_antisymm x.property (hy ▸ y.property)
  have hsum := ncard_union_add_ncard_inter _ _ hCfin (hfin.subset subset_union_right)
  rw [hcard, hinter, ncard_singleton, ncard_image_of_injective _ Subtype.val_injective,
    ncard_image_of_injective _ Subtype.val_injective] at hsum
  have := (ncard_pos (hCfin.of_finite_image Subtype.val_injective.injOn)).2 ⟨_, htC⟩
  omega

/-- A nonempty poset with well-founded `>`, for instance a finite one, is *graded of rank `n`*, that
is, all its maximal chains have `n + 1` elements, exactly when it has a grading by `ℕ` with minimal
elements in grade zero and every maximal element in grade `n`. -/
theorem forall_isMaxChain_ncard_eq_iff [WellFoundedGT P] [Nonempty P] (n : ℕ) :
    (∀ C : Set P, IsMaxChain (· ≤ ·) C → C.ncard = n + 1) ↔
      ∃ g : GradeMinOrder ℕ P, ∀ a, IsMax a → @grade ℕ P _ _ g.toGradeOrder a = n := by
  refine ⟨fun h => ?_, fun ⟨_, hn⟩ C hC => ?_⟩
  · obtain ⟨g⟩ := nonempty_gradeMinOrder_of_ncard_eq h
    refine ⟨g, fun a ha => ?_⟩
    -- a maximal element is the greatest element of any maximal chain through it
    obtain ⟨C, hC, hsub⟩ := (IsChain.singleton (r := (· ≤ ·)) (a := a)).exists_maxChain
    have haC : a ∈ C := hsub rfl
    have := hC.ncard_eq_grade_add_one
      ⟨haC, fun y hy => (hC.isChain.total hy haC).elim id fun h => ha h⟩
    rw [h C hC] at this
    omega
  · obtain ⟨b, hb⟩ := hC.isChain.exists_isGreatest_of_wellFoundedGT (hC.nonempty_iff.1 ‹_›)
    rw [hC.ncard_eq_grade_add_one hb, hn b (hC.isMax_of_isGreatest hb)]

/-- In a bounded poset graded by `ℕ` with `⊥` in grade zero, the maximal chains are the chains with
`grade ℕ ⊤ + 1` elements that contain `⊥` and `⊤`. -/
theorem isMaxChain_iff_card_eq_grade_top_add_one [BoundedOrder P] [GradeMinOrder ℕ P]
    (C : Finset P) :
    IsMaxChain (· ≤ ·) (C : Set P) ↔
      IsChain (· ≤ ·) (C : Set P) ∧ ⊥ ∈ C ∧ ⊤ ∈ C ∧ C.card = grade ℕ (⊤ : P) + 1 := by
  refine ⟨fun hC => ⟨hC.isChain, hC.bot_mem, hC.top_mem, ?_⟩, fun ⟨hC, _, _, hcard⟩ => ?_⟩
  · rw [← ncard_coe_finset]
    exact hC.ncard_eq_grade_add_one ⟨hC.top_mem, fun _ _ => le_top⟩
  · -- the grade embeds any larger chain into the numbers up to `grade ℕ ⊤`
    refine ⟨hC, fun D hD hCD => ?_⟩
    have hmaps : ∀ x ∈ D, grade ℕ x ∈ Iic (grade ℕ (⊤ : P)) :=
      fun x _ => mem_Iic.2 (grade_mono le_top)
    have hinj : D.InjOn (grade ℕ) := hD.injOn_of_strictMonoOn (grade_strictMono.strictMonoOn _)
    have hle := ncard_le_ncard_of_injOn _ hmaps hinj (finite_Iic _)
    have hDfin : D.Finite := Finite.of_injOn hmaps hinj (finite_Iic _)
    refine eq_of_subset_of_ncard_le hCD ?_ hDfin
    simpa [hcard, ← Nat.card_coe_set_eq] using hle

end TauCeti
