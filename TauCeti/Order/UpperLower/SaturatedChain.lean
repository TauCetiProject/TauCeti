/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Set.Card
public import Mathlib.Order.RelSeries
public import Mathlib.Order.UpperLower.CompleteLattice
import TauCeti.Data.Fin.PrefixCount
import TauCeti.Order.UpperLower.Grade

/-!
# Saturated chains of lower sets are linear extensions

Let `I ≤ J` be lower sets of a partial order `α`. Each step of a saturated chain
`I = I₀ ⋖ I₁ ⋖ ⋯ ⋖ Iₘ = J` of lower sets adds one element (`LowerSet.covBy_iff_exists_insert`), so
the chain lists the elements of `J \ I` in the order in which they are added. An element can only
be added after all the smaller ones, so the listing is a linear extension of `J \ I`. Conversely, a
linear extension of `J \ I` gives the chain of the sets `I ∪ {w 0, …, w (k - 1)}`.

As elsewhere in the library, a linear extension of a poset with `m` elements is an equivalence `w`
from `Fin m` to the poset whose inverse is strictly monotone: smaller elements are listed first.

## Main definitions

* `LowerSet.linearExtensionEquivSaturatedChain`: for `I ≤ J`, the linear extensions of `J \ I`
  correspond to the saturated chains of lower sets from `I` to `J`.
* `LowerSet.linearExtensionEquivMaximalChain`: the linear extensions of a finite poset correspond
  to the saturated chains from `⊥` to `⊤` in its lattice of lower sets.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.5.
-/

public section

namespace LowerSet

variable {α : Type*} [PartialOrder α] {I J : LowerSet α}

omit [PartialOrder α] in
/-- One more entry of a sequence `a` has been listed after `k + 1` steps than after `k` steps. -/
private theorem or_exists_lt_succ {n : ℕ} (a : Fin n → α) (p : Prop) (k : Fin n) (x : α) :
    (p ∨ ∃ i : Fin n, (i : ℕ) < k + 1 ∧ a i = x) ↔
      x = a k ∨ p ∨ ∃ i : Fin n, (i : ℕ) < k ∧ a i = x := by
  rw [Fin.exists_val_lt_add_one_iff, ← or_assoc, or_comm, eq_comm]

/-- The lower set `I ∪ {w 0, …, w (k - 1)}` given by a linear extension `w` of `J \ I`. -/
private def prefixLowerSet (w : Fin ((J : Set α) \ I).ncard ≃ ↥((J : Set α) \ I))
    (hw : StrictMono w.symm) (k : ℕ) : LowerSet α where
  carrier := {x | x ∈ I ∨ ∃ i : Fin ((J : Set α) \ I).ncard, (i : ℕ) < k ∧ (w i : α) = x}
  lower' := by
    rintro x y hyx (hx | ⟨i, hi, rfl⟩)
    · exact Or.inl (I.lower hyx hx)
    · by_cases hy : y ∈ I
      · exact Or.inl hy
      · let z : ↥((J : Set α) \ I) := ⟨y, J.lower hyx (w i).property.1, hy⟩
        have hz : w.symm z ≤ i := by
          simpa using hw.monotone (a := z) (b := w i) (Subtype.coe_le_coe.1 hyx)
        exact Or.inr ⟨w.symm z, lt_of_le_of_lt hz hi, by simp [z]⟩

private theorem mem_prefixLowerSet {w : Fin ((J : Set α) \ I).ncard ≃ ↥((J : Set α) \ I)}
    (hw : StrictMono w.symm) (k : ℕ) {x : α} :
    x ∈ prefixLowerSet w hw k ↔
      x ∈ I ∨ ∃ i : Fin ((J : Set α) \ I).ncard, (i : ℕ) < k ∧ (w i : α) = x :=
  Iff.rfl

/-- The saturated chain of lower sets `I ∪ {w 0, …, w (k - 1)}` given by a linear extension `w` of
`J \ I`. -/
private noncomputable def saturatedChain (w : Fin ((J : Set α) \ I).ncard ≃ ↥((J : Set α) \ I))
    (hw : StrictMono w.symm) : RelSeries {(A, B) : LowerSet α × LowerSet α | A ⋖ B} where
  length := ((J : Set α) \ I).ncard
  toFun k := prefixLowerSet w hw k
  step i := by
    refine covBy_iff_exists_insert.2 ⟨w i, ?_, ?_⟩
    · rw [mem_prefixLowerSet]
      rintro (h | ⟨j, hj, h⟩)
      · exact (w i).property.2 h
      · rw [w.injective (Subtype.ext h)] at hj
        exact lt_irrefl _ hj
    · ext x
      rw [Set.mem_insert_iff, SetLike.mem_coe, SetLike.mem_coe, mem_prefixLowerSet,
        mem_prefixLowerSet, Fin.val_succ, Fin.val_castSucc]
      exact (or_exists_lt_succ (fun j => (w j : α)) _ i x).symm

private theorem mem_saturatedChain {w : Fin ((J : Set α) \ I).ncard ≃ ↥((J : Set α) \ I)}
    (hw : StrictMono w.symm) (k : Fin ((saturatedChain w hw).length + 1)) {x : α} :
    x ∈ saturatedChain w hw k ↔
      x ∈ I ∨ ∃ i : Fin ((J : Set α) \ I).ncard, (i : ℕ) < k ∧ (w i : α) = x :=
  mem_prefixLowerSet hw k

/-- The elements added along a saturated chain of lower sets: a member of the chain consists of the
elements of the first member and the elements added before it. -/
private theorem exists_added (c : RelSeries {(A, B) : LowerSet α × LowerSet α | A ⋖ B}) :
    ∃ a : Fin c.length → α, (∀ i, a i ∉ c i.castSucc) ∧
      ∀ k x, x ∈ c k ↔ x ∈ c.head ∨ ∃ i : Fin c.length, (i : ℕ) < k ∧ a i = x := by
  choose a ha hins using fun i => covBy_iff_exists_insert.1 (c.step i)
  refine ⟨a, ha, fun k => ?_⟩
  induction k using Fin.induction with
  | zero => simp [RelSeries.head]
  | succ k ih =>
    intro x
    rw [← SetLike.mem_coe, ← hins k, Set.mem_insert_iff, SetLike.mem_coe, ih]
    exact (or_exists_lt_succ a _ k x).symm

private theorem eq_of_saturatedChain_eq
    {w w' : Fin ((J : Set α) \ I).ncard ≃ ↥((J : Set α) \ I)}
    {hw : StrictMono w.symm} {hw' : StrictMono w'.symm}
    (h : saturatedChain w hw = saturatedChain w' hw') : w = w' := by
  -- the position of `y` is less than `k` exactly when `y` lies in the `k`-th member of the chain
  have key {v : Fin ((J : Set α) \ I).ncard ≃ ↥((J : Set α) \ I)} {hv : StrictMono v.symm}
      {c : RelSeries {(A, B) : LowerSet α × LowerSet α | A ⋖ B}} (hc : saturatedChain v hv = c)
      (y : ↥((J : Set α) \ I)) {k : ℕ} (hk : k < c.length + 1) :
      (y : α) ∈ c ⟨k, hk⟩ ↔ (v.symm y : ℕ) < k := by
    subst hc
    rw [mem_saturatedChain, or_iff_right (SetLike.mem_coe.not.1 y.property.2)]
    refine ⟨?_, fun hk => ⟨v.symm y, hk, by simp⟩⟩
    rintro ⟨i, hi, hy⟩
    rwa [← Subtype.ext hy, v.symm_apply_apply]
  have hlt (y : ↥((J : Set α) \ I)) {k : ℕ} (hk : k ≤ ((J : Set α) \ I).ncard) :
      (w.symm y : ℕ) < k ↔ (w'.symm y : ℕ) < k :=
    (key h y (Nat.lt_succ_iff.2 hk)).symm.trans (key rfl y (Nat.lt_succ_iff.2 hk))
  exact Equiv.symm_bijective.injective <| Equiv.ext fun y =>
    eq_of_forall_gt_iff fun k => hlt y k.isLt.le

private theorem exists_saturatedChain_eq
    (c : RelSeries {(A, B) : LowerSet α × LowerSet α | A ⋖ B}) (hI : c.head = I)
    (hJ : c.last = J) :
    ∃ (w : Fin ((J : Set α) \ I).ncard ≃ ↥((J : Set α) \ I)) (hw : StrictMono w.symm),
      saturatedChain w hw = c := by
  subst hI hJ
  obtain ⟨a, ha, hmem⟩ := exists_added c
  -- an element is added at most once, and exactly the elements of `J \ I` are added
  have hinj : Function.Injective a := by
    refine .of_lt_imp_ne fun i j hij h => ha j ?_
    exact (hmem _ _).2 (Or.inr ⟨i, hij, h⟩)
  have hlast (x : α) : x ∈ c.last ↔ x ∈ c.head ∨ ∃ i, a i = x := by
    rw [← c.apply_last, hmem]
    simp
  have hrange : Set.range a = (c.last : Set α) \ c.head := by
    ext x
    rw [Set.mem_sdiff, SetLike.mem_coe, SetLike.mem_coe, hlast]
    refine ⟨?_, fun ⟨h, hx⟩ => h.resolve_left hx⟩
    rintro ⟨i, rfl⟩
    exact ⟨Or.inr ⟨i, rfl⟩, fun h => ha i ((hmem _ _).2 (Or.inl h))⟩
  have hcard : ((c.last : Set α) \ c.head).ncard = c.length := by
    rw [← hrange, Set.ncard_range_of_injective hinj, Nat.card_fin]
  let w : Fin ((c.last : Set α) \ c.head).ncard ≃ ↥((c.last : Set α) \ c.head) :=
    (finCongr hcard).trans ((Equiv.ofInjective a hinj).trans (Set.equivOfEq hrange))
  have hwa (i) : (w i : α) = a (Fin.cast hcard i) := by simp [w]
  have hw : StrictMono w.symm := by
    intro x y hxy
    obtain ⟨i, rfl⟩ := w.surjective x
    obtain ⟨j, rfl⟩ := w.surjective y
    rw [w.symm_apply_apply, w.symm_apply_apply]
    -- a smaller element is in every member of the chain that contains the larger one
    have hj : (w i : α) ∈ c (Fin.cast hcard j).succ :=
      (c _).lower (Subtype.coe_le_coe.2 hxy.le)
        ((hmem _ _).2 (Or.inr ⟨Fin.cast hcard j, by simp, (hwa j).symm⟩))
    obtain h | ⟨k, hk, hki⟩ := (hmem _ _).1 hj
    · exact absurd h (w i).property.2
    · rw [hinj (hki.trans (hwa i))] at hk
      exact lt_of_le_of_ne (Fin.le_def.2 (Nat.lt_succ_iff.1 hk))
        fun h => hxy.ne (congrArg w h)
  refine ⟨w, hw, RelSeries.ext hcard (funext fun k => SetLike.ext fun x => ?_)⟩
  rw [Function.comp_apply, hmem]
  refine (mem_saturatedChain hw k).trans (or_congr_right ?_)
  simp only [hwa]
  exact (finCongr hcard).exists_congr fun i => by simp

/-- **Saturated chains of lower sets are linear extensions.** For lower sets `I ≤ J`, a linear
extension `w` of `J \ I` (a listing in which smaller elements come first) corresponds to the
saturated chain from `I` to `J` whose `k`-th member is `I ∪ {w 0, …, w (k - 1)}`.

No finiteness is assumed: when `J \ I` is infinite there are neither listings by `Fin 0` nor
saturated chains of finite length from `I` to `J`. -/
noncomputable def linearExtensionEquivSaturatedChain (hIJ : I ≤ J) :
    {w : Fin ((J : Set α) \ I).ncard ≃ ↥((J : Set α) \ I) // StrictMono w.symm} ≃
      {c : RelSeries {(A, B) : LowerSet α × LowerSet α | A ⋖ B} // c.head = I ∧ c.last = J} :=
  Equiv.ofBijective
    (fun w => ⟨saturatedChain w.val w.property, by
      refine ⟨SetLike.ext fun x => ?_, SetLike.ext fun x => ?_⟩
      · rw [RelSeries.head, mem_saturatedChain]
        simp
      · rw [RelSeries.last, mem_saturatedChain]
        refine ⟨?_, fun hx => or_iff_not_imp_left.2 fun hxI => ?_⟩
        · rintro (hx | ⟨i, -, rfl⟩)
          · exact hIJ hx
          · exact (w.val i).property.1
        · exact ⟨w.val.symm ⟨x, hx, hxI⟩, Fin.isLt _, by simp⟩⟩)
    ⟨fun w w' h => Subtype.ext (eq_of_saturatedChain_eq
      (hw := w.property) (hw' := w'.property) (congrArg Subtype.val h)),
      fun ⟨c, hI, hJ⟩ =>
        let ⟨w, hw, h⟩ := exists_saturatedChain_eq c hI hJ
        ⟨⟨w, hw⟩, Subtype.ext h⟩⟩

section Interval

variable (hIJ : I ≤ J)
  (w : {w : Fin ((J : Set α) \ I).ncard ≃ ↥((J : Set α) \ I) // StrictMono w.symm})

/-- The saturated chain of a linear extension of `J \ I` has one step for each element of
`J \ I`. -/
@[simp]
theorem length_linearExtensionEquivSaturatedChain :
    (linearExtensionEquivSaturatedChain hIJ w).val.length = ((J : Set α) \ I).ncard :=
  (rfl)

/-- The `k`-th member of the saturated chain of a linear extension `w` of `J \ I` is
`I ∪ {w 0, …, w (k - 1)}`. -/
@[simp]
theorem mem_linearExtensionEquivSaturatedChain
    (k : Fin ((linearExtensionEquivSaturatedChain hIJ w).val.length + 1)) {x : α} :
    x ∈ (linearExtensionEquivSaturatedChain hIJ w).val k ↔
      x ∈ I ∨ ∃ i : Fin ((J : Set α) \ I).ncard, (i : ℕ) < k ∧ (w.val i : α) = x :=
  Iff.rfl

/-- The `i`-th step of the saturated chain of a linear extension `w` of `J \ I` adds the element
`w i`. -/
theorem insert_linearExtensionEquivSaturatedChain
    (i : Fin (linearExtensionEquivSaturatedChain hIJ w).val.length) :
    insert (w.val (i.cast (length_linearExtensionEquivSaturatedChain hIJ w)) : α)
      ((linearExtensionEquivSaturatedChain hIJ w).val i.castSucc : Set α) =
        (linearExtensionEquivSaturatedChain hIJ w).val i.succ := by
  ext x
  rw [Set.mem_insert_iff, SetLike.mem_coe, SetLike.mem_coe, mem_linearExtensionEquivSaturatedChain,
    mem_linearExtensionEquivSaturatedChain, Fin.val_succ, Fin.val_castSucc]
  exact (or_exists_lt_succ (fun j => (w.val j : α)) _
    (i.cast (length_linearExtensionEquivSaturatedChain hIJ w)) x).symm

end Interval

section Maximal

variable [Fintype α]

/-- The elements of a finite poset, as the elements of `⊤ \ ⊥` in its lattice of lower sets. -/
private def topSdiffBotEquiv : ↥(((⊤ : LowerSet α) : Set α) \ (⊥ : LowerSet α)) ≃ α :=
  Equiv.subtypeUnivEquiv (by simp)

private theorem ncard_top_sdiff_bot :
    (((⊤ : LowerSet α) : Set α) \ (⊥ : LowerSet α)).ncard = Fintype.card α := by
  simp [Set.ncard_univ]

/-- A listing of a finite poset, as a listing of `⊤ \ ⊥` in its lattice of lower sets. -/
private noncomputable def listingEquiv :
    {w : Fin (Fintype.card α) ≃ α // StrictMono w.symm} ≃
      {w : Fin (((⊤ : LowerSet α) : Set α) \ (⊥ : LowerSet α)).ncard ≃
        ↥(((⊤ : LowerSet α) : Set α) \ (⊥ : LowerSet α)) // StrictMono w.symm} :=
  Equiv.subtypeEquiv (Equiv.equivCongr (finCongr ncard_top_sdiff_bot.symm) topSdiffBotEquiv.symm)
    fun _ => ⟨fun h _ _ hxy => h (Subtype.coe_lt_coe.2 hxy),
      fun h x y hxy => h (a := topSdiffBotEquiv.symm x) (b := topSdiffBotEquiv.symm y)
        (Subtype.coe_lt_coe.1 hxy)⟩

private theorem coe_listingEquiv_apply (w : {w : Fin (Fintype.card α) ≃ α // StrictMono w.symm})
    (i : Fin (((⊤ : LowerSet α) : Set α) \ (⊥ : LowerSet α)).ncard) :
    ((listingEquiv w).val i : α) = w.val (i.cast ncard_top_sdiff_bot) :=
  rfl

/-- **Maximal chains of lower sets are linear extensions.** A linear extension `w` of a finite poset
(a listing in which smaller elements come first) corresponds to the saturated chain from `⊥` to `⊤`
in its lattice of lower sets whose `k`-th member is `{w 0, …, w (k - 1)}`. -/
noncomputable def linearExtensionEquivMaximalChain :
    {w : Fin (Fintype.card α) ≃ α // StrictMono w.symm} ≃
      {c : RelSeries {(A, B) : LowerSet α × LowerSet α | A ⋖ B} // c.head = ⊥ ∧ c.last = ⊤} :=
  listingEquiv.trans (linearExtensionEquivSaturatedChain bot_le)

variable (w : {w : Fin (Fintype.card α) ≃ α // StrictMono w.symm})

/-- The maximal chain of lower sets of a linear extension has one step for each element of the
poset. -/
@[simp]
theorem length_linearExtensionEquivMaximalChain :
    (linearExtensionEquivMaximalChain w).val.length = Fintype.card α :=
  (length_linearExtensionEquivSaturatedChain bot_le (listingEquiv w)).trans ncard_top_sdiff_bot

/-- The `k`-th member of the maximal chain of lower sets of a linear extension `w` is
`{w 0, …, w (k - 1)}`. -/
@[simp]
theorem mem_linearExtensionEquivMaximalChain
    (k : Fin ((linearExtensionEquivMaximalChain w).val.length + 1)) {x : α} :
    x ∈ (linearExtensionEquivMaximalChain w).val k ↔ (w.val.symm x : ℕ) < k := by
  refine (mem_linearExtensionEquivSaturatedChain bot_le (listingEquiv w) k).trans ?_
  simp only [notMem_bot, false_or, coe_listingEquiv_apply]
  refine ⟨?_, fun hx => ⟨(w.val.symm x).cast ncard_top_sdiff_bot.symm, hx, by simp⟩⟩
  rintro ⟨i, hi, rfl⟩
  simpa using hi

/-- The `i`-th step of the maximal chain of lower sets of a linear extension `w` adds the element
`w i`. -/
theorem insert_linearExtensionEquivMaximalChain
    (i : Fin (linearExtensionEquivMaximalChain w).val.length) :
    insert (w.val (i.cast (length_linearExtensionEquivMaximalChain w)))
      ((linearExtensionEquivMaximalChain w).val i.castSucc : Set α) =
        (linearExtensionEquivMaximalChain w).val i.succ := by
  ext x
  rw [Set.mem_insert_iff, SetLike.mem_coe, SetLike.mem_coe, mem_linearExtensionEquivMaximalChain,
    mem_linearExtensionEquivMaximalChain, Fin.val_succ, Fin.val_castSucc, Nat.lt_succ_iff_lt_or_eq,
    or_comm, ← Equiv.symm_apply_eq, Fin.ext_iff, Fin.val_cast]

end Maximal

end LowerSet
