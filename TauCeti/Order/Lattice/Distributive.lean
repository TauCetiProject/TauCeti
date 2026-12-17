/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finset.Fold
public import Mathlib.Order.Cover
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Intervals of a distributive lattice spanned by their atoms

Let `L` be a distributive lattice, `s ≤ t`, and let `A` be the set of atoms `a` of `[s, t]`, that
is `s ⋖ a ≤ t`. If `t` is the only element of `[s, t]` lying above every atom, then `[s, t]` is
boolean: `B ↦ s ⊔ ⨆ b ∈ B, b` is an order isomorphism from the subsets of `A` onto `[s, t]`, with
inverse `x ↦ {a ∈ A | a ≤ x}`. The join is written as a fold since `L` need not have a bottom
element.

Both inverse laws come from the identity `x ⊓ (s ⊔ ⨆ b ∈ B, b) = s ⊔ ⨆ b ∈ B, b ≤ x, b` for
`s ≤ x` and `B ⊆ A`, which holds by distributivity because `x ⊓ b` is `b` or `s` for an atom `b`.

## Main declarations

* `Finset.fold_sup_le_iff`, `Finset.le_fold_sup_init`, `Finset.le_fold_sup_of_mem`: the bounds of
  the join `s ⊔ ⨆ b ∈ B, b` written as a fold.
* `Finset.inf_fold_sup_of_covBy`: the identity above.
* `Finset.foldSupOrderIso`: the order isomorphism between the subsets of `A` and `[s, t]`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Example 3.9.6.
-/

public section

namespace Finset

variable {L : Type*}

section SemilatticeSup

variable [SemilatticeSup L] {s x b : L} {B : Finset L}

/-- The join `s ⊔ ⨆ b ∈ B, b`, written as a fold, lies below `x` iff `s` and every `b ∈ B` do. -/
theorem fold_sup_le_iff : B.fold (· ⊔ · : L → L → L) s id ≤ x ↔ s ≤ x ∧ ∀ b ∈ B, b ≤ x :=
  fold_op_rel_iff_and (r := fun x y : L => y ≤ x) sup_le_iff

theorem le_fold_sup_init : s ≤ B.fold (· ⊔ · : L → L → L) s id :=
  (fold_sup_le_iff.1 le_rfl).1

theorem le_fold_sup_of_mem (hb : b ∈ B) : b ≤ B.fold (· ⊔ · : L → L → L) s id :=
  (fold_sup_le_iff.1 le_rfl).2 b hb

end SemilatticeSup

/-- If every `b ∈ B` covers `s` and `s ≤ x`, then `x ⊓ (s ⊔ ⨆ b ∈ B, b) = s ⊔ ⨆ b ∈ B, b ≤ x, b`:
by distributivity, since `x ⊓ b` is `b` or `s`. -/
theorem inf_fold_sup_of_covBy [DistribLattice L] [DecidableLE L] {s x : L} (hsx : s ≤ x)
    {B : Finset L} (hB : ∀ b ∈ B, s ⋖ b) :
    x ⊓ B.fold (· ⊔ · : L → L → L) s id = {b ∈ B | b ≤ x}.fold (· ⊔ · : L → L → L) s id := by
  classical
  induction B using Finset.induction_on with
  | empty => simp [hsx]
  | insert b B hb ih =>
    have hsb := hB b (mem_insert_self b B)
    rw [filter_insert, fold_insert hb, id, inf_sup_left,
      ih fun c hc => hB c (mem_insert_of_mem hc)]
    split_ifs with hbx
    · rw [fold_insert fun h => hb (mem_filter.1 h).1, id, inf_eq_right.2 hbx]
    · obtain hs | hb' := hsb.eq_or_eq (le_inf hsx hsb.le) inf_le_right
      · rw [hs, sup_eq_right]
        exact le_fold_sup_init
      · exact absurd (hb' ▸ inf_le_left) hbx

variable [DistribLattice L] [DecidableLE L] {s t : L} {A : Finset L}

/-- If `A` is the set of atoms `s ⋖ a ≤ t` of `[s, t]` in a distributive lattice and `t` is the
only element of `[s, t]` lying above all of them, then `B ↦ s ⊔ ⨆ b ∈ B, b` is an order
isomorphism from the subsets of `A` onto `[s, t]`, with inverse `x ↦ {a ∈ A | a ≤ x}`. -/
def foldSupOrderIso (hA : ∀ a, a ∈ A ↔ s ⋖ a ∧ a ≤ t) (hst : s ≤ t)
    (h : ∀ u ∈ Set.Icc s t, (∀ a ∈ A, a ≤ u) → u = t) :
    Set.Icc (∅ : Finset L) A ≃o Set.Icc s t :=
  have hinf {x : L} (hsx : s ≤ x) {B : Finset L} (hB : B ⊆ A) :=
    inf_fold_sup_of_covBy hsx fun b hb => ((hA b).1 (hB hb)).1
  Equiv.toOrderIso
    { toFun B := ⟨(B : Finset L).fold (· ⊔ ·) s id, le_fold_sup_init,
        fold_sup_le_iff.2 ⟨hst, fun b hb => ((hA b).1 (B.property.2 hb)).2⟩⟩
      invFun x := ⟨{a ∈ A | a ≤ x}, empty_subset _, filter_subset _ _⟩
      left_inv B := by
        refine Subtype.ext (Finset.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
        · obtain ⟨haA, haB⟩ := mem_filter.1 ha
          by_contra hnot
          -- An atom `a ∉ B` meets the join of `B` in `s`, so `a` below that join forces `a = s`.
          have hfilter : {b ∈ (B : Finset L) | b ≤ a} = ∅ := by
            refine filter_eq_empty_iff.2 fun b hb hba => hnot ?_
            obtain hbs | hba' := ((hA a).1 haA).1.eq_or_eq ((hA b).1 (B.property.2 hb)).1.le hba
            · exact absurd hbs ((hA b).1 (B.property.2 hb)).1.lt.ne'
            · exact hba' ▸ hb
          have := hinf ((hA a).1 haA).1.le B.property.2
          rw [hfilter, inf_eq_left.2 haB, fold_empty] at this
          exact ((hA a).1 haA).1.lt.ne' this
        · exact mem_filter.2 ⟨B.property.2 ha, le_fold_sup_of_mem ha⟩
      right_inv x := by
        refine Subtype.ext ?_
        -- unfold the two structure projections to the fold of the filter
        change ({a ∈ A | a ≤ (x : L)} : Finset L).fold (· ⊔ · : L → L → L) s id = x
        rw [← hinf x.property.1 Subset.rfl, inf_eq_left]
        refine x.property.2.trans (h _ ⟨le_fold_sup_init,
          fold_sup_le_iff.2 ⟨hst, fun a ha => ((hA a).1 ha).2⟩⟩
          fun _ ha => le_fold_sup_of_mem ha).ge }
    (fun _ _ hBB' =>
      fold_sup_le_iff.2 ⟨le_fold_sup_init, fun _ hb => le_fold_sup_of_mem (hBB' hb)⟩)
    fun _ _ hxy _ ha => mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.trans hxy⟩

@[simp]
theorem coe_foldSupOrderIso_apply (hA : ∀ a, a ∈ A ↔ s ⋖ a ∧ a ≤ t) (hst : s ≤ t)
    (h : ∀ u ∈ Set.Icc s t, (∀ a ∈ A, a ≤ u) → u = t) (B : Set.Icc (∅ : Finset L) A) :
    (foldSupOrderIso hA hst h B : L) = (B : Finset L).fold (· ⊔ · : L → L → L) s id := by
  rfl

@[simp]
theorem coe_foldSupOrderIso_symm_apply (hA : ∀ a, a ∈ A ↔ s ⋖ a ∧ a ≤ t) (hst : s ≤ t)
    (h : ∀ u ∈ Set.Icc s t, (∀ a ∈ A, a ≤ u) → u = t) (x : Set.Icc s t) :
    ((foldSupOrderIso hA hst h).symm x : Finset L) = {a ∈ A | a ≤ (x : L)} := by
  rfl

end Finset
