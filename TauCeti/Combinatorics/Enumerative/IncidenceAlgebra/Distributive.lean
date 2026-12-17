/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra.Finset

/-!
# The Möbius function of a distributive lattice

Let `L` be a locally finite distributive lattice and `s ≤ t`. The atoms of the interval `[s, t]`
are the elements `a` with `s ⋖ a ≤ t`. If `t` is the join of these atoms, in the sense that every
`u ∈ [s, t]` lying above all of them is `t`, and there are `k` of them, then `μ(s, t) = (-1) ^ k`;
otherwise `μ(s, t) = 0` (`IncidenceAlgebra.mu_distribLattice`).

The second case is `IncidenceAlgebra.mu_eq_zero_of_forall_covBy_le`. In the first case the
interval `[s, t]` is boolean: with `A` the set of atoms and `φ B = s ⊔ ⨆ b ∈ B, b`, the maps
`B ↦ φ B` and `x ↦ {a ∈ A | a ≤ x}` are inverse monotone bijections between the subsets of `A`
and `[s, t]`. Both inverse laws come from the identity `x ⊓ φ B = φ {b ∈ B | b ≤ x}` for
`s ≤ x` and `B ⊆ A`, which holds by distributivity because `x ⊓ b` is `b` or `s` for an atom `b`.
The value of `μ` on the subsets of a finite set (`Finset.mu_eq_neg_one_pow_card_sdiff`) and its
invariance under isomorphisms of intervals (`OrderIso.mu_eq_mu_of_Icc`) then give `(-1) ^ #A`.

## Main results

* `IncidenceAlgebra.mu_distribLattice`: in a locally finite distributive lattice, `μ(s, t)` is
  `(-1) ^ k` if `t` is the join of the `k` atoms of `[s, t]`, and `0` otherwise.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Example 3.9.6.
* The library `PaperLib` of `google-deepmind/formal-papers` proves
  `IncidenceAlgebra.mu_distribLattice_apply` (`PaperLib/Order/MobiusInversion/CrapoComplement.lean`)
  with the condition that `[s, t]` is relatively complemented instead; this file does not use it.
-/

public section

open Finset

namespace IncidenceAlgebra

/-- `s ⊔ ⨆ b ∈ B, b`, written as a fold since `L` need not have a bottom element, lies below `x`
exactly when `s` and every `b ∈ B` do. -/
private theorem fold_sup_le_iff {L : Type*} [SemilatticeSup L] {s x : L} {B : Finset L} :
    B.fold (· ⊔ · : L → L → L) s id ≤ x ↔ s ≤ x ∧ ∀ b ∈ B, b ≤ x := by
  classical
  induction B using Finset.induction_on with
  | empty => simp
  | insert b B hb ih =>
    simp only [fold_insert hb, id, sup_le_iff, mem_insert, forall_eq_or_imp] at ih ⊢
    rw [ih]
    tauto

open Classical in
/-- If every `b ∈ B` covers `s` and `s ≤ x`, then `x ⊓ (s ⊔ ⨆ b ∈ B, b) = s ⊔ ⨆ b ∈ B, b ≤ x, b`:
by distributivity, since `x ⊓ b` is `b` or `s`. -/
private theorem inf_fold_sup {L : Type*} [DistribLattice L] {s x : L} (hsx : s ≤ x)
    {B : Finset L} (hB : ∀ b ∈ B, s ⋖ b) :
    x ⊓ B.fold (· ⊔ · : L → L → L) s id =
      ({b ∈ B | b ≤ x} : Finset L).fold (· ⊔ · : L → L → L) s id := by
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
      · rw [hs]
        exact sup_eq_right.2 (fold_sup_le_iff.1 le_rfl).1
      · exact absurd (hb' ▸ inf_le_left) hbx

open Classical in
/-- The boolean case: if `t` is the join of the atoms of `[s, t]`, then `[s, t]` is isomorphic to
the subsets of the set `A` of atoms, through `B ↦ s ⊔ ⨆ b ∈ B, b`, so `μ(s, t) = (-1) ^ #A`. -/
private theorem mu_eq_neg_one_pow_of_forall {L : Type*} [DistribLattice L]
    [LocallyFiniteOrder L] [DecidableEq L] {s t : L} (hst : s ≤ t)
    (h : ∀ u ∈ Icc s t, (∀ a, s ⋖ a → a ≤ t → a ≤ u) → u = t) :
    mu ℤ s t = (-1) ^ #{a ∈ Icc s t | s ⋖ a} := by
  set A := {a ∈ Icc s t | s ⋖ a} with hA_def
  have hA {a : L} : a ∈ A ↔ s ⋖ a ∧ a ≤ t := by
    rw [hA_def, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
  let φ : Finset L → L := fun B => B.fold (· ⊔ ·) s id
  have hs_le (B : Finset L) : s ≤ φ B := (fold_sup_le_iff.1 le_rfl).1
  have hle_φ {B : Finset L} {b : L} (hb : b ∈ B) : b ≤ φ B := (fold_sup_le_iff.1 le_rfl).2 b hb
  have hinf {x : L} (hsx : s ≤ x) {B : Finset L} (hB : B ⊆ A) :
      x ⊓ φ B = φ {b ∈ B | b ≤ x} := inf_fold_sup hsx fun b hb => (hA.1 (hB hb)).1
  have hφA : φ A = t := h _ (mem_Icc.2 ⟨hs_le A, fold_sup_le_iff.2 ⟨hst, fun a ha => (hA.1 ha).2⟩⟩)
    fun a hsa hat => hle_φ (hA.2 ⟨hsa, hat⟩)
  let e : Set.Icc (∅ : Finset L) A ≃ Set.Icc s t :=
    { toFun := fun B =>
        ⟨φ B, hs_le B, fold_sup_le_iff.2 ⟨hst, fun b hb => (hA.1 (B.property.2 hb)).2⟩⟩
      invFun := fun x => ⟨{a ∈ A | a ≤ x}, empty_subset _, filter_subset _ _⟩
      left_inv := fun B => by
        refine Subtype.ext (Finset.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
        · obtain ⟨haA, haB⟩ := mem_filter.1 ha
          by_contra hnot
          -- An atom `a ∉ B` meets `φ B` in `s`, so `a ≤ φ B` forces `a = s`.
          have hfilter : ({b ∈ (B : Finset L) | b ≤ a} : Finset L) = ∅ := by
            refine filter_eq_empty_iff.2 fun b hb hba => hnot ?_
            obtain hbs | hba' := (hA.1 haA).1.eq_or_eq (hA.1 (B.property.2 hb)).1.le hba
            · exact absurd hbs (hA.1 (B.property.2 hb)).1.lt.ne'
            · exact hba' ▸ hb
          have := hinf (hA.1 haA).1.le B.property.2
          rw [hfilter, inf_eq_left.2 haB] at this
          exact (hA.1 haA).1.lt.ne' this
        · exact mem_filter.2 ⟨B.property.2 ha, hle_φ ha⟩
      right_inv := fun x => Subtype.ext <| by
        change φ {a ∈ A | a ≤ x} = x
        rw [← hinf x.property.1 Subset.rfl, hφA, inf_eq_left.2 x.property.2] }
  have e_mono : Monotone e := fun B B' hBB' =>
    fold_sup_le_iff.2 ⟨hs_le _, fun b hb => hle_φ (hBB' hb)⟩
  have e_symm_mono : Monotone e.symm := fun x y hxy a ha =>
    mem_filter.2 ⟨(mem_filter.1 ha).1, (mem_filter.1 ha).2.trans hxy⟩
  rw [← (e.toOrderIso e_mono e_symm_mono).mu_eq_mu_of_Icc,
    Finset.mu_eq_neg_one_pow_card_sdiff (empty_subset _), sdiff_empty]

open Classical in
/-- *The Möbius function of a distributive lattice*: for `s ≤ t` in a locally finite
distributive lattice, `μ(s, t) = (-1) ^ k` if `t` is the join of the `k` atoms of `[s, t]` (every
`u ∈ [s, t]` lying above each `a` with `s ⋖ a ≤ t` is `t`), and `μ(s, t) = 0` otherwise. -/
theorem mu_distribLattice {L : Type*} [DistribLattice L] [LocallyFiniteOrder L] [DecidableEq L]
    {s t : L} (hst : s ≤ t) :
    mu ℤ s t = if ∀ u ∈ Icc s t, (∀ a, s ⋖ a → a ≤ t → a ≤ u) → u = t
      then (-1) ^ #{a ∈ Icc s t | s ⋖ a} else 0 := by
  split_ifs with h
  · exact mu_eq_neg_one_pow_of_forall hst h
  · -- Some `u < t` lies above every atom, so `μ(s, t)` vanishes.
    push Not at h
    obtain ⟨u, hu, hall, hne⟩ := h
    rw [mem_Icc] at hu
    exact mu_eq_zero_of_forall_covBy_le hu.1 (lt_of_le_of_ne hu.2 hne) hall

end IncidenceAlgebra
