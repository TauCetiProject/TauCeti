/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompleteSublattice
public import Mathlib.Order.SupIndep

/-!
# Supremum-independent families

This file develops the API for supremum-independent families. The complement results turn an
independent spanning family into complementary summands, enabling projections or retractions onto
individual members.

## Main declarations

* `Finset.SupIndep.isCompl_sup_erase`: a member of an independent finite family spanning a
  bounded lattice is complemented by the supremum of the other members.
* `iSupIndep.isCompl_biSup_ne`: a member of an independent family spanning a complete lattice is
  complemented by the supremum of the other members.
* `iSupIndep.sum_elim`: in a modular lattice, two independent families with disjoint suprema
  combine into an independent family indexed by the sum type.
* `iSupIndep_of_disjoint_iSup_succ`: in a complete modular lattice, an `ℕ`-indexed family is
  independent if `f 0` is disjoint from `⨆ k, f (k + 1)` and the tail is independent.
* `CompleteSublattice.iSupIndep_coe_iff`: a family in a complete sublattice is independent exactly
  when it is independent in the ambient lattice.
-/

public section

/-- In a bounded lattice, a member of an independent finite family whose supremum is `⊤` is
complemented by the supremum of the remaining members. -/
theorem Finset.SupIndep.isCompl_sup_erase {ι L : Type*} [Lattice L] [BoundedOrder L]
    [DecidableEq ι] {s : Finset ι} {f : ι → L} (hind : s.SupIndep f) (htop : s.sup f = ⊤)
    {i : ι} (hi : i ∈ s) : IsCompl (f i) ((s.erase i).sup f) where
  disjoint := Finset.supIndep_iff_disjoint_erase.1 hind i hi
  codisjoint := codisjoint_iff.2 <| by
    rw [← Finset.sup_insert, Finset.insert_erase hi, htop]

/-- In a complete lattice, a member of an independent family whose supremum is `⊤` is
complemented by the supremum of the remaining members. -/
theorem iSupIndep.isCompl_biSup_ne {ι L : Type*} [CompleteLattice L] {f : ι → L}
    (hind : iSupIndep f) (htop : ⨆ i, f i = ⊤) (i : ι) :
    IsCompl (f i) (⨆ j, ⨆ (_ : j ≠ i), f j) where
  disjoint := hind i
  codisjoint := codisjoint_iff.2 <| by
    rw [← iSup_split_single, htop]

/-- In a complete modular lattice, two independent families whose suprema are disjoint combine into
an independent family indexed by the sum of their index types. -/
theorem iSupIndep.sum_elim {ι κ L : Type*} [CompleteLattice L] [IsModularLattice L] {f : ι → L}
    {g : κ → L} (hf : iSupIndep f) (hg : iSupIndep g) (hfg : Disjoint (⨆ i, f i) (⨆ j, g j)) :
    iSupIndep (Sum.elim f g) := by
  rw [iSupIndep_def]
  rintro (i | j) <;> simp only [iSup_sum, Sum.elim_inl, Sum.elim_inr, ne_eq, Sum.inl.injEq,
    Sum.inr.injEq, reduceCtorEq, not_false_eq_true, iSup_pos]
  · refine (hf i).disjoint_sup_right_of_disjoint_sup_left (hfg.mono_left ?_)
    exact sup_le (le_iSup f i) (iSup₂_le fun i' _ ↦ le_iSup f i')
  · rw [sup_comm]
    refine (hg j).disjoint_sup_right_of_disjoint_sup_left (hfg.symm.mono_left ?_)
    exact sup_le (le_iSup g j) (iSup₂_le fun j' _ ↦ le_iSup g j')

/-- In a complete modular lattice, an `ℕ`-indexed family is independent if `f 0` is disjoint from
the supremum of its tail `k ↦ f (k + 1)` and the tail is independent. -/
theorem iSupIndep_of_disjoint_iSup_succ {L : Type*} [CompleteLattice L] [IsModularLattice L]
    {f : ℕ → L} (h0 : Disjoint (f 0) (⨆ k, f (k + 1)))
    (htail : iSupIndep fun k ↦ f (k + 1)) : iSupIndep f := by
  let g : ℕ → Unit ⊕ ℕ := fun | 0 => Sum.inl () | k + 1 => Sum.inr k
  have hg : Function.Injective g := fun a b hab ↦ by cases a <;> cases b <;> simp_all [g]
  have hcomp : Sum.elim (fun _ : Unit ↦ f 0) (fun k ↦ f (k + 1)) ∘ g = f := by
    funext k
    cases k <;> rfl
  rw [← hcomp]
  exact ((iSupIndep_subsingleton _).sum_elim htail (by simpa using h0)).comp hg

/-- A family in a complete sublattice is independent exactly when it is independent in the ambient
complete lattice. -/
theorem CompleteSublattice.iSupIndep_coe_iff {ι α : Type*} [CompleteLattice α]
    {L : CompleteSublattice α} {f : ι → L} : iSupIndep (fun i ↦ (f i : α)) ↔ iSupIndep f := by
  simp only [iSupIndep_def, CompleteSublattice.disjoint_iff, CompleteSublattice.coe_iSup]
