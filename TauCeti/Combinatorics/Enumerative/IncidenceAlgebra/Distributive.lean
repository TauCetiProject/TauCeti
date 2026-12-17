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
-/

public section

open Finset

namespace IncidenceAlgebra

open Classical in
/-- *The Möbius function of a distributive lattice*: for `s ≤ t` in a locally finite
distributive lattice, `μ(s, t) = (-1) ^ k` if `t` is the join of the `k` atoms of `[s, t]` (every
`u ∈ [s, t]` lying above each `a` with `s ⋖ a ≤ t` is `t`), and `μ(s, t) = 0` otherwise. -/
theorem mu_distribLattice {L : Type*} [DistribLattice L] [LocallyFiniteOrder L] [DecidableEq L]
    {s t : L} (hst : s ≤ t) :
    mu ℤ s t = if ∀ u ∈ Icc s t, (∀ a, s ⋖ a → a ≤ t → a ≤ u) → u = t
      then (-1) ^ #{a ∈ Icc s t | s ⋖ a} else 0 := by
  split_ifs with h
  swap
  · -- Some `u < t` lies above every atom, so `μ(s, t)` vanishes.
    push Not at h
    obtain ⟨u, hu, hall, hne⟩ := h
    rw [mem_Icc] at hu
    exact mu_eq_zero_of_forall_covBy_le hu.1 (lt_of_le_of_ne hu.2 hne) hall
  set A := {a ∈ Icc s t | s ⋖ a} with hA_def
  have hA {a : L} : a ∈ A ↔ s ⋖ a ∧ a ≤ t := by
    rw [hA_def, mem_filter, mem_Icc]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.le, h.2⟩, h.1⟩⟩
  -- `φ B = s ⊔ ⨆ b ∈ B, b`, written as a fold since `L` need not have a bottom element.
  let φ : Finset L → L := fun B => B.fold (· ⊔ ·) s id
  have hφ_le {B : Finset L} {x : L} : φ B ≤ x ↔ s ≤ x ∧ ∀ b ∈ B, b ≤ x := by
    induction B using Finset.induction_on with
    | empty => simp [φ]
    | insert b B hb ih =>
      simp only [φ, fold_insert hb, id, sup_le_iff, mem_insert, forall_eq_or_imp] at ih ⊢
      rw [ih]
      tauto
  have hs_le (B : Finset L) : s ≤ φ B := (hφ_le.1 le_rfl).1
  have hle_φ {B : Finset L} {b : L} (hb : b ∈ B) : b ≤ φ B := (hφ_le.1 le_rfl).2 b hb
  -- Distributivity: `x ⊓ φ B = φ {b ∈ B | b ≤ x}`, since `x ⊓ b` is `b` or `s` for an atom `b`.
  have hinf {x : L} (hsx : s ≤ x) {B : Finset L} (hB : B ⊆ A) :
      x ⊓ φ B = φ {b ∈ B | b ≤ x} := by
    induction B using Finset.induction_on with
    | empty => simp [φ, hsx]
    | insert b B hb ih =>
      have hsb := (hA.1 (hB (mem_insert_self b B))).1
      rw [filter_insert]
      simp only [φ] at ih ⊢
      rw [fold_insert hb, id, inf_sup_left, ih ((subset_insert b B).trans hB)]
      split_ifs with hbx
      · rw [fold_insert fun h => hb (mem_filter.1 h).1, id, inf_eq_right.2 hbx]
      · obtain hs | hb' := hsb.eq_or_eq (le_inf hsx hsb.le) inf_le_right
        · rw [hs]
          exact sup_eq_right.2 (hs_le _)
        · exact absurd (hb' ▸ inf_le_left) hbx
  -- `φ A = t`: `φ A` lies in `[s, t]` and above every atom.
  have hφA : φ A = t := h _ (mem_Icc.2 ⟨hs_le A, hφ_le.2 ⟨hst, fun a ha => (hA.1 ha).2⟩⟩)
    fun a hsa hat => hle_φ (hA.2 ⟨hsa, hat⟩)
  let e : Set.Icc (∅ : Finset L) A ≃ Set.Icc s t :=
    { toFun := fun B => ⟨φ B, hs_le B, hφ_le.2 ⟨hst, fun b hb => (hA.1 (B.property.2 hb)).2⟩⟩
      invFun := fun x => ⟨{a ∈ A | a ≤ x}, empty_subset _, filter_subset _ _⟩
      left_inv := fun B => by
        refine Subtype.ext (Finset.ext fun a => ⟨fun ha => ?_, fun ha => ?_⟩)
        · obtain ⟨haA, haB⟩ := mem_filter.1 ha
          by_contra hnot
          -- An atom `a ∉ B` meets `φ B` in `s`, so `a ≤ φ B` forces `a = s`.
          have hfilter : ({b ∈ (B : Finset L) | b ≤ a} : Finset L) = ∅ := by
            refine filter_eq_empty_iff.2 fun b hb hba => hnot ?_
            have hsb := (hA.1 (B.property.2 hb)).1
            obtain hbs | hba' := (hA.1 haA).1.eq_or_eq hsb.le hba
            · exact absurd hbs hsb.lt.ne'
            · exact hba' ▸ hb
          have := hinf (hA.1 haA).1.le B.property.2
          rw [hfilter, inf_eq_left.2 haB] at this
          exact (hA.1 haA).1.lt.ne' this
        · exact mem_filter.2 ⟨B.property.2 ha, hle_φ ha⟩
      right_inv := fun x => by
        refine Subtype.ext ?_
        change φ {a ∈ A | a ≤ x} = x
        rw [← hinf x.property.1 Subset.rfl, hφA, inf_eq_left.2 x.property.2] }
  have e_mono : Monotone e := fun B B' hBB' =>
    hφ_le.2 ⟨hs_le _, fun b hb => hle_φ (hBB' hb)⟩
  have e_symm_mono : Monotone e.symm := fun x y hxy a ha => by
    obtain ⟨haA, hax⟩ := mem_filter.1 ha
    exact mem_filter.2 ⟨haA, hax.trans hxy⟩
  rw [← (e.toOrderIso e_mono e_symm_mono).mu_eq_mu_of_Icc,
    Finset.mu_eq_neg_one_pow_card_sdiff (empty_subset _), sdiff_empty]

end IncidenceAlgebra
