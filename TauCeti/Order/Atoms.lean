/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Atoms
public import Mathlib.Order.SupIndep
public import Mathlib.Order.ModularLattice
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max

/-!
# Coatoms in covering sets and finite atom decompositions

In a coatomic order, a set that does not contain `⊤` has an element above each `x ≠ ⊤` exactly when
it contains every coatom. The crosscut theorem (`IncidenceAlgebra.mu_top_eq_sum_crosscut`)
expresses a Möbius value through the meets of the subsets of such a set.

In a bounded modular lattice that is complemented and satisfies the descending chain condition,
every element is the supremum of a finite independent family of atoms: split off an atom `a` of
the element `x`, meet a complement of `a` with `x`, which the modular law makes a complement of
`a` inside `x`, and recurse on that strictly smaller element.

Mathlib proves the corresponding statement for a *complete* lattice, where complementedness gives
atomisticity and the decomposition is an arbitrary supremum
(`exists_sSupIndep_of_sSup_atoms`, made finite by `WellFoundedGT.finite_of_sSupIndep`). The
descending chain condition makes the family finite from the start, which is what lattices without
arbitrary suprema — lattices of subobjects closed under finite meets and joins only — need.

## Main declarations

* `TauCeti.forall_ne_top_exists_le_iff_coatoms_subset`: if `⊤ ∉ X`, then every `x ≠ ⊤` lies below
  an element of `X` if and only if `X` contains every coatom.
  `TauCeti.forall_ne_bot_exists_le_iff_atoms_subset` is the dual statement about atoms.
* `TauCeti.exists_finset_isAtom_sup_eq`: in a complemented modular lattice satisfying the
  descending chain condition, every element is the supremum of a finite independent family of
  atoms.
* `TauCeti.exists_isCompl_finset_sup_of_isAtom`: if a finite family of atoms has supremum `⊤`, every
  element has a complement that is the supremum of a subfamily.
* `TauCeti.exists_subset_supIndep_sup_eq_of_isAtom`: in a modular lattice, a finite family of atoms
  has an independent subfamily with the same supremum.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., §3.9 (crosscuts and coatoms).
* C. Defant, AxiomMath, *EnumerativeCombinatorics*,
  `EnumerativeCombinatorics/IncidenceAlgebra/MoebiusAlgebra.lean`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0,
  <https://github.com/AxiomMath/EnumerativeCombinatorics>:
  `forall_ne_top_exists_le_iff_coatoms_subset` is adapted from its `crosscut_iff_coatoms_subset`.
-/

public section

namespace TauCeti

/-- In a coatomic order, let `X` be a set that does not contain `⊤`. Every `x ≠ ⊤` lies below an
element of `X` if and only if `X` contains every coatom. -/
@[to_dual /-- In an atomic order, let `X` be a set that does not contain `⊥`. Every `x ≠ ⊥` lies
above an element of `X` if and only if `X` contains every atom. -/]
theorem forall_ne_top_exists_le_iff_coatoms_subset {α : Type*} [PartialOrder α] [OrderTop α]
    [IsCoatomic α] {X : Set α} (hX : ⊤ ∉ X) :
    (∀ x ≠ ⊤, ∃ c ∈ X, x ≤ c) ↔ {c | IsCoatom c} ⊆ X := by
  refine ⟨fun h c hc => ?_, fun h x hx => ?_⟩
  · obtain ⟨d, hd, hcd⟩ := h c hc.1
    exact (hc.le_iff_eq fun hd' => hX (hd' ▸ hd)).1 hcd ▸ hd
  · obtain ⟨c, hc, hxc⟩ := (eq_top_or_exists_le_coatom x).resolve_left hx
    exact ⟨c, h hc, hxc⟩

variable {L : Type*} [Lattice L] [BoundedOrder L] [IsModularLattice L] [ComplementedLattice L]
  [WellFoundedLT L]

/-- **Finite atom decomposition.** In a bounded modular lattice which is complemented and
satisfies the descending chain condition, every element is the supremum of a finite independent
family of atoms. This is semisimplicity for a lattice of subobjects: `x` is the direct sum of
finitely many simple subobjects. -/
theorem exists_finset_isAtom_sup_eq (x : L) :
    ∃ s : Finset L, (∀ a ∈ s, IsAtom a) ∧ s.SupIndep id ∧ s.sup id = x := by
  classical
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    obtain rfl | ⟨a, ha, hax⟩ := eq_bot_or_exists_atom_le x
    · exact ⟨∅, by simp⟩
    obtain ⟨b, hb⟩ := exists_isCompl a
    -- the meet of `x` with a complement of `a` is a complement of `a` inside `x`
    have hdisj : Disjoint a (b ⊓ x) := hb.disjoint.mono_right inf_le_left
    have hlt : b ⊓ x < x :=
      inf_le_right.lt_of_ne fun h ↦ ha.1 <| hdisj.eq_bot_of_le <| hax.trans h.ge
    obtain ⟨s, hatom, hindep, hssup⟩ := ih _ hlt
    refine ⟨insert a s, (Finset.forall_mem_insert _ _ _).2 ⟨ha, hatom⟩,
      hindep.insert (hssup ▸ hdisj), ?_⟩
    simp [hssup, ← sup_inf_assoc_of_le _ hax, hb.sup_eq_top]

section Complement

variable {α : Type*} [Lattice α] [BoundedOrder α] [IsModularLattice α]

/-- **Complements from a generating family of atoms.** In a bounded modular lattice, if a finite
family of atoms has supremum `⊤`, then every element has a complement that is the supremum of a
subfamily: a subfamily maximal among those whose supremum is disjoint from the element. -/
theorem exists_isCompl_finset_sup_of_isAtom {ι : Type*} [Fintype ι] {N : ι → α}
    (hN : ∀ i, IsAtom (N i)) (htop : Finset.univ.sup N = ⊤) (x : α) :
    ∃ s : Finset ι, IsCompl x (s.sup N) := by
  classical
  obtain ⟨s, hs, hmax⟩ :=
    (Finset.univ.powerset.filter fun t ↦ Disjoint x (t.sup N)).exists_max_image
      Finset.card ⟨∅, by simp⟩
  have hdis : Disjoint x (s.sup N) := (Finset.mem_filter.1 hs).2
  refine ⟨s, hdis, codisjoint_iff.2 (eq_top_iff.2 ?_)⟩
  rw [← htop]
  refine Finset.sup_le fun j _ ↦ ?_
  by_contra hj
  -- Otherwise `N j` could be added to the subfamily, contradicting maximality.
  have hdj : Disjoint (N j) (x ⊔ s.sup N) := (hN j).not_le_iff_disjoint.1 hj
  have hjs : j ∉ s := fun h ↦ hj (le_sup_of_le_right (Finset.le_sup h))
  have hins : Disjoint x ((insert j s).sup N) := by
    rw [Finset.sup_insert, sup_comm]
    exact hdis.disjoint_sup_right_of_disjoint_sup_left hdj.symm
  have := hmax (insert j s)
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hins⟩)
  rw [Finset.card_insert_of_notMem hjs] at this
  lia

end Complement

/-- **Independent subfamilies of atoms.** In a modular lattice with a bottom element, a finite
family of atoms has an independent subfamily with the same supremum. -/
theorem exists_subset_supIndep_sup_eq_of_isAtom {α ι : Type*} [Lattice α] [OrderBot α]
    [IsModularLattice α] {N : ι → α} (s : Finset ι) (hN : ∀ i ∈ s, IsAtom (N i)) :
    ∃ t ⊆ s, t.SupIndep N ∧ t.sup N = s.sup N := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨∅, subset_rfl, Finset.supIndep_empty _, rfl⟩
  | insert i s _ ih =>
    obtain ⟨t, hts, hind, hsup⟩ := ih fun j hj ↦ hN j (Finset.mem_insert_of_mem hj)
    -- Keep the new atom exactly when it does not already lie below the supremum of `t`.
    rw [Finset.sup_insert, ← hsup]
    by_cases hle : N i ≤ t.sup N
    · exact ⟨t, hts.trans (Finset.subset_insert _ _), hind, (sup_eq_right.2 hle).symm⟩
    · exact ⟨insert i t, Finset.insert_subset_insert _ hts,
        hind.insert ((hN i (Finset.mem_insert_self _ _)).not_le_iff_disjoint.1 hle),
        Finset.sup_insert⟩

end TauCeti
