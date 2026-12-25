/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import TauCeti.Order.Atoms.Linked
public import TauCeti.Order.Partition.Finpartition
import TauCeti.Algebra.BigOperators.Multiset.Count
import TauCeti.Data.Nat.Choose.Monotone
import TauCeti.Order.Partition.Atoms

/-!
# Products of partition lattices determine their factors

Let `Π(s)` be the lattice of partitions of a finite set `s`, ordered by refinement. If the products
`Π(s₁) × ⋯ × Π(s_m)` and `Π(t₁) × ⋯ × Π(t_n)` are isomorphic as orders, then the sizes of the
`s_i` with at least two points are, up to order, the sizes of the `t_k` with at least two points.
Sets with at most one point have only one partition, so their number is not determined by the
product; it is once the sets are nonempty and `∑ #s_i = ∑ #t_k` is known. This is the reason why
the elements of an exponential structure have a well-defined type.

The two atoms of `Π(s)` with parts `{i, j}` and `{j, k}`, for different `i`, `j`, `k`, are linked:
a partition above both is above the atom with part `{i, k}`. So any two atoms of `Π(s)` are joined
by a chain of linked atoms, and an isomorphism of products matches the factors that have atoms,
together with their atoms. Such a factor `Π(s)` has `(#s).choose 2` atoms, which determines
`#s ≥ 2`.

## Main results

* `Finpartition.reflTransGen_linkedAtoms`: any two atoms of a partition lattice are joined by a
  chain of linked atoms.
* `OrderIso.exists_equiv_card_eq_of_pi_finpartition`: isomorphic products of partition lattices have
  matching factors, apart from those of sets with at most one point.
* `OrderIso.map_card_eq_of_pi_finpartition`: the multisets of sizes agree if the sets are nonempty
  and the sums of their sizes agree.
* `TauCeti.multiset_eq_of_orderIso_pi`: the same for the lattices of partitions of `Fin (b j)`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Section 5.5, the uniqueness of the type
  following Definition 5.5.1.
* R. P. Stanley, *Exponential structures*, Studies in Applied Mathematics 59 (1978), 73–82, §2.
* `TauCeti.multiset_eq_of_orderIso_pi` is the statement of
  `multiset_map_eq_of_orderIso_pi_setPartitionLattice` in
  `EnumerativeCombinatorics/ExponentialFormula/ExponentialStructureType.lean` of
  https://github.com/AxiomMath/EnumerativeCombinatorics (Colin Defant, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`. The proof there counts, for each `k ≥ 2`, the elements
  of rank `k - 1` above `k.choose 2` atoms; the proof here uses only the atoms.
-/

public section

open Finset Relation

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- The atoms of a partition lattice with parts `{i, j}` and `{j, k}` are equal or linked. -/
private theorem reflTransGen_linkedAtoms_pairPartition {i j k : α} {hij : {i, j} ⊆ s}
    {hjk : {j, k} ⊆ s} (hne : i ≠ j) (hne' : j ≠ k) :
    ReflTransGen TauCeti.LinkedAtoms (pairPartition s i j hij) (pairPartition s j k hjk) := by
  obtain rfl | hik := eq_or_ne i k
  · rw [(pairPartition_eq_pairPartition_iff (hkl := hjk) hne).2 (pair_comm i j)]
  refine .single (TauCeti.linkedAtoms_iff.2 ⟨isAtom_pairPartition_iff.2 hne,
    isAtom_pairPartition_iff.2 hne', fun R hR hR' => ?_⟩)
  have hsub : {i, k} ⊆ s := by grind
  rw [pairPartition_le_iff] at hR hR'
  refine ⟨pairPartition s i k hsub, isAtom_pairPartition_iff.2 hik, pairPartition_le_iff.2 ?_,
    (pairPartition_eq_pairPartition_iff hik).not.2 fun h => ?_,
    (pairPartition_eq_pairPartition_iff hik).not.2 fun h => ?_⟩
  · rwa [← R.part_eq_of_mem (R.part_mem.2 (hsub (mem_insert_self i _))) hR]
  -- The point `j` lies in `{i, j}` and in `{j, k}`, but not in `{i, k}`.
  all_goals
    have := Finset.ext_iff.1 h j
    grind

/-- Any two atoms of a partition lattice are joined by a chain of linked atoms. -/
theorem reflTransGen_linkedAtoms {P Q : Finpartition s} (hP : IsAtom P) (hQ : IsAtom Q) :
    ReflTransGen TauCeti.LinkedAtoms P Q := by
  obtain ⟨i, j, hij, hne, rfl⟩ := isAtom_iff_exists_pairPartition.1 hP
  obtain ⟨k, l, hkl, hne', rfl⟩ := isAtom_iff_exists_pairPartition.1 hQ
  obtain rfl | hjk := eq_or_ne j k
  · exact reflTransGen_linkedAtoms_pairPartition hne hne'
  · -- The atom with part `{j, k}` is linked to both.
    have hsub : {j, k} ⊆ s := by grind
    exact (reflTransGen_linkedAtoms_pairPartition (hjk := hsub) hne hjk).trans
      (reflTransGen_linkedAtoms_pairPartition hjk hne')

end Finpartition

section Pi

variable {ι κ : Type*} {α : ι → Type*} {β : κ → Type*} [∀ i, DecidableEq (α i)]
  [∀ k, DecidableEq (β k)] {s : ∀ i, Finset (α i)} {t : ∀ k, Finset (β k)}

/-- **Isomorphic products of partition lattices have matching factors.** An order isomorphism from
the product of the partition lattices of the finite sets `s i` to the product of those of the `t k`
gives a bijection between the indices of the sets with at least two points that preserves their
sizes. -/
theorem OrderIso.exists_equiv_card_eq_of_pi_finpartition
    (e : (∀ i, Finpartition (s i)) ≃o ∀ k, Finpartition (t k)) :
    ∃ σ : {i // 1 < #(s i)} ≃ {k // 1 < #(t k)},
      ∀ i : {i // 1 < #(s i)}, #(t (σ i)) = #(s i) := by
  obtain ⟨σ, hσ⟩ := e.exists_equiv_nonempty_isAtom_equiv
    (fun _ _ _ => Finpartition.reflTransGen_linkedAtoms)
    (fun _ _ _ => Finpartition.reflTransGen_linkedAtoms)
  let τ := (Equiv.subtypeEquivRight fun i => Finpartition.nonempty_isAtom_iff (s := s i)).symm.trans
    (σ.trans (Equiv.subtypeEquivRight fun k => Finpartition.nonempty_isAtom_iff (s := t k)))
  refine ⟨τ, fun i => ?_⟩
  obtain ⟨f⟩ := hσ ⟨i, Finpartition.nonempty_isAtom_iff.2 i.property⟩
  have hcard := Nat.card_congr f
  rw [Finpartition.natCard_isAtom, Finpartition.natCard_isAtom] at hcard
  exact ((Nat.strictMonoOn_choose two_ne_zero).injOn i.property.le (τ i).property.le hcard).symm

/-- **Products of partition lattices determine their factors.** If the product of the partition
lattices of the nonempty finite sets `s i` is isomorphic, as an order, to the product of those of
the nonempty finite sets `t k`, and the sums of the sizes of the sets agree, then the multisets of
their sizes agree. -/
theorem OrderIso.map_card_eq_of_pi_finpartition [Fintype ι] [Fintype κ]
    (e : (∀ i, Finpartition (s i)) ≃o ∀ k, Finpartition (t k)) (hs : ∀ i, (s i).Nonempty)
    (ht : ∀ k, (t k).Nonempty) (hsum : ∑ i, #(s i) = ∑ k, #(t k)) :
    univ.val.map (fun i => #(s i)) = univ.val.map fun k => #(t k) := by
  obtain ⟨σ, hσ⟩ := e.exists_equiv_card_eq_of_pi_finpartition
  have hbig : (univ.val.map fun i => #(s i)).filter (1 < ·) =
      (univ.val.map fun k => #(t k)).filter (1 < ·) := by
    simp only [Multiset.filter_map, ← filter_val, ← univ_val_map_subtype_restrict]
    rw [← Multiset.map_univ_val_equiv σ, Multiset.map_map]
    exact Multiset.map_congr rfl fun i _ => (hσ i).symm
  have hfilter (m : Multiset ℕ) (hm : ∀ a ∈ m, 0 < a) : m.filter (· ≠ 1) = m.filter (1 < ·) :=
    Multiset.filter_congr fun a ha => by have := hm a ha; omega
  -- The sizes different from `1` agree, and the sum determines the number of sizes equal to `1`.
  refine Multiset.eq_of_filter_ne_eq_of_sum_eq one_ne_zero ?_ hsum
  rw [hfilter _ (by simpa using hs), hfilter _ (by simpa using ht), hbig]

end Pi

/-- **Products of the partition lattices `Π_n` determine their factors.** If
`Π_{b₁} × ⋯ × Π_{b_m}` and `Π_{c₁} × ⋯ × Π_{c_{m'}}` are isomorphic as orders, where `Π_n` is the
lattice of partitions of `Fin n`, all `b j` and `c j` are positive and `∑ b j = ∑ c j`, then the
multisets of the `b j` and of the `c j` agree. -/
theorem TauCeti.multiset_eq_of_orderIso_pi {m m' : ℕ} (b : Fin m → ℕ) (c : Fin m' → ℕ)
    (hb : ∀ j, 0 < b j) (hc : ∀ j, 0 < c j) (hsum : ∑ j, b j = ∑ j, c j)
    (e : ((j : Fin m) → Finpartition (univ : Finset (Fin (b j)))) ≃o
      ((j : Fin m') → Finpartition (univ : Finset (Fin (c j))))) :
    univ.val.map b = univ.val.map c := by
  simpa using e.map_card_eq_of_pi_finpartition
    (fun j => card_pos.1 (by simpa using hb j)) (fun j => card_pos.1 (by simpa using hc j))
    (by simpa using hsum)
