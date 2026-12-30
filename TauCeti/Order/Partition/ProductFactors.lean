/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Multiset.Fintype
public import Mathlib.Order.Hom.Set
public import TauCeti.Order.Partition.Finpartition
import TauCeti.Algebra.BigOperators.Multiset.Filter
import TauCeti.Data.Multiset.Fintype
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.Data.Nat.Choose.Monotone
import TauCeti.Order.Atoms.Linked
import TauCeti.Order.Hom.Set
import TauCeti.Order.Partition.Atoms
import TauCeti.Order.Partition.Equiv
import TauCeti.Order.Partition.Fin
import TauCeti.Order.Pi

/-!
# Products of partition lattices determine their factors

Let `Π(s)` be the lattice of partitions of a finite set `s`, ordered by refinement. If the products
`Π(s₁) × ⋯ × Π(s_m)` and `Π(t₁) × ⋯ × Π(t_n)` are isomorphic as orders, then the sizes of the
`s_i` with at least two points are, up to order, the sizes of the `t_k` with at least two points.
Sets with at most one point have only one partition, so their number is not determined by the
product; it is once the sets are nonempty and `∑ #s_i = ∑ #t_k` is known. This is the reason why
the elements of an exponential structure have a well-defined type.

Any two atoms of `Π(s)` are joined by a chain of linked atoms
(`Finpartition.reflTransGen_linkedAtoms`), so an isomorphism of products matches the factors that
have atoms, together with their atoms. Such a factor `Π(s)` has `(#s).choose 2` atoms, which
determines `#s ≥ 2`.

## Main results

* `OrderIso.exists_equiv_card_eq_of_pi_finpartition`: isomorphic products of partition lattices have
  matching factors, apart from those of sets with at most one point.
* `OrderIso.map_card_eq_of_pi_finpartition`: the multisets of sizes agree if the sets are nonempty
  and the sums of their sizes agree.
* `TauCeti.multiset_eq_of_orderIso_pi`: the same for the lattices of partitions of `Fin (b j)`.
* `Finpartition.nonempty_orderIso_Iic_pi_iff`: the elements below a partition `σ` of a set with `n`
  elements form the product of the lattices of partitions of `Fin i` over the parts `i` of a
  partition `p` of `n` exactly when `p` consists of the block sizes of `σ`.
* `OrderIso.nonempty_orderIso_Icc_pi_iff`: the same for an interval `[ρ, π]` in a preorder, if the
  elements above `ρ` form the lattice of partitions of a set with `n` elements.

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
* The comparison of block sizes in `Finpartition.nonempty_orderIso_Iic_pi_iff` and
  `OrderIso.nonempty_orderIso_Icc_pi_iff` is adapted from
  `IsExponentialStructure.expType_parts_eq_map_card` in the same file, which treats the intervals of
  an exponential structure.
-/

public section

open Finset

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
    exact Multiset.map_univ_val_eq_of_equiv σ fun i => (hσ i).symm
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

/-- In the lattice of partitions of a finite set `s` with `n` elements, the elements below `σ` form
the product of the lattices of partitions of `Fin i` over the parts `i` of the partition `p` of `n`
exactly when `p` consists of the block sizes of `σ`. -/
@[simp]
theorem Finpartition.nonempty_orderIso_Iic_pi_iff {β : Type*} [DecidableEq β] {s : Finset β}
    {n : ℕ} (σ : Finpartition s) (hs : #s = n) (p : n.Partition) :
    Nonempty (Set.Iic σ ≃o ((i : p.parts) → Finpartition (univ : Finset (Fin i)))) ↔
      σ.parts.val.map card = p.parts := by
  obtain ⟨k⟩ := σ.nonempty_orderIso_Iic_fin
  have hσ : univ.val.map (fun B : σ.parts => #B.val) = σ.parts.val.map card := by
    rw [univ_eq_attach, attach_val]
    exact Multiset.attach_map_val' σ.parts.val card
  refine ⟨fun ⟨g⟩ => ?_, fun h => ?_⟩
  · have h := (k.symm.trans g).map_card_eq_of_pi_finpartition
      (fun B => card_pos.1 (by simpa using σ.nonempty_of_mem_parts B.property))
      (fun i => card_pos.1 (by simpa using p.parts_pos Multiset.coe_mem))
      (by simp only [card_fin]
          rw [sum_coe_sort σ.parts card, σ.sum_card_parts, hs, ← Multiset.sum_eq_sum_coe,
            p.parts_sum])
    simpa only [card_fin, Multiset.map_univ_coe, hσ] using h
  · obtain ⟨τ, hτ⟩ := Function.exists_equiv_of_map_univ_eq
      ((hσ.trans h).trans (Multiset.map_univ_coe p.parts).symm)
    exact ⟨(k.trans (.piCongrRight fun B =>
      Finpartition.congr (equivOfCardEq (by simpa using (congrFun hτ B).symm)))).trans
      (OrderIso.piCongrLeft' (fun i : p.parts => Finpartition (univ : Finset (Fin i))) τ.symm).symm⟩

/-- Let `e` be an isomorphism from the elements above `ρ` onto the lattice of partitions of a finite
set `s` with `n` elements, and let `ρ ≤ π`. The interval `[ρ, π]` is the product of the lattices of
partitions of `Fin i` over the parts `i` of the partition `p` of `n` exactly when `p` consists of
the block sizes of `e π`. -/
theorem OrderIso.nonempty_orderIso_Icc_pi_iff {α β : Type*} [Preorder α] [DecidableEq β] {ρ π : α}
    {s : Finset β} {n : ℕ} (e : Set.Ici ρ ≃o Finpartition s) (hρπ : ρ ≤ π) (hs : #s = n)
    (p : n.Partition) :
    Nonempty (Set.Icc ρ π ≃o ((i : p.parts) → Finpartition (univ : Finset (Fin i)))) ↔
      (e ⟨π, hρπ⟩).parts.val.map card = p.parts := by
  let k : Set.Icc ρ π ≃o Set.Iic (e ⟨π, hρπ⟩) :=
    (iicSubtypeIci ⟨π, hρπ⟩).symm.trans (e.subtypeEquiv fun _ => e.le_iff_le.symm)
  rw [← Finpartition.nonempty_orderIso_Iic_pi_iff _ hs]
  exact ⟨fun ⟨g⟩ => ⟨k.symm.trans g⟩, fun ⟨g⟩ => ⟨k.trans g⟩⟩
