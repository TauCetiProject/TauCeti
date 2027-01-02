/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Bounds.Basic
public import Mathlib.Order.Minimal
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card

/-!
# Directed families: cofinal families, and attained infima

A family that is mutually cofinal with a directed family, for a transitive relation, is directed.

In a preorder whose strict order is well founded, a nonempty downward-directed set has a least
member: a minimal member is below every other member, by directedness. Whenever `sInf`
returns greatest lower bounds that exist (`OrderInfSet`), for instance in a complete
meet-semilattice, that least member is therefore the infimum of the family.

Mathlib's nearest statement is `CompleteLattice.IsSupClosedCompact`, which concludes `sSup s ∈ s`
from `WellFoundedGT` for a set closed under binary suprema. It is phrased for sup-closed sets, so
it does not directly cover an arbitrary directed family — a chain is directed but rarely closed —
and a directed family is what a descending filtration supplies.

A downward-directed family of sets need not attain its intersection, but it does as soon as one
member is finite: a member with the fewest elements lies inside every other member.

## Main results

* `Directed.of_forall_exists`: a family mutually cofinal with a directed family is directed.
* `DirectedOn.exists_isLeast_of_wellFoundedLT` and
  `DirectedOn.exists_isGreatest_of_wellFoundedGT`: a nonempty downward-directed set in a preorder
  with `WellFoundedLT` has a least element, and dually.
* `Directed.exists_eq_iInf`: a nonempty downward-directed family in a partial order with
  `WellFoundedLT` and an `OrderInfSet` structure attains its infimum.
* `Directed.exists_eq_iInter_of_finite`: a downward-directed family of sets with a finite member
  has a member equal to its intersection.
-/

public section

/-- A family `g` that is mutually cofinal with a directed family `f`, for a transitive relation, is
directed. For subsets `s ⊆ t` of a preorder this is `DirectedOn.of_isCofinalFor`. -/
theorem Directed.of_forall_exists {α : Type*} {r : α → α → Prop} [IsTrans α r] {ι κ : Sort*}
    {f : ι → α} {g : κ → α} (hf : Directed r f) (hgf : ∀ j, ∃ i, r (g j) (f i))
    (hfg : ∀ i, ∃ j, r (f i) (g j)) : Directed r g := fun j j' ↦ by
  obtain ⟨i, hi⟩ := hgf j
  obtain ⟨i', hi'⟩ := hgf j'
  obtain ⟨m, him, him'⟩ := hf i i'
  obtain ⟨n, hn⟩ := hfg m
  exact ⟨n, _root_.trans hi (_root_.trans him hn), _root_.trans hi' (_root_.trans him' hn)⟩

/-- Under the ascending chain condition, a nonempty upward-directed set has a greatest element. -/
theorem DirectedOn.exists_isGreatest_of_wellFoundedGT {α : Type*} [Preorder α] [WellFoundedGT α]
    {s : Set α} (hs : DirectedOn (· ≤ ·) s) (hne : s.Nonempty) : ∃ a, IsGreatest s a :=
  have ⟨a, ha⟩ := WellFoundedGT.exists_maximal inferInstance s hne
  ⟨a, hs.maximal_iff_isGreatest.1 ha⟩

/-- Under the descending chain condition, a nonempty downward-directed set has a least element. -/
theorem DirectedOn.exists_isLeast_of_wellFoundedLT {α : Type*} [Preorder α] [WellFoundedLT α]
    {s : Set α} (hs : DirectedOn (· ≥ ·) s) (hne : s.Nonempty) : ∃ a, IsLeast s a :=
  have ⟨a, ha⟩ := WellFoundedLT.exists_minimal inferInstance s hne
  ⟨a, hs.minimal_iff_isLeast.1 ha⟩

/-- **A nonempty downward-directed family in a well-founded partial order attains its infimum.**

The only property of `sInf` used is that it returns a greatest lower bound whenever one exists
(`OrderInfSet`), so this covers every complete meet-semilattice, in particular every complete
lattice.

Nonemptiness of the index is needed: over an empty index there is no member to attain the
infimum. (In a complete meet-semilattice that empty infimum is the top element.) -/
theorem Directed.exists_eq_iInf {α : Type*} [PartialOrder α] [OrderInfSet α] [WellFoundedLT α]
    {ι : Sort*} [Nonempty ι] {f : ι → α} (hf : Directed (· ≥ ·) f) : ∃ i, f i = ⨅ j, f j := by
  obtain ⟨a, h⟩ := hf.directedOn_range.exists_isLeast_of_wellFoundedLT (Set.range_nonempty f)
  obtain ⟨i, rfl⟩ := h.1
  exact ⟨i, h.isGLB.iInf_eq.symm⟩

/-- **A downward-directed family of sets with a finite member attains its intersection**: some
member equals the intersection of all members.

The finite member is needed: the sets `Set.Ici n` of natural numbers form a downward-directed
family with empty intersection and no empty member. -/
theorem Directed.exists_eq_iInter_of_finite {ι α : Type*} {S : ι → Set α}
    (hS : Directed (· ⊇ ·) S) {i₀ : ι} (h₀ : (S i₀).Finite) : ∃ i, S i = ⋂ j, S j := by
  -- A member with the fewest elements is finite, and directedness puts a member inside both it
  -- and any other member; having no fewer elements, that member equals it, so it lies inside
  -- every member.
  have : Nonempty ι := ⟨i₀⟩
  have hdir : Directed (· ≥ ·) fun j ↦ (S j).encard := fun j k ↦
    (hS j k).imp fun _ h ↦ ⟨Set.encard_le_encard h.1, Set.encard_le_encard h.2⟩
  obtain ⟨i, hi⟩ := hdir.exists_eq_iInf
  have hle : ∀ j, (S i).encard ≤ (S j).encard := fun j ↦ hi.trans_le (iInf_le _ j)
  have hfin : (S i).Finite := Set.encard_lt_top_iff.1 ((hle i₀).trans_lt h₀.encard_lt_top)
  refine ⟨i, Set.Subset.antisymm (Set.subset_iInter fun j ↦ ?_) (Set.iInter_subset _ i)⟩
  obtain ⟨k, hik, hjk⟩ := hS i j
  rw [← (hfin.subset hik).eq_of_subset_of_encard_le hik (hle k)]
  exact hjk
