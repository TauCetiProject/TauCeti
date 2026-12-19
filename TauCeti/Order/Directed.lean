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
# A directed family in a well-founded order attains its infimum

In a partial order whose strict order is well founded, a nonempty downward-directed family has a
least member: a minimal member is below every other member, by directedness. Whenever `sInf`
returns greatest lower bounds that exist (`OrderInfSet`), for instance in a complete
meet-semilattice, that least member is therefore the infimum of the family.

Mathlib's nearest statement is `CompleteLattice.IsSupClosedCompact`, which concludes `sSup s ∈ s`
from `WellFoundedGT` for a set closed under binary suprema. It is phrased for sup-closed sets, so
it does not directly cover an arbitrary directed family — a chain is directed but rarely closed —
and a directed family is what a descending filtration supplies.

A downward-directed family of sets need not attain its intersection, but it does as soon as one
member is finite. In fact, one member need only have finitely many points outside the intersection.

## Main results

* `Directed.exists_eq_iInf`: a nonempty downward-directed family in a partial order with
  `WellFoundedLT` and an `OrderInfSet` structure attains its infimum.
* `Directed.exists_eq_iInter_of_finite_sdiff`: finite excess over the intersection suffices.
* `Directed.exists_eq_iInter_of_finite`: a downward-directed family of sets with a finite member
  has a member equal to its intersection.
-/

public section

/-- **A nonempty downward-directed family in a well-founded partial order attains its infimum.**

The only property of `sInf` used is that it returns a greatest lower bound whenever one exists
(`OrderInfSet`), so this covers every complete meet-semilattice, in particular every complete
lattice.

Nonemptiness of the index is needed: over an empty index there is no member to attain the
infimum. (In a complete meet-semilattice that empty infimum is the top element.) -/
theorem Directed.exists_eq_iInf {α : Type*} [PartialOrder α] [OrderInfSet α] [WellFoundedLT α]
    {ι : Sort*} [Nonempty ι] {f : ι → α} (hf : Directed (· ≥ ·) f) : ∃ i, f i = ⨅ j, f j := by
  obtain ⟨a, hmin⟩ := exists_minimal_of_wellFoundedLT (· ∈ Set.range f) (Set.range_nonempty f)
  obtain ⟨i, rfl⟩ := hmin.1
  -- By directedness, a minimal member of the range is its least element, hence its infimum.
  exact ⟨i, (hf.directedOn_range.minimal_iff_isLeast.mp hmin).isGLB.iInf_eq.symm⟩

/-- A downward-directed family attains its intersection if a member has only finitely
many points outside the intersection. The common part can be infinite. -/
theorem Directed.exists_eq_iInter_of_finite_sdiff {ι : Sort*} {α : Type*} {S : ι → Set α}
    (hS : Directed (· ⊇ ·) S) {i₀ : ι} (h₀ : (S i₀ \ ⋂ j, S j).Finite) :
    ∃ i, S i = ⋂ j, S j := by
  let T := fun i ↦ S i \ ⋂ j, S j
  have hT : Directed (· ⊇ ·) T := fun i j ↦ by
    obtain ⟨k, hi, hj⟩ := hS i j
    exact ⟨k, fun _ h ↦ ⟨hi h.1, h.2⟩, fun _ h ↦ ⟨hj h.1, h.2⟩⟩
  have : Nonempty ι := ⟨i₀⟩
  have hdir : Directed (· ≥ ·) fun j ↦ (T j).encard := fun j k ↦
    (hT j k).imp fun _ h ↦ ⟨Set.encard_le_encard h.1, Set.encard_le_encard h.2⟩
  obtain ⟨i, hi⟩ := hdir.exists_eq_iInf
  have hle : ∀ j, (T i).encard ≤ (T j).encard := fun j ↦ hi.trans_le (iInf_le _ j)
  have hfin : (T i).Finite := Set.encard_lt_top_iff.1 ((hle i₀).trans_lt h₀.encard_lt_top)
  refine ⟨i, Set.Subset.antisymm (fun x hx ↦ ?_) (Set.iInter_subset _ i)⟩
  by_contra hn
  have hxi : x ∈ T i := ⟨hx, hn⟩
  apply hn
  refine Set.mem_iInter.mpr fun j ↦ ?_
  obtain ⟨k, hik, hjk⟩ := hT i j
  rw [← (hfin.subset hik).eq_of_subset_of_encard_le hik (hle k)] at hxi
  exact (hjk hxi).1

/-- **A downward-directed family of sets with a finite member attains its intersection**: some
member equals the intersection of all members.

Without a finiteness condition the conclusion can fail. The sets `Set.Ici n` of natural numbers
form a downward-directed family with empty intersection and no empty member. -/
theorem Directed.exists_eq_iInter_of_finite {ι α : Type*} {S : ι → Set α}
    (hS : Directed (· ⊇ ·) S) {i₀ : ι} (h₀ : (S i₀).Finite) : ∃ i, S i = ⋂ j, S j :=
  hS.exists_eq_iInter_of_finite_sdiff (h₀.subset Set.sdiff_subset)
