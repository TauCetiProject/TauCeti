/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Partition.Cover
public import TauCeti.Order.Partition.Lattice

/-!
# The partition lattice is upper semimodular

The partitions of a finite set `s`, ordered by refinement, form an upper semimodular lattice: if `P`
covers `P ⊓ Q`, then `P ⊔ Q` covers `Q`. By the description of covers, `P` arises from `P ⊓ Q` by
merging two parts `b` and `c`. These lie in two different parts of `Q`, and `P ⊔ Q` arises from `Q`
by merging those. The second step is a general fact about joins: if `P` refines `Q`, joining `Q`
with the partition that merges two parts of `P` merges the parts of `Q` containing them.

The lattice is not modular in general, for instance not for `s = {0, 1, 2, 3}`.

## Main results

* `Finpartition.mergeParts_sup_eq_mergeParts`: the join of `Q` with a partition obtained by merging
  two parts of a refinement of `Q`.
* `Finpartition.instIsUpperModularLattice`: the partitions of a finite set form an upper modular
  lattice.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, §3.3 (semimodular lattices)
  and Example 3.10.4 (the partition lattice).
* J. P. S. Kung, G.-C. Rota and C. H. Yan, *Combinatorics: The Rota Way*, Cambridge University
  Press, 2009 (the partition lattice as a geometric lattice).
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s b c d e : Finset α} {P Q : Finpartition s}

/-- Let `P` refine `Q`, and let `d` and `e` be the parts of `Q` containing the parts `b` and `c` of
`P`. The join of `Q` with the partition obtained from `P` by merging `b` and `c` is obtained from
`Q` by merging `d` and `e`. The parts `d` and `e` may be equal, and then the join is `Q`. -/
theorem mergeParts_sup_eq_mergeParts (hPQ : P ≤ Q) (hb : b ∈ P.parts) (hc : c ∈ P.parts)
    (hd : d ∈ Q.parts) (he : e ∈ Q.parts) (hbd : b ⊆ d) (hce : c ⊆ e) :
    P.mergeParts hb hc ⊔ Q = Q.mergeParts hd he := by
  refine le_antisymm (sup_le ((mergeParts_le_iff hb hc).2 ⟨hPQ.trans (le_mergeParts hd he), d ∪ e,
    by simp, hbd.trans subset_union_left, hce.trans subset_union_right⟩) (le_mergeParts hd he)) ?_
  obtain ⟨-, f, hf, hbf, hcf⟩ := (mergeParts_le_iff hb hc).1
    (le_sup_left : P.mergeParts hb hc ≤ P.mergeParts hb hc ⊔ Q)
  -- The part `f` of the join contains `b` and `c`, so it is the part containing `d` and `e`.
  have key {t u : Finset α} (ht : t ∈ P.parts) (hu : u ∈ Q.parts) (htu : t ⊆ u) (htf : t ⊆ f) :
      u ⊆ f := by
    obtain ⟨g, hg, hug⟩ := (le_sup_right : Q ≤ P.mergeParts hb hc ⊔ Q) hu
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts ht
    rwa [eq_of_mem_parts _ hf hg (htf hx) (hug (htu hx))]
  exact (mergeParts_le_iff hd he).2 ⟨le_sup_right, f, hf, key hb hd hbd hbf, key hc he hce hcf⟩

/-- The partitions of a finite set, ordered by refinement, form an upper semimodular lattice. -/
instance instIsUpperModularLattice : IsUpperModularLattice (Finpartition s) where
  covBy_sup_of_inf_covBy {P Q} h := by
    obtain ⟨b, hb, c, hc, -, hP⟩ := covBy_iff.1 h
    replace hP : (P ⊓ Q).mergeParts hb hc = P := Finpartition.ext (by rw [hP, parts_mergeParts])
    obtain ⟨d, hd, hbd⟩ := (inf_le_right : P ⊓ Q ≤ Q) hb
    obtain ⟨e, he, hce⟩ := (inf_le_right : P ⊓ Q ≤ Q) hc
    have hsup : P ⊔ Q = Q.mergeParts hd he := by
      rw [← mergeParts_sup_eq_mergeParts inf_le_right hb hc hd he hbd hce, hP]
    rw [hsup]
    refine covBy_mergeParts hd he ?_
    -- If `b` and `c` lay in one part of `Q`, then `P` would refine `Q`.
    rintro rfl
    have hPQ : P ≤ Q := by
      rw [← hP]
      exact (mergeParts_le_iff hb hc).2 ⟨inf_le_right, d, hd, hbd, hce⟩
    exact h.ne (inf_eq_left.2 hPQ)

end Finpartition
