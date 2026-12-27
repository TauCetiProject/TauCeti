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
by merging those, by `Finpartition.mergeParts_sup_eq_mergeParts`.

The lattice is not modular in general, for instance not for `s = {0, 1, 2, 3}`.

## Main results

* `Finpartition.instIsUpperModularLattice`: the partitions of a finite set form an upper modular
  lattice.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, §3.3 (semimodular lattices)
  and Example 3.10.4 (the partition lattice).
* J. P. S. Kung, G.-C. Rota and C. H. Yan, *Combinatorics: The Rota Way*, Cambridge University
  Press, 2009 (the partition lattice as a geometric lattice).
-/

public section

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s : Finset α}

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
