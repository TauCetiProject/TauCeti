/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.DomAct.Basic
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.Cycle.Colouring

/-!
# Counting colourings up to a group action

A colouring `f : α → κ` of a finite set is fixed by a permutation `π` of `α` when it is constant on
the orbits of `π`, so there are `|κ| ^ c(π)` fixed colourings, where `c(π)` is
`TauCeti.orbitCount π`, the number of cycles of `π`, fixed points included
(`Equiv.Perm.card_invariantColouring`, where `c(π)` is the number of parts of the full cycle type).
Burnside's lemma then counts the colourings of a finite set `α` by a finite set of colours `κ`,
up to the action of a finite group `G` on `α`:

`|G| * #((α → κ) / G) = ∑_{g ∈ G} |κ| ^ c(g)`.

The action need not be faithful: `c(g)` is the number of cycles of the permutation of `α` induced
by `g`.

## Main results

* `TauCeti.MulAction.natCard_mul_natCard_orbitRelQuotient_colouring`: the count of the orbits of a
  finite group on the colourings of a finite set by finitely many colours.

## References

* R. P. Stanley, *Enumerative Combinatorics, Vol. 2*, Corollary 7.24.6.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0), commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, file
  `EnumerativeCombinatorics/SymmetricFunction/PolyaEnumeration.lean`: the result is the
  counterpart of `card_orbitRel_quotient_fin_eq` there.
-/

public section

namespace TauCeti

open _root_.MulAction

/-- **Counting colourings up to a group action.** For a finite group `G` acting on a finite set
`α` and a finite set `κ` of colours, the order of `G` times the number of orbits of `G` on the
colourings `α → κ` is the sum over `g ∈ G` of `|κ|` to the power of the number of orbits of `g` on
`α`, fixed points included. -/
theorem MulAction.natCard_mul_natCard_orbitRelQuotient_colouring (G α κ : Type*) [Group G]
    [MulAction G α] [Fintype G] [Finite α] [Finite κ] :
    Nat.card G * Nat.card (orbitRel.Quotient Gᵈᵐᵃ (α → κ)) =
      ∑ g : G, Nat.card κ ^ orbitCount (toPerm g : Equiv.Perm α) := by
  classical
  have := Fintype.ofEquiv G (DomMulAct.mk (M := G))
  have := Fintype.ofFinite α
  have := Fintype.ofFinite (α → κ)
  have := Fintype.ofFinite (orbitRel.Quotient Gᵈᵐᵃ (α → κ))
  have hB := sum_card_fixedBy_eq_card_orbits_mul_card_group Gᵈᵐᵃ (α → κ)
  simp only [← Nat.card_eq_fintype_card] at hB
  rw [Nat.card_congr (DomMulAct.mk (M := G)), mul_comm, ← hB,
    ← (DomMulAct.mk (M := G)).sum_comp]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [orbitCount_def, ← Equiv.Perm.card_fullCycleType, ← Equiv.Perm.card_invariantColouring]
  -- A colouring is fixed by `g` exactly when it is constant along `g`.
  exact Nat.card_congr (Equiv.subtypeEquivRight fun f => by
    simp [funext_iff, DomMulAct.smul_apply])

end TauCeti
