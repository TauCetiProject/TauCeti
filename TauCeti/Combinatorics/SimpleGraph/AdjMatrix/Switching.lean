/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.TwoLift
import TauCeti.Combinatorics.SimpleGraph.Charpoly.Sum

/-!
# Switching a signing at a vertex

Switching a signing `s : G.edgeSet → ℤˣ` of a simple graph `G` at a vertex `v`
(`SimpleGraph.switchSigning`) negates the signs of the edges at `v` and keeps the others. The
2-lifts of `G` along `s` and along the switched signing are isomorphic, by the explicit
isomorphism `SimpleGraph.twoLiftSwitchSigningIso`, which exchanges the two vertices `(v, false)`
and `(v, true)` over `v` and fixes every other vertex. By the Bilu–Linial factorization
`SimpleGraph.charpoly_adjMatrix_twoLift`, the two signed adjacency matrices then have the same
characteristic polynomial, so the spectrum of a signed adjacency matrix depends only on the
switching class of the signing.

The extreme signings are covered by `SimpleGraph.twoLift_one` (two copies of `G`, with
`SimpleGraph.signedAdjMatrix_one`) and `SimpleGraph.twoLift_neg_one` (the bipartite double
cover, with `SimpleGraph.signedAdjMatrix_neg`).

## Main definitions

* `SimpleGraph.twoLiftSwitchSigningIso G s v`: the isomorphism of 2-lifts exchanging `(v, false)`
  and `(v, true)`.

## Main results

* `SimpleGraph.charpoly_signedAdjMatrix_switchSigning`: switching leaves the characteristic
  polynomial of the signed adjacency matrix unchanged.
* `SimpleGraph.twoLift_switchSigning`: there is an isomorphism of 2-lifts, and the characteristic
  polynomials agree.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, author's manuscript, 2025, §44.2,
  p. 350, for 2-lifts and their spectra.

The switching construction and its proof follow B. Braams, `lean-ASGT`,
`ASGT/ExpanderGraphs/Lifts.lean` (<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- The isomorphism from the 2-lift along the signing `s` switched at `v` to the 2-lift along
`s`: it exchanges the two vertices `(v, false)` and `(v, true)` over `v` and fixes every other
vertex. -/
def twoLiftSwitchSigningIso (s : G.edgeSet → ℤˣ) (v : V) :
    G.twoLift (G.switchSigning s v) ≃g G.twoLift s where
  toEquiv := Equiv.swap (v, false) (v, true)
  map_rel_iff' := by
    -- the swap flips the sheet over `v` and fixes the sheets over the other vertices
    have hf (p : V × Bool) :
        Equiv.swap (v, false) (v, true) p = (p.1, if v = p.1 then !p.2 else p.2) := by
      rcases p with ⟨x, b⟩
      by_cases hx : v = x
      · subst hx
        cases b <;> simp
      · simp [Equiv.swap_apply_def, hx, Ne.symm hx]
    have hneg (u : ℤˣ) : -u = 1 ↔ u ≠ 1 := by rw [Int.units_ne_iff_eq_neg, neg_eq_iff_eq_neg]
    rintro ⟨x, b⟩ ⟨y, c⟩
    simp only [hf, twoLift_adj]
    refine exists_congr fun hxy ↦ ?_
    have hne : x ≠ y := hxy.ne
    by_cases hx : v = x <;> by_cases hy : v = y
    · exact (hne (hx.symm.trans hy)).elim
    all_goals
      cases b <;> cases c <;>
        simp [Sym2.mem_iff, hx, hy, hneg, hne, hne.symm]

variable {G}

/-- The isomorphism `SimpleGraph.twoLiftSwitchSigningIso` exchanges `(v, false)` and `(v, true)`.
-/
@[simp]
theorem twoLiftSwitchSigningIso_apply (s : G.edgeSet → ℤˣ) (v : V) (p : V × Bool) :
    G.twoLiftSwitchSigningIso s v p = Equiv.swap (v, false) (v, true) p := (rfl)

variable (G)

/-- Switching a signing at a vertex leaves the characteristic polynomial of the signed adjacency
matrix unchanged. -/
@[simp]
theorem charpoly_signedAdjMatrix_switchSigning [Fintype V] [DecidableRel G.Adj]
    (s : G.edgeSet → ℤˣ) (v : V) :
    (signedAdjMatrix G (switchSigning G s v)).charpoly = (signedAdjMatrix G s).charpoly := by
  have h := Iso.charpoly_adjMatrix_eq ℤ (G.twoLiftSwitchSigningIso s v)
  rw [charpoly_adjMatrix_twoLift, charpoly_adjMatrix_twoLift] at h
  simpa using (charpoly_monic (G.adjMatrix ℤ)).isRegular.left h

/-- **Switching.** Switching a signing at a vertex `v` gives an isomorphic 2-lift and leaves the
characteristic polynomial of the signed adjacency matrix unchanged. The isomorphism used is
`SimpleGraph.twoLiftSwitchSigningIso`, which exchanges `(v, false)` and `(v, true)`. -/
theorem twoLift_switchSigning [Fintype V] [DecidableRel G.Adj]
    (s : G.edgeSet → ℤˣ) (v : V) :
    Nonempty (twoLift G (switchSigning G s v) ≃g twoLift G s) ∧
      (signedAdjMatrix G (switchSigning G s v)).charpoly = (signedAdjMatrix G s).charpoly :=
  ⟨⟨G.twoLiftSwitchSigningIso s v⟩, G.charpoly_signedAdjMatrix_switchSigning s v⟩

end SimpleGraph
