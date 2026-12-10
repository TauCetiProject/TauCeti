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

Switching a signing `s : G.edgeSet → ℤˣ` of a simple graph `G` at a vertex `v` negates the signs
of the edges at `v` and keeps the others. The 2-lifts of `G` along `s` and along the switched
signing are isomorphic: the isomorphism exchanges the two vertices `(v, false)` and `(v, true)`
over `v` and fixes every other vertex. By the Bilu–Linial factorization
`SimpleGraph.charpoly_adjMatrix_twoLift`, the two signed adjacency matrices then have the same
characteristic polynomial, so the spectrum of a signed adjacency matrix depends only on the
switching class of the signing.

The extreme signings are covered by `SimpleGraph.twoLift_one` (two copies of `G`, with
`SimpleGraph.signedAdjMatrix_one`) and `SimpleGraph.twoLift_neg_one` (the bipartite double
cover, with `SimpleGraph.signedAdjMatrix_neg`).

## Main definitions

* `SimpleGraph.switchSigning G s v`: the signing `s` switched at `v`.

## Main results

* `SimpleGraph.switchSigning_apply_of_mem`, `SimpleGraph.switchSigning_apply_of_notMem`: the
  signs of the edges at `v` are negated, the others kept.
* `SimpleGraph.switchSigning_switchSigning`: switching twice at the same vertex is the identity.
* `SimpleGraph.twoLift_switchSigning`: switching gives an isomorphic 2-lift and the same
  characteristic polynomial of the signed adjacency matrix.

## References

* D. A. Spielman, *Spectral and Algebraic Graph Theory*, author's manuscript, 2025, §44.2,
  p. 350.

The proof follows B. Braams, `lean-ASGT`, `ASGT/ExpanderGraphs/Lifts.lean`
(<https://github.com/bjbraams/lean-ASGT>).
-/

public section

open Matrix

namespace SimpleGraph

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Switching a signing `s` of `G` at the vertex `v` negates the signs of the edges at `v` and
keeps the signs of the other edges. -/
def switchSigning (s : G.edgeSet → ℤˣ) (v : V) : G.edgeSet → ℤˣ :=
  fun e ↦ if v ∈ (e : Sym2 V) then -s e else s e

variable {G}

/-- The sign of an edge after switching at `v`: negated if the edge contains `v`, unchanged
otherwise. -/
theorem switchSigning_apply (s : G.edgeSet → ℤˣ) (v : V) (e : G.edgeSet) :
    G.switchSigning s v e = if v ∈ (e : Sym2 V) then -s e else s e := (rfl)

/-- Switching at `v` negates the sign of an edge at `v`. -/
@[simp]
theorem switchSigning_apply_of_mem {s : G.edgeSet → ℤˣ} {v : V} {e : G.edgeSet}
    (h : v ∈ (e : Sym2 V)) : G.switchSigning s v e = -s e := by
  simp [switchSigning_apply, h]

/-- Switching at `v` keeps the sign of an edge not containing `v`. -/
@[simp]
theorem switchSigning_apply_of_notMem {s : G.edgeSet → ℤˣ} {v : V} {e : G.edgeSet}
    (h : v ∉ (e : Sym2 V)) : G.switchSigning s v e = s e := by
  simp [switchSigning_apply, h]

/-- Switching twice at the same vertex gives back the original signing. -/
@[simp]
theorem switchSigning_switchSigning (s : G.edgeSet → ℤˣ) (v : V) :
    G.switchSigning (G.switchSigning s v) v = s := by
  funext e
  by_cases h : v ∈ (e : Sym2 V) <;> simp [h]

variable (G)

/-- **Switching.** Switching a signing at a vertex `v` gives an isomorphic 2-lift, by the map
exchanging `(v, false)` and `(v, true)`, and leaves the characteristic polynomial of the signed
adjacency matrix unchanged (Spielman, §44.2). -/
theorem twoLift_switchSigning [Fintype V] [DecidableRel G.Adj]
    (s : G.edgeSet → ℤˣ) (v : V) :
    Nonempty (twoLift G (switchSigning G s v) ≃g twoLift G s) ∧
      (signedAdjMatrix G (switchSigning G s v)).charpoly = (signedAdjMatrix G s).charpoly := by
  let f (p : V × Bool) : V × Bool := (p.1, if v = p.1 then !p.2 else p.2)
  have hf : Function.Involutive f := by
    rintro ⟨x, b⟩
    by_cases hx : v = x <;> simp [f, hx]
  have hneg (u : ℤˣ) : -u = 1 ↔ u ≠ 1 := by
    rcases Int.units_eq_one_or u with h | h <;> simp [h]
  let e : twoLift G (switchSigning G s v) ≃g twoLift G s :=
    { toEquiv := hf.toPerm f
      map_rel_iff' := by
        rintro ⟨x, b⟩ ⟨y, c⟩
        simp only [Function.Involutive.coe_toPerm, twoLift_adj, f]
        refine exists_congr fun hxy ↦ ?_
        have hne : x ≠ y := hxy.ne
        by_cases hx : v = x <;> by_cases hy : v = y
        · exact (hne (hx.symm.trans hy)).elim
        all_goals
          cases b <;> cases c <;>
            simp [switchSigning, Sym2.mem_iff, hx, hy, hneg, hne, hne.symm] }
  have h := Iso.charpoly_adjMatrix_eq ℤ e
  rw [charpoly_adjMatrix_twoLift, charpoly_adjMatrix_twoLift] at h
  refine ⟨⟨e⟩, ?_⟩
  simpa using (charpoly_monic (G.adjMatrix ℤ)).isRegular.left h

end SimpleGraph
