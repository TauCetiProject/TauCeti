/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Factors
public import TauCeti.Combinatorics.Network.Eulerian.BEST
import TauCeti.Combinatorics.Digraph.PermArborescence

/-!
# Eulerian circuits of the digraph of a permutation

An arrow family `Q` is the digraph of a permutation `σ` of a finite vertex type when there is
exactly one arrow from `u` to `σ u` and no other arrow. Every vertex then has in-degree and
out-degree `1`, so the BEST theorem applies, and the arborescence count of the digraph of a
permutation shows that a given first arrow out of `s` begins exactly one Eulerian circuit when every
vertex lies in the cycle of `σ` through `s`, and none otherwise. In particular the directed cycle
`0 → 1 → ⋯ → n - 1 → 0`, the digraph of `finRotate n` (`TauCeti.isCycleOn_finRotate`), has exactly
one Eulerian circuit beginning with each arrow.

## Main results

* `TauCeti.ArrowWalk.card_isEulerianCircuit_head_eq_ite_sameCycle`: the number of Eulerian circuits
  beginning with a given arrow out of `s` is `1` if every vertex lies in the cycle of `σ` through
  `s`, and `0` otherwise.
* `TauCeti.ArrowWalk.card_isEulerianCircuit_eq_ite_sameCycle`: the same holds for the number of
  all Eulerian circuits at `s`.
* `TauCeti.ArrowWalk.card_isEulerianCircuit_head_eq_one_of_isCycleOn`: if `σ` is a single cycle
  on all vertices, each arrow begins exactly one Eulerian circuit.

## References

* R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February 2013,
  Theorem 10.2, p. 191.
-/

public section

open Finset

namespace TauCeti

namespace ArrowWalk

variable {V : Type*} {Q : V → V → Type*} [Fintype V] [∀ u v, Fintype (Q u v)] [DecidableEq V]
  {σ : Equiv.Perm V}

/-- In the digraph of a permutation every vertex has out-degree `1`. -/
private theorem outDegree_eq_one (hQ : ∀ u v, Fintype.card (Q u v) = if σ u = v then 1 else 0)
    (v : V) : outDegree Q v = 1 := by
  simp [outDegree_eq_sum, hQ]

/-- In the digraph of a permutation every vertex has in-degree `1`. -/
private theorem inDegree_eq_one (hQ : ∀ u v, Fintype.card (Q u v) = if σ u = v then 1 else 0)
    (v : V) : inDegree Q v = 1 := by
  simp [inDegree_eq_sum, hQ, ← Equiv.eq_symm_apply]

/-- In the digraph of a permutation the arborescence sum of the arrow counts at `s` is `1` if
every vertex lies in the cycle through `s`, and `0` otherwise. -/
private theorem arborescenceSum_card_eq_ite
    (hQ : ∀ u v, Fintype.card (Q u v) = if σ u = v then 1 else 0) (s : V) :
    arborescenceSum (fun u v ↦ Fintype.card (Q u v)) s =
      if ∀ v, σ.SameCycle v s then 1 else 0 := by
  rw [arborescenceSum_eq_ite_sameCycle (σ := σ)
    (fun u v _ huv ↦ by rw [hQ, ite_eq_right (Ne.symm huv)]) s]
  simp [hQ]

/-- **Eulerian circuits of the digraph of a permutation.** If there is exactly one arrow from each
`u` to `σ u` and no other arrow, the number of Eulerian circuits beginning with a given arrow out of
`s` is `1` if every vertex lies in the cycle of `σ` through `s`, and `0` otherwise. -/
theorem card_isEulerianCircuit_head_eq_ite_sameCycle
    (hQ : ∀ u v, Fintype.card (Q u v) = if σ u = v then 1 else 0) {s t : V} (e : Q s t) :
    Nat.card {c : ArrowWalk Q s s // c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩} =
      if ∀ v, σ.SameCycle v s then 1 else 0 := by
  rw [card_isEulerianCircuit_head_eq
    (fun v ↦ (inDegree_eq_one hQ v).trans (outDegree_eq_one hQ v).symm)
    (fun v ↦ (outDegree_eq_one hQ v).symm ▸ Nat.one_pos) e, arborescenceSum_card_eq_ite hQ]
  simp [outDegree_eq_one hQ]

/-- If there is exactly one arrow from each `u` to `σ u` and no other arrow, the number of
Eulerian circuits at `s` is `1` if every vertex lies in the cycle of `σ` through `s`, and `0`
otherwise. -/
theorem card_isEulerianCircuit_eq_ite_sameCycle
    (hQ : ∀ u v, Fintype.card (Q u v) = if σ u = v then 1 else 0) (s : V) :
    Nat.card {c : ArrowWalk Q s s // c.IsEulerianCircuit} =
      if ∀ v, σ.SameCycle v s then 1 else 0 := by
  rw [card_isEulerianCircuit_eq
    (fun v ↦ (inDegree_eq_one hQ v).trans (outDegree_eq_one hQ v).symm)
    (fun v ↦ (outDegree_eq_one hQ v).symm ▸ Nat.one_pos) s, arborescenceSum_card_eq_ite hQ]
  simp [outDegree_eq_one hQ]

omit [Fintype V] in
/-- **The directed cycle.** If `σ` is a single cycle on all vertices and there is exactly one arrow
from each `u` to `σ u` and no other arrow, each arrow begins exactly one Eulerian circuit. -/
theorem card_isEulerianCircuit_head_eq_one_of_isCycleOn [Finite V]
    (hQ : ∀ u v, Fintype.card (Q u v) = if σ u = v then 1 else 0) (hσ : σ.IsCycleOn Set.univ)
    {s t : V} (e : Q s t) :
    Nat.card {c : ArrowWalk Q s s // c.IsEulerianCircuit ∧ c.arrows.head? = some ⟨s, t, e⟩} =
      1 := by
  have := Fintype.ofFinite V
  rw [card_isEulerianCircuit_head_eq_ite_sameCycle hQ e,
    ite_eq_left fun v ↦ hσ.2 (Set.mem_univ v) (Set.mem_univ s)]

end ArrowWalk

end TauCeti
