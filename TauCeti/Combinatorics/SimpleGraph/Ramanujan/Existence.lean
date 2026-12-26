/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.TwoLift
public import TauCeti.Combinatorics.SimpleGraph.Ihara.Ramanujan
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.GoodSigning
import TauCeti.Combinatorics.SimpleGraph.Bipartite.Basic
import TauCeti.Combinatorics.SimpleGraph.Covering
import TauCeti.Combinatorics.SimpleGraph.Spectrum.CompleteMultipartite
import TauCeti.Combinatorics.SimpleGraph.Spectrum.TwoLift

/-!
# Bipartite Ramanujan graphs of every degree

For every `d ≥ 3` there are arbitrarily large connected `d`-regular bipartite Ramanujan graphs
(Marcus, Spielman and Srivastava). The construction starts from `K_{d,d}` and doubles the number of
vertices at each step: a connected bipartite `d`-regular Ramanujan graph has a signing whose signed
adjacency matrix has all its eigenvalues in `[-2 √(d - 1), 2 √(d - 1)]`
(`SimpleGraph.IsBipartite.exists_forall_isRoot_charpoly_signedAdjMatrix_abs_le`), and the 2-lift
along this signing is again Ramanujan. It is `d`-regular and bipartite as a 2-lift, and connected
because `2 √(d - 1) < d` for `d ≥ 3`. For `d = 2` this inequality fails, and the lift can be
disconnected.

Without connectedness the statement would be trivial, since disjoint copies of `K_{d,d}` are
`d`-regular, bipartite and Ramanujan. By Ihara's theorem
(`SimpleGraph.isRamanujan_iff_satisfiesRiemannHypothesis`), the Ihara zeta functions of these graphs
satisfy the Riemann hypothesis.

## Main results

* `SimpleGraph.IsRamanujan.exists_isRamanujan_twoLift`: a connected bipartite regular Ramanujan
  graph of degree at least `3` has a connected Ramanujan 2-lift.
* `SimpleGraph.exists_connected_isBipartite_isRamanujan`: for `d ≥ 3` and every `k` there is a
  connected bipartite `d`-regular Ramanujan graph on `2 d 2 ^ k` vertices.

## References

* A. W. Marcus, D. A. Spielman, N. Srivastava, *Interlacing families I: bipartite Ramanujan
  graphs of all degrees*, Ann. of Math. 182 (2015), 307–325; arXiv:1304.4132v2, Lemma 5.4 and
  Theorem 5.5 (p. 9).
-/

public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A connected bipartite `(q + 1)`-regular Ramanujan graph with `q ≥ 2` has a signing whose 2-lift
is again Ramanujan and connected. -/
theorem IsRamanujan.exists_isRamanujan_twoLift {q : ℕ} (hR : G.IsRamanujan q) (hq : 2 ≤ q)
    (hG : G.IsRegularOfDegree (q + 1)) (hb : G.IsBipartite) (hc : G.Connected) :
    ∃ s : G.edgeSet → ℤˣ, (G.twoLift s).IsRamanujan q ∧ (G.twoLift s).Connected := by
  obtain ⟨s, hs⟩ := hb.exists_forall_isRoot_charpoly_signedAdjMatrix_abs_le (d := q + 1)
    (by omega) fun v ↦ (hG v).le
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] at hs
  refine ⟨s, (isRamanujan_twoLift_iff s).2 ⟨hR, fun x hx _ ↦ hs x hx⟩,
    (hG.connected_twoLift_iff s).2 ⟨hc, fun h ↦ ?_⟩⟩
  -- The degree `q + 1` exceeds `2 √q`, so it is not an eigenvalue of the signed adjacency matrix.
  have h1 := (le_abs_self _).trans (hs _ h)
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  push_cast at h1
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q), sq_nonneg (√(q : ℝ) - 1)]

/-- Transport a connected bipartite regular Ramanujan graph on `n` vertices to `Fin n`. -/
private theorem exists_fin_of_card_eq {q d n : ℕ} (hn : Fintype.card V = n)
    (hG : G.IsRegularOfDegree d) (hb : G.IsBipartite) (hc : G.Connected) (hR : G.IsRamanujan q) :
    ∃ H : SimpleGraph (Fin n), ∃ _ : DecidableRel H.Adj,
      H.IsRegularOfDegree d ∧ H.IsBipartite ∧ H.Connected ∧ H.IsRamanujan q := by
  classical
  let e := G.overFinIso hn
  exact ⟨G.overFin hn, inferInstance, e.symm.isCovering_toHom.isRegularOfDegree hG,
    Colorable.of_hom e.symm.toHom hb, e.connected_iff.1 hc, e.isRamanujan_iff.1 hR⟩

/-- **Bipartite Ramanujan graphs of every degree** (Marcus–Spielman–Srivastava). For every `d ≥ 3`
and every `k` there is a connected bipartite `d`-regular Ramanujan graph on `2 d 2 ^ k` vertices.
Its Ihara zeta function satisfies the Riemann hypothesis. -/
theorem exists_connected_isBipartite_isRamanujan {d : ℕ} (hd : 3 ≤ d) (k : ℕ) :
    ∃ G : SimpleGraph (Fin (2 * d * 2 ^ k)), ∃ _ : DecidableRel G.Adj,
      G.IsRegularOfDegree d ∧ G.IsBipartite ∧ G.Connected ∧ G.IsRamanujan (d - 1) ∧
        G.SatisfiesRiemannHypothesis (d - 1) := by
  obtain ⟨q, rfl⟩ : ∃ q, d = q + 1 := ⟨d - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  suffices h : ∃ G : SimpleGraph (Fin (2 * (q + 1) * 2 ^ k)), ∃ _ : DecidableRel G.Adj,
      G.IsRegularOfDegree (q + 1) ∧ G.IsBipartite ∧ G.Connected ∧ G.IsRamanujan q by
    obtain ⟨G, _, hG, hb, hc, hR⟩ := h
    exact ⟨G, inferInstance, hG, hb, hc, hR,
      (isRamanujan_iff_satisfiesRiemannHypothesis (by omega) hG).1 hR⟩
  induction k with
  | zero =>
    exact exists_fin_of_card_eq
      (G := completeBipartiteGraph (Fin (q + 1)) (Fin (q + 1))) (by simp; ring)
      (by simpa using isRegularOfDegree_completeBipartiteGraph (α := Fin (q + 1)) rfl)
      (IsBipartite.completeBipartiteGraph _ _) (connected_completeBipartiteGraph _ _)
      (isRamanujan_completeBipartiteGraph (Fintype.card_fin _) (Fintype.card_fin _))
  | succ k ih =>
    obtain ⟨G, _, hG, hb, hc, hR⟩ := ih
    obtain ⟨s, hRs, hcs⟩ := hR.exists_isRamanujan_twoLift (by omega) hG hb hc
    exact exists_fin_of_card_eq (by simp [pow_succ, mul_assoc]) (hG.twoLift s) (hb.twoLift s) hcs
      hRs

end SimpleGraph
