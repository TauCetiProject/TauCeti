/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.TwoLift
public import TauCeti.Combinatorics.SimpleGraph.Spectrum
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Multiplicity
import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.PerronFrobenius

/-!
# The adjacency spectrum of a 2-lift: connectedness and the Ramanujan property

By the theorem of Bilu and Linial (`SimpleGraph.charpoly_adjMatrix_twoLift`), the adjacency spectrum
of the 2-lift `G.twoLift s` consists of the old eigenvalues, those of `G`, and the new ones, those
of the signed adjacency matrix of `s`. So the lift is Ramanujan exactly when `G` is and the new
eigenvalues satisfy the Ramanujan bound. For a connected `d`-regular graph `G`, the lift is
connected exactly when `d` is not a new eigenvalue, since the multiplicity of `d` counts the
connected components.

## Main results

* `SimpleGraph.adjSpectrum_twoLift`: the adjacency spectrum of a 2-lift.
* `SimpleGraph.isRamanujan_twoLift_iff`: when a 2-lift is Ramanujan.
* `SimpleGraph.IsRegularOfDegree.connected_twoLift_iff`: when a 2-lift of a regular graph is
  connected.

## References

* Y. Bilu, N. Linial, *Lifts, discrepancy and nearly optimal spectral gap*, Combinatorica 26
  (2006), 495–519, §2 and Lemma 3.1.
-/

public section

open Matrix Polynomial

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  (s : G.edgeSet → ℤˣ)

/-- **Bilu–Linial.** The adjacency spectrum of a 2-lift is that of `G` together with that of the
signed adjacency matrix. -/
theorem adjSpectrum_twoLift :
    (G.twoLift s).adjSpectrum =
      G.adjSpectrum + ((G.signedAdjMatrix s).charpoly.map (Int.castRingHom ℝ)).roots := by
  rw [adjSpectrum_eq_roots_charpoly, adjSpectrum_eq_roots_charpoly, charpoly_adjMatrix_twoLift,
    charpoly_map, roots_mul (((charpoly_monic _).mul ((charpoly_monic _).map _)).ne_zero)]

/-- A 2-lift of `G` is Ramanujan exactly when `G` is Ramanujan and the eigenvalues of the signed
adjacency matrix satisfy the Ramanujan bound. -/
theorem isRamanujan_twoLift_iff {q : ℕ} :
    (G.twoLift s).IsRamanujan q ↔ G.IsRamanujan q ∧
      ∀ x : ℝ, ((G.signedAdjMatrix s).charpoly.map (Int.castRingHom ℝ)).IsRoot x →
        |x| ≠ q + 1 → |x| ≤ 2 * √q := by
  simp only [isRamanujan_iff_adjSpectrum, adjSpectrum_twoLift, Multiset.mem_add, or_imp,
    forall_and, mem_roots ((charpoly_monic (G.signedAdjMatrix s)).map _).ne_zero]

/-- A 2-lift of a `d`-regular graph is connected exactly when the graph is connected and `d` is not
an eigenvalue of the signed adjacency matrix. -/
theorem IsRegularOfDegree.connected_twoLift_iff {d : ℕ} (hd : G.IsRegularOfDegree d) :
    (G.twoLift s).Connected ↔ G.Connected ∧
      ¬((G.signedAdjMatrix s).charpoly.map (Int.castRingHom ℝ)).IsRoot d := by
  by_cases hG : G.Connected
  · -- The components are counted by the multiplicity of the eigenvalue `d`, which is `1` for `G`.
    rw [← card_connectedComponent_eq_one_iff,
      ← (hd.twoLift s).adjEigenMultiplicity_eq_card_connectedComponent,
      adjEigenMultiplicity_eq_count_adjSpectrum, adjSpectrum_twoLift, Multiset.count_add,
      hd.count_adjSpectrum_eq_one hG, Nat.add_eq_left, Multiset.count_eq_zero,
      mem_roots ((charpoly_monic _).map _).ne_zero]
    simp [hG]
  · exact iff_of_false
      (fun h ↦ hG (h.map (Hom.twoLiftProj s) fun v ↦ ⟨(v, false), by simp⟩)) fun h ↦ hG h.1

end SimpleGraph
