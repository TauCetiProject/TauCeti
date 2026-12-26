/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import TauCeti.Combinatorics.SimpleGraph.Bipartite.Semiregular
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Edge degree sums and bipartite semiregularity

The largest sum of endpoint degrees over the edges bounds the largest Laplacian eigenvalue.
On a connected bipartite graph, every edge attains this maximum exactly when the degrees are
constant on each side. This is the combinatorial condition in Brouwer and Haemers,
*Spectra of Graphs* (2012), Corollary 3.9.2.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

section LocallyFinite

variable [G.LocallyFinite] [H.LocallyFinite]

/-- Any two edges of a semiregular bipartite graph have the same degree sum. -/
theorem IsBipartiteSemiregular.degree_add_degree_eq (h : G.IsBipartiteSemiregular)
    {x y u v : V} (hxy : G.Adj x y) (huv : G.Adj u v) :
    G.degree x + G.degree y = G.degree u + G.degree v := by
  obtain ⟨c, hc⟩ := isBipartiteSemiregular_iff.mp h
  have h₁ := Bool.eq_not.mpr (c.valid hxy.symm)
  have h₂ := Bool.eq_not.mpr (c.valid huv.symm)
  by_cases hux : c u = c x
  · rw [hc u x hux, hc v y (by grind)]
  · have h := Bool.eq_not.mpr hux
    rw [hc u y (h.trans h₁.symm), hc v x (by simp [h₂, h]), add_comm]

/-- A preconnected graph is bipartite semiregular exactly when it is bipartite and
the sum of the endpoint degrees is constant on edges. -/
theorem Preconnected.isBipartiteSemiregular_iff (hG : G.Preconnected) :
    G.IsBipartiteSemiregular ↔ G.IsBipartite ∧
      ∃ k, ∀ x y, G.Adj x y → G.degree x + G.degree y = k := by
  constructor
  · intro h
    refine ⟨h.isBipartite, ?_⟩
    by_cases he : ∃ u v, G.Adj u v
    · obtain ⟨u, v, huv⟩ := he
      exact ⟨_, fun _ _ hxy ↦ h.degree_add_degree_eq hxy huv⟩
    · exact ⟨0, fun x y hxy ↦ (he ⟨x, y, hxy⟩).elim⟩
  · rintro ⟨hb, k, hsum⟩
    let c : G.Coloring Bool := hb.toColoring (by simp)
    refine SimpleGraph.isBipartiteSemiregular_iff.mpr ⟨c, fun x y hxy ↦ ?_⟩
    have hy : if c y = c x then G.degree y = G.degree x else G.degree y + G.degree x = k := by
      refine (hG x y).imp_of_adj (p := fun v ↦ if c v = c x then G.degree v = G.degree x
        else G.degree v + G.degree x = k) (fun u v huv hu ↦ ?_) (by simp)
      have hc := Bool.eq_not.mpr (c.valid huv.symm)
      have := hsum u v huv
      by_cases hu' : c u = c x
      · simp [hc, hu'] at hu ⊢
        omega
      · simp [hc, Bool.eq_not.mpr hu'] at hu ⊢
        omega
    symm
    simpa [hxy] using hy

variable [Fintype G.edgeSet] [Fintype H.edgeSet]

/-- The maximum sum of the degrees at the ends of an edge, or zero if there are no edges. -/
def maxEdgeDegreeSum (G : SimpleGraph V) [G.LocallyFinite] [Fintype G.edgeSet] : ℕ :=
  G.edgeFinset.sup (Sym2.lift ⟨fun x y ↦ G.degree x + G.degree y, fun _ _ ↦ Nat.add_comm _ _⟩)

theorem maxEdgeDegreeSum_def :
    G.maxEdgeDegreeSum = G.edgeFinset.sup
      (Sym2.lift ⟨fun x y ↦ G.degree x + G.degree y, fun _ _ ↦ Nat.add_comm _ _⟩) := (rfl)

/-- Bounding the maximum is equivalent to bounding the degree sum on every edge. -/
theorem maxEdgeDegreeSum_le_iff {k : ℕ} :
    G.maxEdgeDegreeSum ≤ k ↔ ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ k := by
  rw [maxEdgeDegreeSum_def, Finset.sup_le_iff]
  constructor
  · intro h x y hxy
    simpa using h s(x, y) (by simpa using hxy)
  · intro h e he
    induction e using Sym2.ind with | _ x y => simpa using h x y (by simpa using he)

theorem Adj.degree_add_degree_le_maxEdgeDegreeSum {x y : V} (h : G.Adj x y) :
    G.degree x + G.degree y ≤ G.maxEdgeDegreeSum :=
  maxEdgeDegreeSum_le_iff.mp le_rfl x y h

@[simp]
theorem maxEdgeDegreeSum_pos_iff : 0 < G.maxEdgeDegreeSum ↔ G ≠ ⊥ := by
  rw [ne_bot_iff_exists_adj]
  constructor
  · contrapose!
    intro hn
    exact maxEdgeDegreeSum_le_iff.mpr fun x y h ↦ (hn x y h).elim
  · rintro ⟨x, y, h⟩
    exact (Nat.add_pos_left h.degree_pos_left _).trans_le h.degree_add_degree_le_maxEdgeDegreeSum

@[simp]
theorem maxEdgeDegreeSum_eq_zero_iff : G.maxEdgeDegreeSum = 0 ↔ G = ⊥ := by
  exact not_iff_not.mp (Nat.pos_iff_ne_zero.symm.trans maxEdgeDegreeSum_pos_iff)

theorem Iso.maxEdgeDegreeSum_eq (e : G ≃g H) : G.maxEdgeDegreeSum = H.maxEdgeDegreeSum := by
  apply le_antisymm <;> apply maxEdgeDegreeSum_le_iff.mpr <;> intro x y h
  · simpa using (e.map_rel_iff.mpr h).degree_add_degree_le_maxEdgeDegreeSum
  · simpa using (e.symm.map_rel_iff.mpr h).degree_add_degree_le_maxEdgeDegreeSum

/-- If the graph has an edge, some edge attains the maximum degree sum. -/
theorem exists_adj_degree_add_degree_eq_maxEdgeDegreeSum (h : G ≠ ⊥) :
    ∃ x y, G.Adj x y ∧ G.degree x + G.degree y = G.maxEdgeDegreeSum := by
  obtain ⟨e, he, hmax⟩ := G.edgeFinset.exists_mem_eq_sup (edgeFinset_nonempty.mpr h)
    (Sym2.lift ⟨fun x y ↦ G.degree x + G.degree y, fun _ _ ↦ Nat.add_comm _ _⟩)
  induction e using Sym2.ind with
  | _ x y => exact ⟨x, y, by simpa using he, by simpa [maxEdgeDegreeSum_def] using hmax.symm⟩

/-- On a nonempty regular graph the maximum edge degree sum is twice the regular degree. -/
theorem IsRegularOfDegree.maxEdgeDegreeSum_eq [Nonempty V] {d : ℕ}
    (h : G.IsRegularOfDegree d) : G.maxEdgeDegreeSum = 2 * d := by
  by_cases hG : G = ⊥
  · obtain ⟨v⟩ := ‹Nonempty V›
    have hv := (G.degree_eq_zero_iff_notMem_support v).mpr (by simp [hG])
    rw [maxEdgeDegreeSum_eq_zero_iff.mpr hG, ← h v, hv, mul_zero]
  obtain ⟨x, y, _, heq⟩ := exists_adj_degree_add_degree_eq_maxEdgeDegreeSum hG
  rw [← heq, h x, h y, two_mul]

/-- In a semiregular bipartite graph all edges attain the maximum degree sum. -/
theorem IsBipartiteSemiregular.degree_add_degree_eq_maxEdgeDegreeSum
    (h : G.IsBipartiteSemiregular) {x y : V} (hxy : G.Adj x y) :
    G.degree x + G.degree y = G.maxEdgeDegreeSum := by
  obtain ⟨u, v, huv, heq⟩ := exists_adj_degree_add_degree_eq_maxEdgeDegreeSum
    (ne_bot_iff_exists_adj.mpr ⟨x, y, hxy⟩)
  exact (h.degree_add_degree_eq hxy huv).trans heq

end LocallyFinite

/-- Every edge contributes at most twice the maximum degree. -/
theorem maxEdgeDegreeSum_le_two_mul_maxDegree (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.maxEdgeDegreeSum ≤ 2 * G.maxDegree := by
  rw [two_mul]
  exact maxEdgeDegreeSum_le_iff.mpr fun x y _ ↦
    Nat.add_le_add (G.degree_le_maxDegree x) (G.degree_le_maxDegree y)

end SimpleGraph
