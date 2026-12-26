/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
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

/-- A proper two-colouring exists with degrees constant on each colour class.
The two degrees may coincide. -/
def IsBipartiteSemiregular (G : SimpleGraph V) [G.LocallyFinite] : Prop :=
  ∃ c : G.Coloring Bool, ∀ x y, c x = c y → G.degree x = G.degree y

theorem isBipartiteSemiregular_iff :
    G.IsBipartiteSemiregular ↔
      ∃ c : G.Coloring Bool, ∀ x y, c x = c y → G.degree x = G.degree y := Iff.rfl

theorem IsBipartiteSemiregular.isBipartite (h : G.IsBipartiteSemiregular) : G.IsBipartite := by
  obtain ⟨c, _⟩ := h
  simpa [IsBipartite] using c.colorable

theorem IsBipartite.isBipartiteSemiregular (h : G.IsBipartite) {d : ℕ}
    (hd : G.IsRegularOfDegree d) : G.IsBipartiteSemiregular :=
  ⟨h.toColoring (by simp), fun x y _ ↦ (hd x).trans (hd y).symm⟩

theorem IsBipartiteSemiregular.of_iso (h : G.IsBipartiteSemiregular) (e : H ≃g G) :
    H.IsBipartiteSemiregular := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.comap e.toHom, fun x y hxy ↦ ?_⟩
  simpa using hc (e x) (e y) hxy

theorem Iso.isBipartiteSemiregular_iff (e : G ≃g H) :
    G.IsBipartiteSemiregular ↔ H.IsBipartiteSemiregular :=
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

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

/-- In a semiregular bipartite graph all edges attain the maximum degree sum. -/
theorem IsBipartiteSemiregular.degree_add_degree_eq_maxEdgeDegreeSum
    (h : G.IsBipartiteSemiregular) {x y : V} (hxy : G.Adj x y) :
    G.degree x + G.degree y = G.maxEdgeDegreeSum := by
  obtain ⟨c, hc⟩ := h
  refine hxy.degree_add_degree_le_maxEdgeDegreeSum.antisymm
    (maxEdgeDegreeSum_le_iff.mpr fun u v huv ↦ ?_)
  have h₁ := Bool.eq_not.mpr (c.valid hxy.symm)
  have h₂ := Bool.eq_not.mpr (c.valid huv.symm)
  by_cases hux : c u = c x
  · rw [hc u x hux, hc v y (by grind)]
  · have h := Bool.eq_not.mpr hux
    rw [hc u y (h.trans h₁.symm), hc v x (by simp [h₂, h]), add_comm]

/-- On a preconnected bipartite graph a constant edge degree sum forces the degrees
to alternate between two fixed values. -/
theorem Preconnected.isBipartiteSemiregular_iff (hG : G.Preconnected) :
    G.IsBipartiteSemiregular ↔ G.IsBipartite ∧
      ∀ x y, G.Adj x y → G.degree x + G.degree y = G.maxEdgeDegreeSum := by
  refine ⟨fun h ↦ ⟨h.isBipartite, fun _ _ ↦ h.degree_add_degree_eq_maxEdgeDegreeSum⟩, ?_⟩
  rintro ⟨hb, hsum⟩
  let c : G.Coloring Bool := hb.toColoring (by simp)
  refine ⟨c, fun x y hxy ↦ ?_⟩
  let S : Set V := {v | if c v = c x then G.degree v = G.degree x
    else G.degree v + G.degree x = G.maxEdgeDegreeSum}
  have hy : y ∈ S := by
    by_contra hn
    obtain ⟨u, hu, v, hv, huv⟩ :=
      hG.exists_adj_of_mem_of_notMem (s := S) (a := x) (by simp [S]) hn
    simp only [S, Set.mem_ofPred_eq] at hu hv
    have hc := Bool.eq_not.mpr (c.valid huv.symm)
    have := hsum u v huv
    by_cases hu' : c u = c x
    · simp [hc, hu'] at hu hv
      omega
    · simp [hc, Bool.eq_not.mpr hu'] at hu hv
      omega
  symm
  simpa [S, hxy] using hy

end LocallyFinite

/-- Every edge contributes at most twice the maximum degree. -/
theorem maxEdgeDegreeSum_le_two_mul_maxDegree (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.maxEdgeDegreeSum ≤ 2 * G.maxDegree := by
  rw [two_mul]
  exact maxEdgeDegreeSum_le_iff.mpr fun x y _ ↦
    Nat.add_le_add (G.degree_le_maxDegree x) (G.degree_le_maxDegree y)

end SimpleGraph
