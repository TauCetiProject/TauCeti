/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import TauCeti.Combinatorics.SimpleGraph.Degree
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Bipartite semiregular graphs

A locally finite graph is *bipartite semiregular* (`SimpleGraph.IsBipartiteSemiregular`) when
it admits a proper colouring by `Bool` with constant degree on each colour class. The two
degrees may coincide, so this includes regular bipartite graphs.

Every edge joins the two colour classes, so all edges have the same degree sum. For a finite
edge set, this sum equals `SimpleGraph.maxEdgeDegreeSum`. Conversely, a preconnected bipartite
graph whose edges all have degree sum `s` is bipartite semiregular. Along a walk from `x` the
degree alternates between `d(x)` and `s - d(x)` while the colour alternates
(`SimpleGraph.Preconnected.isBipartiteSemiregular_iff_exists_degree_sum`).

Preconnectedness matters. The disjoint union of the star `K_{1,3}` and the `4`-cycle is bipartite
with degree sum `4` on every edge, but every colouring puts a vertex of the cycle, of degree `2`,
in the class of the centre of the star, of degree `3`.

Among finite connected graphs, the bipartite semiregular graphs are exactly those whose largest
Laplacian eigenvalue is the largest degree sum along an edge
(`SimpleGraph.Connected.largestLapEigenvalue_eq_maxEdgeDegreeSum_iff`).

## Main results

* `SimpleGraph.IsBipartiteSemiregular.degree_add_degree_eq_maxEdgeDegreeSum`: in a bipartite
  semiregular graph every edge `xy` has `d(x) + d(y) = maxEdgeDegreeSum`.
* `SimpleGraph.Preconnected.isBipartiteSemiregular_iff`: a preconnected graph is bipartite
  semiregular exactly when it is bipartite and every edge attains `maxEdgeDegreeSum`.
* `SimpleGraph.IsRegularOfDegree.isBipartiteSemiregular`: a regular bipartite graph is bipartite
  semiregular.
* `SimpleGraph.Iso.isBipartiteSemiregular_iff`: the notion is invariant under isomorphism.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer Universitext (2012),
  Corollary 3.9.2.
-/

public section

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]

/-- A graph is **bipartite semiregular** when it has a proper colouring by `Bool` whose colour
classes each have constant degree. -/
def IsBipartiteSemiregular : Prop :=
  ∃ c : G.Coloring Bool, Function.FactorsThrough (fun v ↦ G.degree v) c

variable {G}

/-- A graph is bipartite semiregular exactly when some colouring by `Bool` gives vertices of the
same colour the same degree. -/
theorem isBipartiteSemiregular_iff : G.IsBipartiteSemiregular ↔
    ∃ c : G.Coloring Bool, Function.FactorsThrough (fun v ↦ G.degree v) c :=
  Iff.rfl

/-- A bipartite semiregular graph is bipartite. -/
theorem IsBipartiteSemiregular.isBipartite (h : G.IsBipartiteSemiregular) : G.IsBipartite :=
  let ⟨c, _⟩ := h
  ⟨G.recolorOfEquiv finTwoEquiv.symm c⟩

/-- In a bipartite semiregular graph all edges have the same degree sum. -/
theorem IsBipartiteSemiregular.degree_add_degree_eq (h : G.IsBipartiteSemiregular) {x y x' y' : V}
    (hxy : G.Adj x y) (hxy' : G.Adj x' y') :
    G.degree x + G.degree y = G.degree x' + G.degree y' := by
  obtain ⟨c, hc⟩ := isBipartiteSemiregular_iff.mp h
  have h₁ := Bool.eq_not.mpr (c.valid hxy.symm)
  have h₂ := Bool.eq_not.mpr (c.valid hxy'.symm)
  by_cases hux : c x' = c x
  · exact congrArg₂ (· + ·) (hc hux.symm) (hc (by grind))
  · have h := Bool.eq_not.mpr hux
    rw [add_comm]
    exact congrArg₂ (· + ·) (hc (h₁.trans h.symm)) (hc (by simp [h₂, h]))

/-- A preconnected graph is bipartite semiregular exactly when it is bipartite and
the sum of the endpoint degrees is constant on edges. -/
theorem Preconnected.isBipartiteSemiregular_iff_exists_degree_sum (hG : G.Preconnected) :
    G.IsBipartiteSemiregular ↔ G.IsBipartite ∧
      ∃ k, ∀ x y, G.Adj x y → G.degree x + G.degree y = k := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (Function.isConst_iff_exists_forall_eq
      (f := fun e : G.Dart ↦ G.degree e.fst + G.degree e.snd)).mp
        fun e e' ↦ h.degree_add_degree_eq e.adj e'.adj
    exact ⟨h.isBipartite, k, fun x y hxy ↦ hk ⟨(x, y), hxy⟩⟩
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

section FiniteEdges

variable [Fintype G.edgeSet]

/-- In a bipartite semiregular graph every edge `xy` has `d(x) + d(y) = maxEdgeDegreeSum`. -/
theorem IsBipartiteSemiregular.degree_add_degree_eq_maxEdgeDegreeSum
    (h : G.IsBipartiteSemiregular) {x y : V} (hxy : G.Adj x y) :
    G.degree x + G.degree y = G.maxEdgeDegreeSum := by
  obtain ⟨x', y', hxy', heq⟩ :=
    G.exists_adj_degree_add_degree_eq_maxEdgeDegreeSum (ne_bot_iff_exists_adj.2 ⟨x, y, hxy⟩)
  exact (h.degree_add_degree_eq hxy hxy').trans heq

/-- A preconnected graph is bipartite semiregular exactly when it is bipartite and every edge
`xy` has `d(x) + d(y) = maxEdgeDegreeSum`. -/
theorem Preconnected.isBipartiteSemiregular_iff (hG : G.Preconnected) :
    G.IsBipartiteSemiregular ↔
      G.IsBipartite ∧ ∀ x y, G.Adj x y → G.degree x + G.degree y = G.maxEdgeDegreeSum := by
  refine ⟨fun h ↦ ⟨h.isBipartite, fun _ _ ↦ h.degree_add_degree_eq_maxEdgeDegreeSum⟩, ?_⟩
  exact fun ⟨hb, hs⟩ ↦ hG.isBipartiteSemiregular_iff_exists_degree_sum.2 ⟨hb, _, hs⟩

end FiniteEdges

/-- A regular bipartite graph is bipartite semiregular. -/
theorem IsRegularOfDegree.isBipartiteSemiregular {k : ℕ} (hr : G.IsRegularOfDegree k)
    (hb : G.IsBipartite) : G.IsBipartiteSemiregular :=
  let ⟨c⟩ := hb
  ⟨G.recolorOfEquiv finTwoEquiv c, fun x y _ ↦ (hr.degree_eq x).trans (hr.degree_eq y).symm⟩

variable {W : Type*} {H : SimpleGraph W} [H.LocallyFinite]

/-- Bipartite semiregularity transfers along a graph isomorphism. -/
theorem IsBipartiteSemiregular.of_iso (h : G.IsBipartiteSemiregular) (e : H ≃g G) :
    H.IsBipartiteSemiregular := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c.comap e.toHom, ?_⟩
  simpa [Function.comp_def] using hc.comp_right e

/-- Bipartite semiregularity is invariant under graph isomorphism. -/
theorem Iso.isBipartiteSemiregular_iff (e : G ≃g H) :
    G.IsBipartiteSemiregular ↔ H.IsBipartiteSemiregular :=
  ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

end SimpleGraph
