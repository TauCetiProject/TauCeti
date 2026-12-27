/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Graph.Bipartition
public import TauCeti.Combinatorics.Graph.Incidence.Isomorphism
public import TauCeti.Combinatorics.Graph.Matching.Basic
public import TauCeti.Combinatorics.Network.Menger.SetToSet
import Mathlib.Algebra.GroupWithZero.Indicator

/-!
# Multiset capacitated matchings and Kőnig's theorem

Let `G : Graph α β` be a multigraph with finitely many actual edges and let `b v : ℕ` be a capacity
on every actual vertex. A *multiset capacitated matching* assigns a multiplicity `x e : ℕ` to every
actual edge so that, at every actual vertex `v`, the edges incident with `v` have total multiplicity
at most `b v`; its *size* is `∑ e, x e`. An edge may be used repeatedly, whether or not the graph
has parallel edges, and a loop at `v` counts once towards the usage of `v`. A *vertex cover* is a
set of actual vertices meeting every edge, and the weight of a finite cover `C` is
`∑ v ∈ C, b v`. At `b = 1` a multiset capacitated matching uses every edge at most once and no two
edges with a common end. In a loopless graph this gives an ordinary matching. At unit capacity
the weight of a cover is its size.

This file proves the multiset capacitated form of Kőnig's theorem for bipartite multigraphs: some
multiset capacitated matching has size equal to the weight of some vertex cover. Every multiset
capacitated matching has size at most the weight of every vertex cover, so this matching is then
largest and this cover of least weight. Weak duality holds in every multigraph, with loops; only
attainment needs the bipartition. Zero capacities, isolated vertices, empty sides and the empty
graph are all allowed.

For a bipartition `L, R`, direct every edge from its end in `L`. Packings of the vertex-capacitated
set-to-set form of Menger's theorem between `L` and `R` with the capacities `b` then give multiset
capacitated matchings of the same size and vice versa, preserving the usage of every vertex.
Vertex covers are exactly the separators of this arrow family. These correspondences carry
Menger's theorem over to Kőnig's theorem.

## Main definitions

* `Graph.IsCapacitatedMatching G b x`: the edge multiplicities `x` form a multiset capacitated
  matching for the vertex capacities `b`.
* `Graph.matchingEquivUnitCapacitated`: in a loopless multigraph, ordinary matchings correspond to
  unit-capacity multiset matchings through their characteristic functions.

## Main results

* `Graph.Iso.isCapacitatedMatching_comp_iff`, `Graph.Iso.isCapacitatedMatching_comp_symm_iff`:
  pulling vertex capacities and edge multiplicities back, or pushing them forward, along a graph
  isomorphism preserves and reflects multiset capacitated matchings.
* `Graph.IsCapacitatedMatching.sum_le_sum_of_isVertexCover`: **weak duality**, the size of a
  multiset capacitated matching is at most the weight of any vertex cover.
* `Graph.IsCapacitatedMatching.isMatching`: in a loopless multigraph, the edges used by a multiset
  capacitated matching for unit capacities form a matching, and a perfect one when every actual
  vertex is used exactly once (`Graph.isPerfectMatching_of_sum_incidentEdges_eq_one`).
* `Graph.IsBipartition.isVertexCover_iff_forall_not_reachableAvoiding`: for a bipartition `L, R`,
  vertex covers are exactly the separators between `L` and `R` in the bipartite arrow family.
* `Graph.IsBipartition.exists_isCapacitatedMatching_sum_eq_card` and
  `Graph.IsCapacitatedMatching.exists_paths_card_eq_sum`: packings of the vertex-capacitated
  set-to-set Menger theorem between `L` and `R`, with the vertex capacities, give multiset
  capacitated matchings of the same size, and multiset capacitated matchings give packings of the
  same size.
* `Graph.IsBipartition.exists_isCapacitatedMatching_isVertexCover_sum_eq`: **Kőnig's theorem** for
  multiset capacitated matchings in bipartite multigraphs, in witness form.

## Implementation notes

Attainment is the vertex-capacitated set-to-set form of Menger's theorem
(`TauCeti.exists_paths_setSeparator_sum_eq`) for the arrow family on the actual vertices with one
arrow for every actual edge, from its end in `L` to its end in `R`, between the vertex sets `L` and
`R` and with the capacities `b`. Every arrow ends in `R`, where no arrow starts, so a walk from a
vertex of `L` to a vertex of `R` is a single arrow and visits exactly the two ends of its edge
(`Graph.IsBipartition.exists_eq_cons_nil`, `Graph.IsBipartition.vertices_eq_pair`). Counting the
members of a packing along each edge therefore gives a multiset capacitated matching of size the
number of members, and repeating each edge as often as a matching uses it gives a packing back. A
set of vertices meets every one-arrow walk exactly when it is a vertex cover, so the separators are
the vertex covers.

## References

* D. Kőnig, *Gráfok és mátrixok*, Mat. Fiz. Lapok 38 (1931).
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003,
  Section 21.1.
-/

public section

open Finset TauCeti
open scoped Graph

universe u v u' v'

namespace Graph

variable {α : Type u} {β : Type v} {G : Graph α β}

/-! ### Walks of the bipartite arrow family

Under a bipartition `L, R`, every arrow of `Graph.BipartiteHom G L` ends in `R`, where no arrow
starts, so a walk from `L` to `R` is a single arrow. A vertex cover is therefore exactly a set of
vertices meeting every such walk. -/

namespace IsBipartition

variable {L R : Finset V(G)}

/-- In the bipartite arrow family of a bipartition, a walk from the left side to the right side is
a single arrow. -/
theorem exists_eq_cons_nil (hLR : G.IsBipartition L R) {x y : V(G)} (hx : x ∈ L) (hy : y ∈ R)
    (p : ArrowWalk (G.BipartiteHom L) x y) :
    ∃ a : G.BipartiteHom L x y, p = (ArrowWalk.nil x).cons a := by
  cases p with
  | nil => exact (disjoint_left.1 hLR.disjoint hx hy).elim
  | cons p a =>
    cases p with
    | nil => exact ⟨a, rfl⟩
    | cons p e =>
      exact (disjoint_left.1 hLR.disjoint (BipartiteHom.source_mem a)
        (BipartiteHom.target_mem hLR e)).elim

/-- In the bipartite arrow family of a bipartition, a walk from the left side to the right side
visits exactly its two ends. -/
theorem vertices_eq_pair (hLR : G.IsBipartition L R) {x y : V(G)} (hx : x ∈ L) (hy : y ∈ R)
    (p : ArrowWalk (G.BipartiteHom L) x y) : p.vertices = [x, y] := by
  obtain ⟨a, rfl⟩ := hLR.exists_eq_cons_nil hx hy p
  simp

/-- **Separators are vertex covers.** For a bipartition `L, R`, a set of actual vertices is a
vertex cover exactly when it meets every walk of the bipartite arrow family from a vertex of `L`
to a vertex of `R`, that is, when it is a separator for the set-to-set form of Menger's theorem
between `L` and `R`. -/
theorem isVertexCover_iff_forall_not_reachableAvoiding (hLR : G.IsBipartition L R)
    {X : Set V(G)} :
    G.IsVertexCover X ↔ ∀ x ∈ L, ∀ y ∈ R, ¬ReachableAvoiding (G.BipartiteHom L) X x y := by
  constructor
  · rintro hX x hx y hy h
    obtain ⟨p, hp⟩ := reachableAvoiding_def.1 h
    obtain ⟨a, rfl⟩ := hLR.exists_eq_cons_nil hx hy p
    rw [hLR.vertices_eq_pair hx hy] at hp
    rcases isVertexCover_def.1 hX (BipartiteHom.isLink a) with h | h
    · exact hp x (by simp) h
    · exact hp y (by simp) h
  · refine fun hX ↦ isVertexCover_def.2 fun e x y he ↦ ?_
    -- Direct the edge from its end in `L`; the resulting one-arrow walk meets `X`.
    wlog hx : x ∈ L generalizing x y
    · exact (this y x he.symm (hLR.mem_left_of_isLink he (hLR.notMem_left_iff.1 hx))).symm
    by_contra! h
    exact hX x hx y (hLR.mem_right_of_isLink he hx)
      ((ReachableAvoiding.refl h.1).tail ⟨⟨e, he.edge_mem⟩, he, hx⟩ h.2)

end IsBipartition

/-! ### Multiset capacitated matchings -/

variable [Fintype E(G)] {b b' : V(G) → ℕ} {x y : E(G) → ℕ}

variable (G) in
/-- The edge multiplicities `x` form a *multiset capacitated matching* for the vertex capacities
`b`: at every actual vertex `v`, the actual edges incident with `v` have total multiplicity at most
`b v`. A loop at `v` counts once towards this total. -/
def IsCapacitatedMatching (b : V(G) → ℕ) (x : E(G) → ℕ) : Prop :=
  ∀ v, ∑ e ∈ G.incidentEdges {v}, x e ≤ b v

theorem isCapacitatedMatching_def :
    G.IsCapacitatedMatching b x ↔ ∀ v, ∑ e ∈ G.incidentEdges {v}, x e ≤ b v :=
  Iff.rfl

/-- Using no edge at all is a multiset capacitated matching. -/
@[simp]
theorem isCapacitatedMatching_zero : G.IsCapacitatedMatching b 0 :=
  fun _ ↦ by simp

/-- Pulling vertex capacities and edge multiplicities back along a graph isomorphism preserves
and reflects multiset capacitated matchings. -/
@[simp]
theorem Iso.isCapacitatedMatching_comp_iff {α' : Type u'} {β' : Type v'} {H : Graph α' β'}
    [Fintype E(H)] (f : Iso G H) (b : V(H) → ℕ) (x : E(H) → ℕ) :
    G.IsCapacitatedMatching (b ∘ f.vertexEquiv) (x ∘ f.edgeEquiv) ↔
      H.IsCapacitatedMatching b x := by
  rw [isCapacitatedMatching_def, isCapacitatedMatching_def, ← f.vertexEquiv.forall_congr_right]
  simp [Finset.sum_map]

/-- Pushing vertex capacities and edge multiplicities forward along a graph isomorphism preserves
and reflects multiset capacitated matchings. -/
@[simp]
theorem Iso.isCapacitatedMatching_comp_symm_iff {α' : Type u'} {β' : Type v'} {H : Graph α' β'}
    [Fintype E(H)] (f : Iso G H) (b : V(G) → ℕ) (x : E(G) → ℕ) :
    H.IsCapacitatedMatching (b ∘ f.vertexEquiv.symm) (x ∘ f.edgeEquiv.symm) ↔
      G.IsCapacitatedMatching b x := by
  simpa using f.symm.isCapacitatedMatching_comp_iff b x

/-! ### Ordinary matchings as unit-capacity matchings -/

/-- In a loopless multigraph, ordinary matchings are exactly unit-capacity multiset matchings
whose multiplicities are the characteristic function of the selected edges. -/
theorem isMatching_iff_isCapacitatedMatching_indicator [G.Loopless] (M : Set E(G)) :
    G.IsMatching M ↔ G.IsCapacitatedMatching 1 (M.indicator 1) := by
  rw [isMatching_def, isCapacitatedMatching_def]
  have hmem {e : E(G)} (he : M.indicator (1 : E(G) → ℕ) e ≠ 0) : e ∈ M := by
    by_contra h
    exact he (Set.indicator_of_notMem h _)
  constructor
  · rintro ⟨-, h⟩ v
    rw [Pi.one_apply, Finset.sum_le_one_iff]
    intro e f he hf he0 hf0
    obtain ⟨w, hw, hev⟩ := (mem_incidentEdges G).1 he
    obtain ⟨z, hz, hfv⟩ := (mem_incidentEdges G).1 hf
    rw [Finset.mem_singleton] at hw hz
    subst w z
    refine ⟨by_contra fun hef ↦ h e (hmem he0) f (hmem hf0) hef v ⟨hev, hfv⟩, ?_⟩
    exact Set.indicator_of_mem (hmem he0) _
  · intro h
    refine ⟨fun e _ x ↦ G.not_isLoopAt e x, fun e he f hf hef v ⟨hev, hfv⟩ ↦ hef ?_⟩
    let v' : V(G) := ⟨v, hev.vertex_mem⟩
    have hv := h v'
    rw [Pi.one_apply, Finset.sum_le_one_iff] at hv
    refine (hv e f ((mem_incidentEdges G).2 ⟨v', by simp, hev⟩)
      ((mem_incidentEdges G).2 ⟨v', by simp, hfv⟩) ?_ ?_).1 <;>
      simp [Set.indicator_of_mem, *]

/-- In a unit-capacity multiset matching, every actual edge has multiplicity at most one. -/
theorem IsCapacitatedMatching.apply_le_one (hx : G.IsCapacitatedMatching 1 x) (e : E(G)) :
    x e ≤ 1 := by
  obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet e.property
  let u' : V(G) := ⟨u, huv.left_mem⟩
  have he : e ∈ G.incidentEdges {u'} :=
    (mem_incidentEdges G).2 ⟨u', by simp, huv.inc_left⟩
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) he).trans (hx u')

/-- The indicator of the edges of multiplicity one in a unit-capacity multiset matching recovers
its multiplicities. -/
theorem IsCapacitatedMatching.indicator_setOf_eq_one (hx : G.IsCapacitatedMatching 1 x) :
    {e | x e = 1}.indicator 1 = x := by
  funext e
  by_cases h : x e = 1
  · rw [Set.indicator_of_mem h, Pi.one_apply, h]
  · rw [Set.indicator_of_notMem h]
    have := hx.apply_le_one e
    omega

/-- A unit-capacity multiset matching on a loopless graph determines an ordinary matching by
taking the edges of multiplicity one. -/
theorem IsCapacitatedMatching.isMatching_setOf_eq_one [G.Loopless]
    (hx : G.IsCapacitatedMatching 1 x) : G.IsMatching {e | x e = 1} := by
  rw [isMatching_iff_isCapacitatedMatching_indicator, hx.indicator_setOf_eq_one]
  exact hx

/-- Ordinary matchings in a finite loopless multigraph are equivalent to unit-capacity multiset
matchings. The equivalence retains each selected edge identity as multiplicity one. -/
noncomputable def matchingEquivUnitCapacitated [G.Loopless] :
    {M : Set E(G) // G.IsMatching M} ≃ {x : E(G) → ℕ // G.IsCapacitatedMatching 1 x} where
  toFun M := ⟨M.val.indicator 1, (isMatching_iff_isCapacitatedMatching_indicator M.val).1
      M.property⟩
  invFun x := ⟨{e | x.val e = 1}, x.property.isMatching_setOf_eq_one⟩
  left_inv M := by
    ext e
    exact Set.indicator_eq_one_iff_mem ℕ
  right_inv x := Subtype.ext x.property.indicator_setOf_eq_one

@[simp]
theorem matchingEquivUnitCapacitated_apply [G.Loopless] (M : {M : Set E(G) // G.IsMatching M}) :
    (G.matchingEquivUnitCapacitated M : E(G) → ℕ) = M.val.indicator 1 :=
  (rfl)

@[simp]
theorem matchingEquivUnitCapacitated_symm_apply [G.Loopless]
    (x : {x : E(G) → ℕ // G.IsCapacitatedMatching 1 x}) :
    (G.matchingEquivUnitCapacitated.symm x : Set E(G)) = {e | x.val e = 1} :=
  (rfl)

namespace IsCapacitatedMatching

/-- Lowering the multiplicities or raising the capacities preserves multiset capacitated matchings.
In particular, restricting a multiset capacitated matching to a set of edges gives one. -/
theorem mono (hx : G.IsCapacitatedMatching b x) (hyx : y ≤ x) (hb : b ≤ b') :
    G.IsCapacitatedMatching b' y :=
  fun v ↦ ((sum_le_sum fun e _ ↦ hyx e).trans (hx v)).trans (hb v)

/-- The sum of two multiset capacitated matchings is one for the sum of their capacities. -/
theorem add (hx : G.IsCapacitatedMatching b x) (hy : G.IsCapacitatedMatching b' y) :
    G.IsCapacitatedMatching (b + b') (x + y) :=
  fun v ↦ by simpa [sum_add_distrib] using add_le_add (hx v) (hy v)

/-- A multiset capacitated matching in a bipartite multigraph has size `b(L)` exactly when it
saturates every vertex of `L`. -/
theorem sum_eq_sum_left_iff (hx : G.IsCapacitatedMatching b x) {L R : Finset V(G)}
    (hLR : G.IsBipartition L R) :
    ∑ e, x e = ∑ v ∈ L, b v ↔ ∀ v ∈ L, ∑ e ∈ G.incidentEdges {v}, x e = b v := by
  rw [← hLR.sum_sum_incidentEdges_left x]
  exact sum_eq_sum_iff_of_le fun v _ ↦ isCapacitatedMatching_def.1 hx v

/-- **Weak duality for multiset capacitated matchings.** The size of a multiset capacitated
matching is at most the weight of any vertex cover. -/
theorem sum_le_sum_of_isVertexCover (hx : G.IsCapacitatedMatching b x) {C : Finset V(G)}
    (hC : G.IsVertexCover (C : Set V(G))) :
    ∑ e, x e ≤ ∑ v ∈ C, b v := by
  classical
  calc ∑ e, x e ≤ ∑ e : E(G), ∑ v ∈ C with G.Inc e.val v.val, x e := sum_le_sum fun e _ ↦ by
        -- Some vertex of the cover is incident with `e`.
        obtain ⟨v, hv, he⟩ := hC.exists_mem_inc e
        exact single_le_sum (f := fun _ ↦ x e) (fun _ _ ↦ Nat.zero_le _)
          (mem_filter.2 ⟨hv, he⟩)
    _ = ∑ v ∈ C, ∑ e ∈ G.incidentEdges {v}, x e :=
        (G.sum_sum_incidentEdges_eq_sum_sum_filter_inc C x).symm
    _ ≤ ∑ v ∈ C, b v := sum_le_sum fun v _ ↦ hx v

/-- In a loopless multigraph, the edges used by a multiset capacitated matching for the unit
capacities form a matching. -/
theorem isMatching [G.Loopless] (hx : G.IsCapacitatedMatching 1 x) :
    G.IsMatching {e | x e ≠ 0} := by
  classical
  refine isMatching_def.2 ⟨fun e _ v ↦ G.not_isLoopAt _ v, fun e he f hf hef v ⟨hev, hfv⟩ ↦ ?_⟩
  -- Two distinct used edges at `v` would use `v` at least twice.
  have := (sum_pair (f := x) hef).symm.trans_le <|
    sum_le_sum_of_subset (f := x) (t := G.incidentEdges {⟨v, hev.vertex_mem⟩}) <| by
      simp [insert_subset_iff, hev, hfv]
  have := hx ⟨v, hev.vertex_mem⟩
  simp only [Set.mem_ofPred_eq, Pi.one_apply] at he hf this
  omega

end IsCapacitatedMatching

/-- In a loopless multigraph, if edge multiplicities `x` use every actual vertex exactly once, then
the edges they use form a perfect matching. -/
theorem isPerfectMatching_of_sum_incidentEdges_eq_one [G.Loopless]
    (hx : ∀ v, ∑ e ∈ G.incidentEdges {v}, x e = 1) :
    G.IsPerfectMatching {e | x e ≠ 0} := by
  refine isPerfectMatching_def.2 ⟨IsCapacitatedMatching.isMatching fun v ↦ (hx v).le, fun v ↦ ?_⟩
  obtain ⟨e, he, hxe⟩ := exists_ne_zero_of_sum_ne_zero ((hx v).trans_ne one_ne_zero)
  exact ⟨e, hxe, by simpa using he⟩

/-! ### Unit capacities and ordinary matchings -/

namespace IsMatching

/-- An ordinary matching, represented by a finite set of actual edges, is a multiset
capacitated matching for unit vertex capacities when its selected edges have multiplicity one. -/
theorem isCapacitatedMatching_indicator {M : Finset E(G)} (hM : G.IsMatching (M : Set E(G))) :
    G.IsCapacitatedMatching (fun _ ↦ 1) ((M : Set E(G)).indicator fun _ ↦ 1) := by
  classical
  rw [isCapacitatedMatching_def]
  intro x
  calc
    ∑ e ∈ G.incidentEdges {x}, (M : Set E(G)).indicator (fun _ ↦ 1) e =
        ∑ e ∈ G.incidentEdges {x}, if e ∈ M then 1 else 0 :=
      sum_congr rfl fun e _ ↦ Set.indicator_apply _ _ _
    _ = ((G.incidentEdges {x}).filter (· ∈ M)).card :=
      sum_boole (R := ℕ) (· ∈ M) (G.incidentEdges {x})
    _ ≤ 1 := card_le_one.mpr fun e he f hf ↦ by
      obtain ⟨heinc, heM⟩ := mem_filter.1 he
      obtain ⟨hfinc, hfM⟩ := mem_filter.1 hf
      obtain ⟨y, hy, hey⟩ := (mem_incidentEdges G).1 heinc
      obtain ⟨z, hz, hfz⟩ := (mem_incidentEdges G).1 hfinc
      exact hM.eq_of_inc heM hfM (Finset.mem_singleton.mp hy ▸ hey)
        (Finset.mem_singleton.mp hz ▸ hfz)

end IsMatching

namespace IsCapacitatedMatching

/-- The sum of the multiplicities in a unit-capacitated matching is the cardinality of its
positive support. -/
theorem sum_eq_card_support {x : E(G) → ℕ} (hx : G.IsCapacitatedMatching (fun _ ↦ 1) x) :
    ∑ e, x e = (Finset.univ.filter fun e ↦ x e ≠ 0).card := by
  classical
  calc
    ∑ e, x e = ∑ e, if x e ≠ 0 then 1 else 0 := sum_congr rfl fun e _ ↦ by
      have hle := hx.apply_le_one e
      split_ifs with he
      · omega
      · simpa using he
    _ = (Finset.univ.filter fun e ↦ x e ≠ 0).card := by
      exact sum_boole (R := ℕ) (fun e ↦ x e ≠ 0) univ

/-- In a loopless graph, the positive support of a unit-capacitated matching is an ordinary
matching. -/
theorem support_isMatching {x : E(G) → ℕ} (hx : G.IsCapacitatedMatching (fun _ ↦ 1) x)
    (hG : G.Loopless) : G.IsMatching ({e | x e ≠ 0} : Set E(G)) := by
  classical
  rw [isMatching_def]
  refine ⟨fun e _ y ↦ hG.not_isLoopAt e y, fun e he f hf hef y hinc ↦ ?_⟩
  have hey : e ∈ G.incidentEdges {⟨y, hinc.1.vertex_mem⟩} :=
    (mem_incidentEdges G).2 ⟨⟨y, hinc.1.vertex_mem⟩, mem_singleton_self _, hinc.1⟩
  have hfy : f ∈ G.incidentEdges {⟨y, hinc.1.vertex_mem⟩} :=
    (mem_incidentEdges G).2 ⟨⟨y, hinc.1.vertex_mem⟩, mem_singleton_self _, hinc.2⟩
  have hpair : ∑ a ∈ {e, f}, x a ≤ 1 :=
    (sum_le_sum_of_subset (insert_subset_iff.2 ⟨hey, singleton_subset_iff.2 hfy⟩)).trans
      (isCapacitatedMatching_def.1 hx ⟨y, hinc.1.vertex_mem⟩)
  rw [sum_pair hef] at hpair
  have he' : x e ≠ 0 := by simpa only [Set.mem_ofPred_eq] using he
  have hf' : x f ≠ 0 := by simpa only [Set.mem_ofPred_eq] using hf
  omega

/-- The finite positive support of a unit-capacitated matching in a loopless graph is an
ordinary matching. -/
theorem supportFinset_isMatching {x : E(G) → ℕ}
    (hx : G.IsCapacitatedMatching (fun _ ↦ 1) x) (hG : G.Loopless) :
    G.IsMatching (↑(Finset.univ.filter fun e ↦ x e ≠ 0) : Set E(G)) := by
  have hset : (↑(Finset.univ.filter fun e ↦ x e ≠ 0) : Set E(G)) = {e | x e ≠ 0} := by
    ext
    simp
  rw [hset]
  exact hx.support_isMatching hG

/-- In a loopless multigraph, every unit-capacitated matching has the same size as some finite
ordinary matching. -/
theorem exists_isMatching_card_eq_sum {x : E(G) → ℕ}
    (hx : G.IsCapacitatedMatching (fun _ ↦ 1) x) (hG : G.Loopless) :
    ∃ M : Finset E(G), G.IsMatching (M : Set E(G)) ∧ M.card = ∑ e, x e :=
  ⟨Finset.univ.filter fun e ↦ x e ≠ 0, hx.supportFinset_isMatching hG,
    hx.sum_eq_card_support.symm⟩

end IsCapacitatedMatching

/-! ### Packings of the bipartite arrow family

For a bipartition `L, R`, packings of the vertex-capacitated set-to-set form of Menger's theorem
(`TauCeti.exists_paths_setSeparator_sum_eq`) between `L` and `R` in the bipartite arrow family, with
the capacities `b`, give multiset capacitated matchings for the capacities `b` of the same size, and
vice versa. Every walk from `L` to `R` in this arrow family is a single arrow, so repeated members
of a packing encode the multiplicities of a matching. -/

/-- A vertex lies on the one-arrow walk along a bipartite arrow exactly when the arrow's edge is
incident with it. -/
theorem BipartiteHom.mem_vertices_cons_nil_iff {L : Finset V(G)} {x y v : V(G)}
    (a : G.BipartiteHom L x y) :
    v ∈ ((ArrowWalk.nil x).cons a).vertices ↔ a.edge ∈ G.incidentEdges {v} := by
  simp only [Quiver.Path.vertices_cons, Quiver.Path.vertices_nil, List.concat_eq_append,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
    mem_incidentEdges, mem_singleton, exists_eq_left]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (rfl | rfl)
    exacts [a.isLink.inc_left, a.isLink.inc_right]
  · rcases h.eq_or_eq_of_isLink a.isLink with h | h
    exacts [Or.inl (Subtype.ext h), Or.inr (Subtype.ext h)]

namespace IsBipartition

variable {L R : Finset V(G)}

/-- **Packings give matchings.** For a bipartition `L, R`, a finite family of walks of the
bipartite arrow family, each from a vertex of `L` to a vertex of `R`, in which every vertex `v`
lies on at most `b v` members, gives a multiset capacitated matching for the capacities `b` whose
size is the number of members. The total multiplicity incident with each vertex equals the
number of members through that vertex. -/
theorem exists_isCapacitatedMatching_sum_eq_card [DecidableEq V(G)] (hLR : G.IsBipartition L R)
    {ι : Type*} [Fintype ι] {s t : ι → V(G)} {P : ∀ i, ArrowWalk (G.BipartiteHom L) (s i) (t i)}
    (hs : ∀ i, s i ∈ L) (ht : ∀ i, t i ∈ R) (hP : ∀ v, #{i | v ∈ (P i).vertices} ≤ b v) :
    ∃ x : E(G) → ℕ, G.IsCapacitatedMatching b x ∧ ∑ e, x e = Fintype.card ι ∧
      ∀ v, ∑ e ∈ G.incidentEdges {v}, x e = #{i | v ∈ (P i).vertices} := by
  let := Classical.decEq E(G)
  choose a ha using fun i ↦ hLR.exists_eq_cons_nil (hs i) (ht i) (P i)
  let x (e : E(G)) := #{i | (a i).edge = e}
  have usage (v : V(G)) : ∑ e ∈ G.incidentEdges {v}, x e = #{i | v ∈ (P i).vertices} := by
    unfold x
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    exact filter_congr fun i _ ↦ by rw [ha, BipartiteHom.mem_vertices_cons_nil_iff]
  refine ⟨x, isCapacitatedMatching_def.2 (fun v ↦ (usage v).le.trans (hP v)), ?_, usage⟩
  unfold x
  rw [← card_eq_sum_card_fiberwise (by simp), card_univ]

end IsBipartition

/-- **Matchings give packings.** For a bipartition `L, R`, a multiset capacitated matching `x` for
the capacities `b` gives a packing for the vertex-capacitated set-to-set form of Menger's theorem
between `L` and `R` with `∑ e, x e` members: a family of paths from `L` to `R` whose interior
vertices lie outside `L` and `R`. Each vertex `v` lies on as many members as the total multiplicity
of its incident edges, hence on at most `b v` members. -/
theorem IsCapacitatedMatching.exists_paths_card_eq_sum [DecidableEq V(G)]
    (hx : G.IsCapacitatedMatching b x) {L R : Finset V(G)} (hLR : G.IsBipartition L R) :
    ∃ (k : ℕ) (s t : Fin k → V(G)) (P : ∀ i, ArrowWalk (G.BipartiteHom L) (s i) (t i)),
      (∀ i, s i ∈ L) ∧ (∀ i, t i ∈ R) ∧ (∀ i, (P i).IsPath) ∧
      (∀ i, ∀ v ∈ (P i).vertices, v ≠ s i → v ≠ t i → v ∉ L ∧ v ∉ R) ∧
      (∀ v, #{i | v ∈ (P i).vertices} ≤ b v) ∧ k = ∑ e, x e ∧
      ∀ v, #{i | v ∈ (P i).vertices} = ∑ e ∈ G.incidentEdges {v}, x e := by
  let := Classical.decEq E(G)
  -- Index the members by an edge together with one of its `x e` copies.
  let σ := Fintype.equivFin (Σ e : E(G), Fin (x e))
  let A (i : Fin (Fintype.card (Σ e : E(G), Fin (x e)))) :=
    (BipartiteHom.arrowEquiv hLR).symm (σ.symm i).1
  have hA (i) : (A i).2.2.edge = (σ.symm i).1 :=
    (BipartiteHom.arrowEquiv_apply hLR _).symm.trans (Equiv.apply_symm_apply _ _)
  have hne (i) : (A i).1 ≠ (A i).2.1 := fun h ↦
    disjoint_left.1 hLR.disjoint (A i).2.2.source_mem (h ▸ (A i).2.2.target_mem hLR)
  have hv (i) : ((ArrowWalk.nil _).cons (A i).2.2).vertices = [(A i).1, (A i).2.1] :=
    hLR.vertices_eq_pair (A i).2.2.source_mem ((A i).2.2.target_mem hLR) _
  have usage (v : V(G)) :
      #{i | v ∈ ((ArrowWalk.nil _).cons (A i).2.2).vertices} = ∑ e ∈ G.incidentEdges {v}, x e := by
    calc _ = #{p : Σ e : E(G), Fin (x e) | p.1 ∈ G.incidentEdges {v}} := by
          refine card_equiv σ.symm fun i ↦ ?_
          simp only [mem_filter, mem_univ, true_and, BipartiteHom.mem_vertices_cons_nil_iff, hA]
      _ = ∑ e ∈ G.incidentEdges {v}, x e := by
          have : ({p | p.1 ∈ G.incidentEdges {v}} : Finset (Σ e : E(G), Fin (x e))) =
              (G.incidentEdges {v}).sigma fun _ ↦ univ := by
            ext
            simp
          rw [this, card_sigma]
          simp
  refine ⟨_, fun i ↦ (A i).1, fun i ↦ (A i).2.1, fun i ↦ (ArrowWalk.nil _).cons (A i).2.2,
    fun i ↦ (A i).2.2.source_mem, fun i ↦ (A i).2.2.target_mem hLR, fun i ↦ ?_,
    fun i v hvi hvs hvt ↦ ?_, fun v ↦ (usage v).le.trans (isCapacitatedMatching_def.1 hx v),
    by simp, usage⟩
  · rw [ArrowWalk.isPath_def, hv]
    simpa using hne i
  · rw [hv] at hvi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hvi
    tauto

/-! ### Kőnig's theorem -/

/-- **Kőnig's theorem for multiset capacitated matchings.** Let `L` and `R` form a bipartition of a
multigraph with finitely many actual edges, and let `b v : ℕ` be a capacity on every actual vertex.
Some multiset capacitated matching `x` and some vertex cover `C` satisfy
`∑ e, x e = ∑ v ∈ C, b v`. By `Graph.IsCapacitatedMatching.sum_le_sum_of_isVertexCover`, the
matching is then largest and the cover of least weight. -/
theorem IsBipartition.exists_isCapacitatedMatching_isVertexCover_sum_eq {L R : Finset V(G)}
    (hLR : G.IsBipartition L R) (b : V(G) → ℕ) :
    ∃ (x : E(G) → ℕ) (C : Finset V(G)), G.IsCapacitatedMatching b x ∧
      G.IsVertexCover (C : Set V(G)) ∧ ∑ e, x e = ∑ v ∈ C, b v := by
  classical
  have := hLR.finite
  obtain ⟨k, s, t, P, X, hs, ht, -, -, hP, hX, hk⟩ :=
    exists_paths_setSeparator_sum_eq (Q := G.BipartiteHom L) b L R
  obtain ⟨x, hx, hxk, -⟩ := hLR.exists_isCapacitatedMatching_sum_eq_card hs ht hP
  exact ⟨x, X, hx, hLR.isVertexCover_iff_forall_not_reachableAvoiding.2 hX,
    by rw [hxk, hk, Fintype.card_fin]⟩

end Graph
