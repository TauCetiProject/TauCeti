/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Digraph.ArrowWalk

/-!
# Merging parallel arrows of an arrow family

The *support digraph* `TauCeti.supportDigraph Q` of an arrow family `Q : V → V → Type*` has `v`
adjacent to `w` exactly when some arrow of `Q` runs from `v` to `w`. Its adjacency arrow family
`(supportDigraph Q).AdjHom` therefore has a single arrow from `v` to `w` whenever `Q v w` is
inhabited, and none otherwise: it merges parallel arrows while keeping loops, and it has finitely
many arrows between any two vertices whatever the arrow types of `Q`.

Forgetting arrow identities projects every walk along `Q` to a walk along the support digraph
(`TauCeti.ArrowWalk.toSupportDigraph`), and choosing an arrow for each step lifts every walk back
(`TauCeti.ArrowWalk.ofSupportDigraph`). Both operations keep the vertex sequence, so they
preserve and reflect paths, cycles, internal disjointness, the number of members of a family
through a given vertex, and reachability after deleting a set of vertices. Lifting is a section of
projection, and a walk along the support digraph is determined by its vertices.

Vertex versions of Menger's theorem therefore need no finiteness of the arrow types: a packing
and a separator for the support digraph lift to a packing and a separator for `Q` with the same
vertex usage. Projection is not injective on families, since parallel arrows are merged, so a
packing in `Q` may project to one with repeated members. For pairwise internally disjoint walks
between distinct terminals with no arrow from one to the other, projection stays injective.
Arrow-disjointness is not preserved, nor is the number of arrows from one vertex to another.

## Main definitions

* `TauCeti.supportDigraph Q`: the digraph of pairs joined by an arrow of `Q`.
* `TauCeti.ArrowWalk.toSupportDigraph`: the projection of walks forgetting arrow identities.
* `TauCeti.ArrowWalk.ofSupportDigraph`: a lift of walks choosing an arrow for each step.

## Main results

* `TauCeti.ArrowWalk.vertices_toSupportDigraph` and
  `TauCeti.ArrowWalk.vertices_ofSupportDigraph`: both operations keep the vertex sequence.
* `TauCeti.ArrowWalk.toSupportDigraph_ofSupportDigraph`: lifting is a section of projection.
* `TauCeti.ArrowWalk.toSupportDigraph_eq_toSupportDigraph_iff`: two walks have the same
  projection exactly when they have the same vertices.
* `TauCeti.toSupportDigraph_injective_of_pairwise_internallyDisjoint`: projection is injective
  on families of internally disjoint walks between distinct nonadjacent terminals.
* `TauCeti.reachableAvoiding_supportDigraph_iff`: deleting vertices separates the same pairs in
  `Q` and in its support digraph.
-/

public section

namespace TauCeti

universe u v

variable {V : Type u} {Q : V → V → Type v}

variable (Q) in
/-- The *support digraph* of an arrow family `Q`: `v` is adjacent to `w` exactly when some arrow
of `Q` runs from `v` to `w`. Its adjacency arrow family has one arrow from `v` to `w` whenever
`Q v w` is inhabited. -/
def supportDigraph : Digraph V where
  Adj v w := Nonempty (Q v w)

@[simp]
theorem supportDigraph_adj {v w : V} : (supportDigraph Q).Adj v w ↔ Nonempty (Q v w) :=
  (Iff.rfl)

/-- The support digraph of the adjacency arrow family of a digraph is the digraph itself. -/
@[simp]
theorem _root_.Digraph.supportDigraph_adjHom (D : Digraph V) : supportDigraph D.AdjHom = D := by
  ext v w
  simp

namespace ArrowWalk

variable {s t x : V}

/-- The projection of a walk along `Q` to the support digraph, forgetting the identity of each
arrow it traverses. -/
def toSupportDigraph (p : ArrowWalk Q s t) : ArrowWalk (supportDigraph Q).AdjHom s t :=
  @Prefunctor.mapPath V ⟨Q⟩ V ⟨(supportDigraph Q).AdjHom⟩
    (@Prefunctor.mk V ⟨Q⟩ V ⟨(supportDigraph Q).AdjHom⟩ id fun e ↦
      ⟨supportDigraph_adj.2 ⟨e⟩⟩) s t p

/-- A lift of a walk along the support digraph to a walk along `Q`, choosing an arrow of `Q` for
each step. -/
noncomputable def ofSupportDigraph (p : ArrowWalk (supportDigraph Q).AdjHom s t) :
    ArrowWalk Q s t :=
  @Prefunctor.mapPath V ⟨(supportDigraph Q).AdjHom⟩ V ⟨Q⟩
    (@Prefunctor.mk V ⟨(supportDigraph Q).AdjHom⟩ V ⟨Q⟩ id fun e ↦
      (supportDigraph_adj.1 e.down).some) s t p

@[simp]
theorem toSupportDigraph_nil (s : V) : (nil s : ArrowWalk Q s s).toSupportDigraph = nil s :=
  (rfl)

@[simp]
theorem toSupportDigraph_cons (p : ArrowWalk Q s t) (e : Q t x) :
    (p.cons e).toSupportDigraph = p.toSupportDigraph.cons ⟨supportDigraph_adj.2 ⟨e⟩⟩ :=
  (rfl)

@[simp]
theorem toSupportDigraph_comp (p : ArrowWalk Q s t) (q : ArrowWalk Q t x) :
    (p.comp q).toSupportDigraph = p.toSupportDigraph.comp q.toSupportDigraph :=
  @Prefunctor.mapPath_comp V ⟨Q⟩ V ⟨(supportDigraph Q).AdjHom⟩ _ s t p x q

@[simp]
theorem ofSupportDigraph_nil (s : V) :
    (nil s : ArrowWalk (supportDigraph Q).AdjHom s s).ofSupportDigraph = nil s :=
  (rfl)

@[simp]
theorem ofSupportDigraph_cons (p : ArrowWalk (supportDigraph Q).AdjHom s t)
    (e : (supportDigraph Q).AdjHom t x) :
    (p.cons e).ofSupportDigraph = p.ofSupportDigraph.cons (supportDigraph_adj.1 e.down).some :=
  (rfl)

@[simp]
theorem ofSupportDigraph_comp (p : ArrowWalk (supportDigraph Q).AdjHom s t)
    (q : ArrowWalk (supportDigraph Q).AdjHom t x) :
    (p.comp q).ofSupportDigraph = p.ofSupportDigraph.comp q.ofSupportDigraph :=
  @Prefunctor.mapPath_comp V ⟨(supportDigraph Q).AdjHom⟩ V ⟨Q⟩ _ s t p x q

/-- Projection keeps the vertex sequence of a walk. -/
@[simp]
theorem vertices_toSupportDigraph (p : ArrowWalk Q s t) :
    p.toSupportDigraph.vertices = p.vertices :=
  vertices_mapPath_of_obj_eq_id _ rfl p

/-- Lifting keeps the vertex sequence of a walk. -/
@[simp]
theorem vertices_ofSupportDigraph (p : ArrowWalk (supportDigraph Q).AdjHom s t) :
    p.ofSupportDigraph.vertices = p.vertices :=
  vertices_mapPath_of_obj_eq_id _ rfl p

/-- Projection replaces each arrow of a walk by the arrow of the support digraph joining the same
vertices. -/
@[simp]
theorem arrows_toSupportDigraph (p : ArrowWalk Q s t) :
    p.toSupportDigraph.arrows =
      p.arrows.map fun a ↦ ⟨a.1, a.2.1, ⟨supportDigraph_adj.2 ⟨a.2.2⟩⟩⟩ :=
  Prefunctor.arrows_mapPath _ p

/-- Lifting replaces each arrow of a walk along the support digraph by the chosen arrow of `Q`
joining the same vertices. -/
@[simp]
theorem arrows_ofSupportDigraph (p : ArrowWalk (supportDigraph Q).AdjHom s t) :
    p.ofSupportDigraph.arrows =
      p.arrows.map fun a ↦ ⟨a.1, a.2.1, (supportDigraph_adj.1 a.2.2.down).some⟩ :=
  Prefunctor.arrows_mapPath _ p

@[simp]
theorem length_toSupportDigraph (p : ArrowWalk Q s t) :
    p.toSupportDigraph.length = p.length :=
  @Prefunctor.length_mapPath V V ⟨Q⟩ ⟨(supportDigraph Q).AdjHom⟩ _ s t p

@[simp]
theorem length_ofSupportDigraph (p : ArrowWalk (supportDigraph Q).AdjHom s t) :
    p.ofSupportDigraph.length = p.length :=
  @Prefunctor.length_mapPath V V ⟨(supportDigraph Q).AdjHom⟩ ⟨Q⟩ _ s t p

/-- Two walks have the same projection exactly when they visit the same vertices in the same
order. -/
@[simp]
theorem toSupportDigraph_eq_toSupportDigraph_iff {p q : ArrowWalk Q s t} :
    p.toSupportDigraph = q.toSupportDigraph ↔ p.vertices = q.vertices := by
  rw [← vertices_toSupportDigraph p, ← vertices_toSupportDigraph q]
  exact vertices_injective.eq_iff.symm

/-- Lifting a walk along the support digraph and projecting it back recovers the walk. -/
@[simp]
theorem toSupportDigraph_ofSupportDigraph (p : ArrowWalk (supportDigraph Q).AdjHom s t) :
    p.ofSupportDigraph.toSupportDigraph = p :=
  vertices_injective (by simp)

theorem toSupportDigraph_surjective :
    Function.Surjective
      (toSupportDigraph : ArrowWalk Q s t → ArrowWalk (supportDigraph Q).AdjHom s t) :=
  fun p ↦ ⟨p.ofSupportDigraph, toSupportDigraph_ofSupportDigraph p⟩

theorem ofSupportDigraph_injective :
    Function.Injective
      (ofSupportDigraph : ArrowWalk (supportDigraph Q).AdjHom s t → ArrowWalk Q s t) :=
  Function.LeftInverse.injective toSupportDigraph_ofSupportDigraph

@[simp]
theorem ofSupportDigraph_inj {p q : ArrowWalk (supportDigraph Q).AdjHom s t} :
    p.ofSupportDigraph = q.ofSupportDigraph ↔ p = q :=
  ofSupportDigraph_injective.eq_iff

@[simp]
theorem isPath_toSupportDigraph_iff {p : ArrowWalk Q s t} :
    p.toSupportDigraph.IsPath ↔ p.IsPath := by
  simp [isPath_def]

@[simp]
theorem isPath_ofSupportDigraph_iff {p : ArrowWalk (supportDigraph Q).AdjHom s t} :
    p.ofSupportDigraph.IsPath ↔ p.IsPath := by
  simp [isPath_def]

@[simp]
theorem isCycle_toSupportDigraph_iff {p : ArrowWalk Q s s} :
    p.toSupportDigraph.IsCycle ↔ p.IsCycle := by
  simp [isCycle_def]

@[simp]
theorem isCycle_ofSupportDigraph_iff {p : ArrowWalk (supportDigraph Q).AdjHom s s} :
    p.ofSupportDigraph.IsCycle ↔ p.IsCycle := by
  simp [isCycle_def]

@[simp]
theorem internallyDisjoint_toSupportDigraph_iff {p q : ArrowWalk Q s t} :
    p.toSupportDigraph.InternallyDisjoint q.toSupportDigraph ↔ p.InternallyDisjoint q := by
  simp [internallyDisjoint_def]

@[simp]
theorem internallyDisjoint_ofSupportDigraph_iff {p q : ArrowWalk (supportDigraph Q).AdjHom s t} :
    p.ofSupportDigraph.InternallyDisjoint q.ofSupportDigraph ↔ p.InternallyDisjoint q := by
  simp [internallyDisjoint_def]

end ArrowWalk

variable {s t : V}

/-- **Projection keeps internally disjoint walks distinct.** Let `s ≠ t` with no arrow from `s`
to `t`. A family of walks from `s` to `t` pairwise sharing no vertex other than `s` and `t` has
pairwise distinct projections to the support digraph. Both hypotheses are needed: two parallel
arrows from `s` to `t` are internally disjoint one-arrow walks with the same projection, and so
are two copies of the empty walk when `s = t`. -/
theorem toSupportDigraph_injective_of_pairwise_internallyDisjoint (hst : s ≠ t)
    (hadj : IsEmpty (Q s t)) {ι : Type*} {P : ι → ArrowWalk Q s t}
    (hP : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) :
    Function.Injective fun i ↦ (P i).toSupportDigraph :=
  injective_of_pairwise_internallyDisjoint (by simpa using hP)
    fun i ↦ by simpa using (P i).exists_mem_vertices_ne_ne hst hadj

/-- **Deleting vertices separates the same pairs in the support digraph.** A vertex `t` is
reachable from `s` avoiding a vertex set `X` along `Q` exactly when it is along the support
digraph of `Q`. -/
@[simp]
theorem reachableAvoiding_supportDigraph_iff {X : Set V} :
    ReachableAvoiding (supportDigraph Q).AdjHom X s t ↔ ReachableAvoiding Q X s t := by
  simp only [reachableAvoiding_def]
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨p.ofSupportDigraph, by simpa using hp⟩,
    fun ⟨p, hp⟩ ↦ ⟨p.toSupportDigraph, by simpa using hp⟩⟩

end TauCeti
