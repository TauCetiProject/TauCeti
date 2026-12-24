/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Path.Decomposition
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.WellFounded
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import TauCeti.Combinatorics.Network.Basic
public import TauCeti.Combinatorics.Quiver.Prefunctor
public import TauCeti.Combinatorics.Quiver.Vertices

/-!
# Directed walks along an explicit arrow family

A directed walk along an arrow family `Q : V → V → Type*` is a Mathlib `Quiver.Path` for the
quiver whose arrows from `v` to `w` are the terms of `Q v w`. The quiver is supplied explicitly,
as `@Quiver.Path V ⟨Q⟩ s t`, so that several arrow families on one vertex type, such as a network
and its residual network, have their own walks without competing `Quiver` instances.
`TauCeti.ArrowWalk Q s t` abbreviates this type, and the abbreviations in its namespace expose the
Mathlib path operations through dot notation.

A walk records the identities of the arrows it traverses, which `TauCeti.ArrowWalk.arrows` lists
in order with repetitions. A directed *path* repeats no vertex, and a directed *cycle* is a closed
walk of positive length that repeats no vertex other than its common endpoints. Since the target
of each traversed arrow is a later vertex of the walk, neither repeats an arrow; this is what
bounds the value a path or cycle places on a single arrow in flow augmentation. Every walk
contains a path between the same endpoints that uses only arrows of the walk, and every closed
walk of positive length contains a cycle at the same vertex that uses only arrows of the walk.
The *bottleneck* of a walk for capacities `c` is the least capacity of an arrow it traverses, and
a vertex is *positively reachable* from another when some walk joins them along arrows of positive
capacity; for residual capacities these are augmenting walks.

## Main definitions

* `TauCeti.ArrowWalk Q s t`: directed walks from `s` to `t` along the arrow family `Q`.
* `TauCeti.ArrowWalk.arrows`: the arrows traversed by a walk, in order.
* `TauCeti.ArrowWalk.IsPath` and `TauCeti.ArrowWalk.IsCycle`: directed paths and cycles.
* `TauCeti.ArrowWalk.extractPath`: a simple path extracted from a walk without introducing arrows
  or vertices.
* `TauCeti.Assignment.IsAcyclic`: arrow assignments whose positive support contains no directed
  cycle.
* `TauCeti.ArrowWalk.bottleneck`: the least capacity along a walk that traverses an arrow.
* `TauCeti.PositiveReachable c s t`: some walk from `s` to `t` traverses only arrows of positive
  capacity for `c`.
* `TauCeti.PositiveHom c`: the arrow family of the arrows of positive capacity, with its
  inclusion `TauCeti.PositiveHom.incl c` into `Q`.
* `TauCeti.ReachableWithout F s t`: some walk from `s` to `t` traverses no arrow of the set `F`
  of arrows, so `t` stays reachable from `s` after deleting the arrows of `F`.
* `TauCeti.WithoutHom F`: the arrow family of the arrows outside `F`, with its inclusion
  `TauCeti.WithoutHom.incl F` into `Q`.
* `TauCeti.ReachableAvoiding Q X s t`: some walk from `s` to `t` visits no vertex of `X`, so `t`
  stays reachable from `s` after deleting the vertices of `X`.
* `TauCeti.ArrowWalk.InternallyDisjoint`: two walks from `s` to `t` sharing no vertex other than
  `s` and `t`.

## Main results

* `TauCeti.ArrowWalk.map_target_arrows`: the targets of the traversed arrows are the vertices of
  the walk after its first.
* `TauCeti.ArrowWalk.exists_vertices_eq_of_isChain`: together with the converse
  `Quiver.Path.isChain_vertices`, the vertex sequences of walks are the lists of vertices in which
  consecutive vertices are joined by an arrow; `TauCeti.ArrowWalk.vertices_injective` shows that
  they determine the walk when at most one arrow runs from any vertex to any other.
* `TauCeti.ArrowWalk.eq_of_forall_mem_arrows_mem`: if no arrow of a set `T` ends at `s` and at
  most one arrow of `T` ends at each vertex, then a walk from `s` along `T` is determined by its
  end.
* `TauCeti.ArrowWalk.IsPath.nodup_arrows` and `TauCeti.ArrowWalk.IsCycle.nodup_arrows`: paths and
  cycles traverse every arrow at most once.
* `TauCeti.ArrowWalk.IsPath.length_lt_card`: a path on finitely many vertices has fewer arrows
  than there are vertices.
* `TauCeti.ArrowWalk.exists_isPath_arrows_subset`: every walk contains a path with the same
  endpoints.
* `TauCeti.ArrowWalk.exists_eq_comp_comp_of_not_isPath`: a walk that is not a path runs around a
  closed walk of positive length.
* `TauCeti.ArrowWalk.exists_isPath_interior_notMem`: every walk from a vertex of `A` to a vertex
  of `B` contains a path from a vertex of `A` to a vertex of `B` with no other vertex in `A` or
  `B`, traversing only arrows of the walk.
* `TauCeti.ArrowWalk.exists_eq_comp_comp_forall_notMem`: every walk from a vertex of `A` to a
  vertex of `B` has a contiguous segment from its last vertex in `A` to the first vertex in `B` at
  or after it.
* `TauCeti.ArrowWalk.comp_comp_inj_of_forall_notMem`: that segment is unique.
* `TauCeti.ArrowWalk.exists_isCycle_arrows_subset`: every closed walk of positive length contains
  a cycle.
* `TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows`: a walk that traverses a specified
  arrow splits at that arrow.
* `TauCeti.ArrowWalk.le_bottleneck_iff` and `TauCeti.ArrowWalk.exists_mem_bottleneck_eq`: the
  bottleneck is the minimum of the capacities along the walk.
* `TauCeti.positiveReachable_iff_exists_isPath` and `TauCeti.positiveReachable_iff_reflTransGen`:
  positive reachability is witnessed by a path, and is the reflexive transitive closure of being
  joined by an arrow of positive capacity; `TauCeti.exists_isCycle_iff_transGen` is the
  counterpart for cycles.
* `TauCeti.Assignment.isAcyclic_iff_forall_not_transGen`: an assignment is acyclic exactly when
  no vertex reaches itself in one or more steps along arrows of positive value.
* `TauCeti.positiveReachable_iff_nonempty_arrowWalk`: positive reachability is reachability along
  the arrow family `TauCeti.PositiveHom c` of arrows of positive capacity, and
  `TauCeti.reachableWithout_iff_nonempty_arrowWalk` is the counterpart for deleted arrows.
* `TauCeti.PositiveReachable.mem_of_mem`: a vertex set that no arrow of positive capacity leaves
  contains every vertex positively reachable from one of its members, and
  `TauCeti.ReachableWithout.mem_of_mem` is the counterpart for deleted arrows.
* `TauCeti.positiveReachable_map_iff` and `TauCeti.positiveReachable_map_iff_of_strictMono`: a
  coefficient map preserving and reflecting positivity, such as a strictly monotone map fixing
  zero, does not change positive reachability.
-/

public section

namespace TauCeti

universe u v w

variable {V : Type u} {Q : V → V → Type v}

variable (Q) in
/-- Directed walks from `s` to `t` along the arrow family `Q`: Mathlib's quiver paths for the
quiver with arrow types `Q`, supplied explicitly rather than as an instance. -/
abbrev ArrowWalk (s t : V) := @Quiver.Path V ⟨Q⟩ s t

namespace ArrowWalk

/-- The walk of length zero at `s`. -/
abbrev nil (s : V) : ArrowWalk Q s s :=
  @Quiver.Path.nil V ⟨Q⟩ s

/-- The walk `p` followed by the arrow `e`. -/
abbrev cons {s t x : V} (p : ArrowWalk Q s t) (e : Q t x) : ArrowWalk Q s x :=
  @Quiver.Path.cons V ⟨Q⟩ s t x p e

/-- The walk `p` followed by the walk `p'`. -/
abbrev comp {s t x : V} (p : ArrowWalk Q s t) (p' : ArrowWalk Q t x) : ArrowWalk Q s x :=
  @Quiver.Path.comp V ⟨Q⟩ s t x p p'

/-- The number of arrows traversed by a walk. -/
abbrev length {s t : V} (p : ArrowWalk Q s t) : ℕ :=
  @Quiver.Path.length V ⟨Q⟩ s t p

/-- The vertices visited by a walk, in order, from its source to its target. -/
abbrev vertices {s t : V} (p : ArrowWalk Q s t) : List V :=
  @Quiver.Path.vertices V ⟨Q⟩ s t p

/-- The arrows traversed by a walk, in order and with repetitions, each recorded with its
endpoints. -/
def arrows {s : V} : ∀ {t : V}, ArrowWalk Q s t → List (Σ x y, Q x y)
  | _, @Quiver.Path.nil _ .(_) .(s) => []
  | _, @Quiver.Path.cons _ .(_) .(s) _ _ p e => arrows p ++ [⟨_, _, e⟩]

@[simp]
theorem arrows_nil (s : V) : (nil s : ArrowWalk Q s s).arrows = [] :=
  (rfl)

@[simp]
theorem arrows_cons {s t x : V} (p : ArrowWalk Q s t) (e : Q t x) :
    (p.cons e).arrows = p.arrows ++ [⟨_, _, e⟩] :=
  (rfl)

@[simp]
theorem arrows_toPath {s t : V} (e : Q s t) :
    arrows (Q := Q) (@Quiver.Hom.toPath V ⟨Q⟩ s t e) = [⟨s, t, e⟩] := by
  simp [Quiver.Hom.toPath]

/-- The ordered list of arrows determines a walk with given endpoints. -/
theorem arrows_injective {s t : V} :
    Function.Injective (arrows : ArrowWalk Q s t → List (Σ x y, Q x y)) := by
  intro p q hpq
  induction p with
  | nil => cases q <;> simp_all
  | cons p e ih =>
    cases q with
    | nil => simp at hpq
    | cons q f =>
      have h := congrArg List.reverse hpq
      simp only [arrows_cons, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.cons.injEq, List.reverse_inj] at h
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 h.1
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq he)).2
      rw [ih h.2]

/-- With the source fixed, the arrows determine both the target and the walk. -/
theorem arrows_sigma_injective (s : V) :
    Function.Injective (fun p : Σ t, ArrowWalk Q s t => p.2.arrows) := by
  rintro ⟨t, p⟩ ⟨u, q⟩ h
  change p.arrows = q.arrows at h
  have ht : t = u := by
    cases p with
    | nil =>
      cases q with
      | nil => rfl
      | cons => simp at h
    | cons p e =>
      cases q with
      | nil => simp at h
      | cons q f =>
        have he := congrArg List.reverse h
        simp only [arrows_cons, List.reverse_append, List.reverse_singleton,
          List.singleton_append, List.cons.injEq] at he
        exact congrArg (fun a : Σ x y, Q x y => a.2.1) he.1
  subst u
  exact congrArg (Sigma.mk t) (arrows_injective h)

@[simp]
theorem arrows_inj {s t : V} {p q : ArrowWalk Q s t} : p.arrows = q.arrows ↔ p = q :=
  arrows_injective.eq_iff

@[simp]
theorem vertices_nil (s : V) : (nil s : ArrowWalk Q s s).vertices = [s] :=
  (rfl)

/-- The vertices of `p.cons e` are those of `p` followed by `x`. This is not a simp lemma, since
simp already rewrites its left-hand side by `Quiver.Path.vertices_cons`. -/
theorem vertices_cons {s t x : V} (p : ArrowWalk Q s t) (e : Q t x) :
    (p.cons e).vertices = p.vertices.concat x :=
  @Quiver.Path.vertices_cons V ⟨Q⟩ s t x p e

/-- Pushing a walk along a prefunctor that is the identity on vertices keeps its vertices. -/
theorem vertices_mapPath_of_obj_eq_id {R : V → V → Type*} (φ : @Prefunctor V ⟨Q⟩ V ⟨R⟩)
    (hφ : @Prefunctor.obj V ⟨Q⟩ V ⟨R⟩ φ = id) {s t : V} (p : ArrowWalk Q s t) :
    ArrowWalk.vertices (Q := R) (@Prefunctor.mapPath V ⟨Q⟩ V ⟨R⟩ φ s t p) = p.vertices := by
  rw [vertices, @Prefunctor.vertices_mapPath V V ⟨Q⟩ ⟨R⟩ φ s t p, hφ, List.map_id]

/-- The vertices of `p.comp p'` are those of `p` without its last vertex, followed by those of
`p'`. This is not a simp lemma, since simp already rewrites its left-hand side by
`Quiver.Path.vertices_comp`. -/
theorem vertices_comp {s t x : V} (p : ArrowWalk Q s t) (p' : ArrowWalk Q t x) :
    (p.comp p').vertices = p.vertices.dropLast ++ p'.vertices :=
  @Quiver.Path.vertices_comp V ⟨Q⟩ _ _ _ p p'

/-- The vertices of the walk that traverses `e` from `x` and then follows `p` are `x` followed by
the vertices of `p`. -/
theorem vertices_nil_cons_comp {x y t : V} (e : Q x y) (p : ArrowWalk Q y t) :
    (((nil x).cons e).comp p).vertices = x :: p.vertices := by
  rw [vertices_comp, vertices_cons, vertices_nil, List.concat_eq_append, List.dropLast_concat,
    List.singleton_append]

@[simp]
theorem arrows_comp {s t x : V} (p : ArrowWalk Q s t) (p' : ArrowWalk Q t x) :
    (p.comp p').arrows = p.arrows ++ p'.arrows := by
  induction p' with
  | nil => simp [comp]
  | cons p' e ih => simp [comp, ← List.append_assoc, ← ih]

/-- Pushing a walk along a prefunctor maps its arrows, in order, along the prefunctor. -/
theorem _root_.Prefunctor.arrows_mapPath {W : Type*} {R : W → W → Type*}
    (φ : @Prefunctor V ⟨Q⟩ W ⟨R⟩) {s t : V} (p : ArrowWalk Q s t) :
    ArrowWalk.arrows (Q := R) (@Prefunctor.mapPath V ⟨Q⟩ W ⟨R⟩ φ s t p) =
      p.arrows.map fun a ↦ ⟨@Prefunctor.obj V ⟨Q⟩ W ⟨R⟩ φ a.1,
        @Prefunctor.obj V ⟨Q⟩ W ⟨R⟩ φ a.2.1, @Prefunctor.map V ⟨Q⟩ W ⟨R⟩ φ _ _ a.2.2⟩ := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [ih]

@[simp]
theorem length_arrows {s t : V} (p : ArrowWalk Q s t) : p.arrows.length = p.length := by
  induction p with
  | nil => simp
  | cons p e ih => simp [ih]

@[simp]
theorem arrows_eq_nil_iff {s t : V} {p : ArrowWalk Q s t} : p.arrows = [] ↔ p.length = 0 := by
  rw [← List.length_eq_zero_iff, length_arrows]

/-- A walk between distinct vertices traverses an arrow. -/
theorem arrows_ne_nil {s t : V} (p : ArrowWalk Q s t) (hst : s ≠ t) : p.arrows ≠ [] :=
  fun h ↦ hst (@Quiver.Path.eq_of_length_zero V ⟨Q⟩ s t p (arrows_eq_nil_iff.1 h))

/-- The targets of the arrows traversed by a walk are its vertices after the first. -/
theorem map_target_arrows {s t : V} (p : ArrowWalk Q s t) :
    p.arrows.map (fun a ↦ a.2.1) = p.vertices.tail := by
  induction p with
  | nil => simp
  | cons p e ih =>
    simp only [arrows_cons, List.map_append, ih, vertices, Quiver.Path.vertices_cons,
      List.concat_eq_append, List.map_singleton]
    rw [List.tail_append_of_ne_nil (@Quiver.Path.vertices_ne_nil V ⟨Q⟩ _ _ p)]

/-- The vertices of a walk are its source followed by the targets of its arrows. -/
theorem vertices_eq_cons_map_target_arrows {s t : V} (p : ArrowWalk Q s t) :
    p.vertices = s :: p.arrows.map (fun a ↦ a.2.1) := by
  rw [map_target_arrows]
  exact List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨Q⟩ s t p)

/-- The source of every arrow traversed by a walk is one of its vertices. -/
theorem source_mem_vertices_of_mem_arrows {s t x y : V} (p : ArrowWalk Q s t) {e : Q x y}
    (he : ⟨x, y, e⟩ ∈ p.arrows) : x ∈ p.vertices := by
  induction p with
  | nil => simp at he
  | @cons z _ p e' ih =>
    rw [arrows_cons, List.mem_append, List.mem_singleton] at he
    rw [vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton]
    exact he.elim (fun h ↦ Or.inl (ih h)) fun h ↦ by
      obtain rfl : x = z := (Sigma.mk.inj_iff.1 h).1
      exact Or.inl (@Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ p)

/-- A walk whose vertices after the first are distinct traverses no arrow twice. -/
theorem nodup_arrows_of_nodup_tail {s t : V} {p : ArrowWalk Q s t}
    (hp : p.vertices.tail.Nodup) : p.arrows.Nodup :=
  List.Nodup.of_map (fun a ↦ a.2.1) (p.map_target_arrows ▸ hp)

/-- A walk ends at its target. -/
@[simp]
theorem vertices_getLast? {s t : V} (p : ArrowWalk Q s t) : p.vertices.getLast? = some t := by
  rw [List.getLast?_eq_some_getLast (@Quiver.Path.vertices_ne_nil V ⟨Q⟩ _ _ p),
    @Quiver.Path.vertices_getLast V ⟨Q⟩]

/-- Read backwards, the vertices of a walk are its target followed by `Quiver.Path.toList`, which
lists the sources of the traversed arrows from last to first. -/
theorem reverse_vertices {s t : V} (p : ArrowWalk Q s t) :
    p.vertices.reverse = t :: @Quiver.Path.toList V ⟨Q⟩ s t p := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [ih]

/-- Every list of vertices from `s` to `t` in which consecutive vertices are joined by an arrow is
the vertex sequence of a walk from `s` to `t`. -/
theorem exists_vertices_eq_of_isChain {l : List V} (hl : l.IsChain fun v w ↦ Nonempty (Q v w))
    {s t : V} (hs : l.head? = some s) (ht : l.getLast? = some t) :
    ∃ p : ArrowWalk Q s t, p.vertices = l := by
  obtain _ | ⟨a, l⟩ := l
  · simp at hs
  obtain rfl : a = s := by simpa using hs
  obtain ⟨b, p, hp⟩ := @Quiver.Path.exists_vertices_eq_of_isChain V ⟨Q⟩ a l hl
  obtain rfl : b = t := by simpa [← hp] using ht
  exact ⟨p, hp⟩

/-- When at most one arrow runs from any vertex to any other, a walk is determined by its
vertices. -/
theorem vertices_injective [∀ v w, Subsingleton (Q v w)] {s t : V} :
    Function.Injective (vertices : ArrowWalk Q s t → List V) := by
  intro p q h
  have h' := congrArg List.reverse h
  rw [reverse_vertices, reverse_vertices] at h'
  exact @Quiver.Path.toList_injective V ⟨Q⟩ _ s t p q (List.cons_injective h')

/-- Let `T` be a set of arrows such that no arrow of `T` ends at `s` and at most one arrow of `T`
ends at each vertex. Then two walks from `s` to `v` whose arrows all lie in `T` are equal. -/
theorem eq_of_forall_mem_arrows_mem {T : Set (Σ x y, Q x y)} {s : V}
    (hs : ∀ a ∈ T, a.2.1 ≠ s) (hT : ∀ a ∈ T, ∀ b ∈ T, a.2.1 = b.2.1 → a = b) {v : V}
    {p q : ArrowWalk Q s v} (hp : ∀ a ∈ p.arrows, a ∈ T) (hq : ∀ a ∈ q.arrows, a ∈ T) :
    p = q := by
  induction p with
  | nil =>
    cases q with
    | nil => rfl
    | cons q f => exact absurd rfl (hs _ (hq ⟨_, _, f⟩ (by simp)))
  | cons p e ih =>
    cases q with
    | nil => exact absurd rfl (hs _ (hp ⟨_, _, e⟩ (by simp)))
    | cons q f =>
      simp only [arrows_cons, List.mem_append, List.mem_singleton] at hp hq
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (hT _ (hp _ (Or.inr rfl)) _ (hq _ (Or.inr rfl)) rfl)
      obtain rfl := eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq h)).2
      rw [ih (fun a ha ↦ hp a (Or.inl ha)) (fun a ha ↦ hq a (Or.inl ha))]

/-! ### Paths and cycles -/

/-- A directed *path*: a walk that visits no vertex twice. -/
def IsPath {s t : V} (p : ArrowWalk Q s t) : Prop :=
  p.vertices.Nodup

theorem isPath_def {s t : V} (p : ArrowWalk Q s t) : p.IsPath ↔ p.vertices.Nodup :=
  Iff.rfl

@[simp]
theorem isPath_nil (s : V) : (nil s : ArrowWalk Q s s).IsPath := by
  simp [isPath_def]

/-- A path traverses every arrow at most once. -/
theorem IsPath.nodup_arrows {s t : V} {p : ArrowWalk Q s t} (hp : p.IsPath) : p.arrows.Nodup :=
  nodup_arrows_of_nodup_tail hp.tail

/-- A path on finitely many vertices has fewer arrows than there are vertices. -/
theorem IsPath.length_lt_card [Fintype V] {s t : V} {p : ArrowWalk Q s t} (hp : p.IsPath) :
    p.length < Fintype.card V := by
  have hcard : p.vertices.length ≤ Fintype.card V := ((isPath_def p).1 hp).length_le_card
  have hlen : p.vertices.length = p.length + 1 := @Quiver.Path.vertices_length V ⟨Q⟩ _ _ p
  omega

/-- A directed *cycle*: a closed walk of positive length that visits no vertex twice, apart from
its common first and last vertex. A loop is a cycle of length one. -/
def IsCycle {s : V} (c : ArrowWalk Q s s) : Prop :=
  0 < c.length ∧ c.vertices.tail.Nodup

theorem isCycle_def {s : V} (c : ArrowWalk Q s s) :
    c.IsCycle ↔ 0 < c.length ∧ c.vertices.tail.Nodup :=
  Iff.rfl

/-- A loop is a cycle. -/
theorem isCycle_loop {s : V} (e : Q s s) : ((nil s).cons e).IsCycle := by
  simp [isCycle_def]

/-- A cycle traverses every arrow at most once. -/
theorem IsCycle.nodup_arrows {s : V} {c : ArrowWalk Q s s} (hc : c.IsCycle) : c.arrows.Nodup :=
  nodup_arrows_of_nodup_tail hc.2

/-- A cycle traverses at least one arrow. -/
theorem IsCycle.arrows_ne_nil {s : V} {c : ArrowWalk Q s s} (hc : c.IsCycle) : c.arrows ≠ [] :=
  fun h ↦ hc.1.ne' (arrows_eq_nil_iff.1 h)

/-- Closing a directed path by an arrow from its target to its source produces a directed cycle. -/
theorem IsPath.isCycle_cons {s t : V} {p : ArrowWalk Q s t} (hp : p.IsPath) (e : Q t s) :
    (p.cons e).IsCycle := by
  have hne : p.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨Q⟩ _ _ p
  have hhead : p.vertices = s :: p.vertices.tail := by
    conv_lhs => rw [← List.cons_head_tail hne]
    rw [@Quiver.Path.vertices_head_eq V ⟨Q⟩ _ _ p hne]
  rw [isPath_def, hhead, List.nodup_cons] at hp
  rw [isCycle_def]
  refine ⟨by simp, ?_⟩
  rw [vertices_cons, List.concat_eq_append, List.tail_append_of_ne_nil hne]
  -- The head and final copy of `s` are the permitted repeated cycle endpoint.
  exact hp.2.append (List.nodup_singleton s) (List.disjoint_singleton.2 hp.1)

/-- An initial segment of a path is a path. -/
theorem IsPath.of_comp_left {s t x : V} {p : ArrowWalk Q s t} {p' : ArrowWalk Q t x}
    (hp : (p.comp p').IsPath) : p.IsPath := by
  have hcomp : (p.comp p').vertices = p.vertices.dropLast ++ p'.vertices :=
    vertices_comp p p'
  have hend : p.vertices.dropLast ++ [t] = p.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ _ _ p
  rw [isPath_def, hcomp] at hp
  rw [isPath_def, ← hend]
  exact hp.sublist <|
    (List.singleton_sublist.2 (@Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ p')).append_left _

/-- A final segment of a path is a path. -/
theorem IsPath.of_comp_right {s t x : V} {p : ArrowWalk Q s t} {p' : ArrowWalk Q t x}
    (hp : (p.comp p').IsPath) : p'.IsPath := by
  have hcomp : (p.comp p').vertices = p.vertices.dropLast ++ p'.vertices :=
    vertices_comp p p'
  rw [isPath_def, hcomp] at hp
  exact hp.of_append_right

/-- A composition is a path exactly when both constituents are paths and no vertex before the
joining point in the first constituent occurs in the second. -/
theorem isPath_comp {s t x : V} (p : ArrowWalk Q s t) (q : ArrowWalk Q t x) :
    (p.comp q).IsPath ↔
      p.IsPath ∧ q.IsPath ∧ p.vertices.dropLast.Disjoint q.vertices := by
  constructor
  · intro h
    refine ⟨h.of_comp_left, h.of_comp_right, ?_⟩
    rw [isPath_def, vertices_comp] at h
    exact List.disjoint_of_nodup_append h
  · rintro ⟨hp, hq, hdisj⟩
    rw [isPath_def, vertices_comp]
    exact List.Nodup.append (List.dropLast_sublist p.vertices |>.nodup ((isPath_def p).mp hp))
      ((isPath_def q).mp hq) hdisj

/-- The walk before the last arrow of a path is a path. -/
theorem IsPath.of_cons {s t x : V} {p : ArrowWalk Q s t} {e : Q t x} (hp : (p.cons e).IsPath) :
    p.IsPath := by
  rw [isPath_def, vertices_cons, List.concat_eq_append] at hp
  exact hp.sublist (List.sublist_append_left _ _)

/-- A path followed by an arrow to a vertex that the path does not visit is a path. -/
theorem IsPath.cons {s t x : V} {p : ArrowWalk Q s t} (hp : p.IsPath) (hx : x ∉ p.vertices)
    (e : Q t x) : (p.cons e).IsPath := by
  rw [isPath_def, vertices_cons]
  exact hp.concat hx

/-- The last vertex of a path is not a vertex of the walk before its last arrow. -/
theorem IsPath.target_notMem_vertices_of_cons {s t x : V} {p : ArrowWalk Q s t} {e : Q t x}
    (hp : (p.cons e).IsPath) : x ∉ p.vertices := by
  rw [isPath_def, vertices_cons, List.concat_eq_append, List.nodup_append] at hp
  exact fun hx ↦ hp.2.2 x hx x (List.mem_singleton_self x) rfl

/-- The source of an arrow traversed by a path is not the path's target. -/
theorem IsPath.source_ne_target_of_mem_arrows {s t x y : V} {p : ArrowWalk Q s t}
    (hp : p.IsPath) {e : Q x y} (he : ⟨x, y, e⟩ ∈ p.arrows) : x ≠ t := by
  cases p with
  | nil => simp at he
  | @cons z _ p e' =>
    -- The path recursor exposes the final arrow through its local quiver instance.
    change Q z t at e'
    intro hxt
    apply hp.target_notMem_vertices_of_cons
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · exact hxt ▸ source_mem_vertices_of_mem_arrows (Q := Q) p he
    · obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 he
      exact hxt ▸ @Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ p

/-- A path from `s` to `t` that traverses an arrow `e` from `s` to `t` consists of `e` alone. -/
theorem IsPath.eq_cons_of_mem_arrows {s t : V} {p : ArrowWalk Q s t} (hp : p.IsPath) {e : Q s t}
    (he : ⟨s, t, e⟩ ∈ p.arrows) : p = (nil s).cons e := by
  cases p with
  | nil => simp at he
  | cons q e' =>
    rw [arrows_cons, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · -- The target `t` of an arrow of `q` is a vertex of `q`, so `p` would visit `t` twice.
      refine absurd ?_ hp.target_notMem_vertices_of_cons
      rw [vertices_eq_cons_map_target_arrows]
      exact List.mem_cons_of_mem _ (List.mem_map_of_mem (f := fun a ↦ a.2.1) he)
    · obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
      obtain rfl : e = e' := eq_of_heq (Sigma.mk.inj_iff.1 (eq_of_heq he)).2
      -- The initial segment `q` is a path from `s` back to `s`, hence has length zero.
      cases q with
      | nil => rfl
      | cons q' e'' =>
        exact absurd (@Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ q')
          hp.of_cons.target_notMem_vertices_of_cons

/-- A walk from a vertex in `C` to a vertex outside `C` traverses an arrow leaving `C`. -/
theorem exists_mem_arrows_source_mem_target_notMem {C : Set V} {s t : V}
    (p : ArrowWalk Q s t) (hs : s ∈ C) (ht : t ∉ C) :
    ∃ x y, ∃ e : Q x y, ⟨x, y, e⟩ ∈ p.arrows ∧ x ∈ C ∧ y ∉ C := by
  obtain ⟨x, hx, y, hy, e, p₁, p₂, rfl⟩ :=
    @Quiver.Path.exists_mem_notMem_hom_path_path_of_notMem_mem V ⟨Q⟩ s t p C hs ht
  exact ⟨x, y, e, by simp [arrows_comp, Quiver.Hom.toPath], hx, hy⟩

/-- A walk that traverses a specified arrow splits into the part before that arrow, the arrow
itself, and the part after it. -/
theorem exists_eq_comp_cons_comp_of_mem_arrows {s t x y : V} {p : ArrowWalk Q s t}
    {e : Q x y} (he : ⟨x, y, e⟩ ∈ p.arrows) :
    ∃ (p₁ : ArrowWalk Q s x) (p₂ : ArrowWalk Q y t),
      p = p₁.comp (((nil x).cons e).comp p₂) := by
  induction p with
  | nil => simp at he
  | @cons z w p a ih =>
    -- The path recursor exposes the current arrow through its local quiver instance.
    change Q z w at a
    rw [arrows_cons, List.mem_append, List.mem_singleton] at he
    rcases he with he | he
    · obtain ⟨p₁, p₂, rfl⟩ := ih he
      exact ⟨p₁, p₂.cons a, by simp only [Quiver.Path.comp_cons]⟩
    · obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 he
      obtain ⟨rfl, he⟩ := Sigma.mk.inj_iff.1 (eq_of_heq he)
      obtain rfl := eq_of_heq he
      exact ⟨p, nil y, rfl⟩

/-- No arrow traversed by a path leaves its last vertex. -/
theorem IsPath.fst_ne_of_mem_arrows {s t : V} {p : ArrowWalk Q s t} (hp : p.IsPath)
    {a : Σ x y, Q x y} (ha : a ∈ p.arrows) : a.1 ≠ t := by
  obtain ⟨x, y, e⟩ := a
  obtain ⟨p₁, p₂, rfl⟩ := exists_eq_comp_cons_comp_of_mem_arrows ha
  rintro rfl
  -- The final segment would be a path starting and ending at `x`, visiting it twice.
  have h := hp.of_comp_right
  rw [isPath_def, vertices_nil_cons_comp] at h
  exact (List.nodup_cons.1 h).1 (@Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ p₂)

/-- **Path extraction.** Every walk contains a path with the same endpoints that traverses only
arrows of the walk. -/
theorem exists_isPath_arrows_subset {s t : V} (p : ArrowWalk Q s t) :
    ∃ p' : ArrowWalk Q s t, p'.IsPath ∧ p'.arrows ⊆ p.arrows := by
  induction p with
  | nil => exact ⟨nil s, isPath_nil s, List.Subset.refl _⟩
  | @cons x y p e ih =>
    obtain ⟨p', hp', hsub⟩ := ih
    have harrows : arrows (Q := Q) (cons p e) = arrows (Q := Q) p ++ [⟨_, _, e⟩] :=
      arrows_cons p e
    rw [harrows]
    by_cases hy : y ∈ p'.vertices
    · -- `y` already occurs on `p'`: keep the initial segment of `p'` ending at `y`
      obtain ⟨p₁, p₂, hp⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ p' _ hy
      have hp : p' = comp (Q := Q) p₁ p₂ := hp
      subst hp
      refine ⟨p₁, hp'.of_comp_left, List.subset_append_of_subset_left _ (fun a ha ↦ hsub ?_)⟩
      rw [arrows_comp]
      exact List.mem_append_left _ ha
    · -- `y` is new: extend `p'` by `e`
      refine ⟨p'.cons e, hp'.cons hy e, ?_⟩
      rw [arrows_cons]
      exact List.append_subset.2
        ⟨List.subset_append_of_subset_left _ hsub, List.subset_append_right _ _⟩

/-- A walk that is not a path runs around a closed walk of positive length: it is
`p₁.comp (c.comp p₂)` for some closed walk `c` with `0 < c.length`. -/
theorem exists_eq_comp_comp_of_not_isPath {s t : V} {p : ArrowWalk Q s t} (hp : ¬p.IsPath) :
    ∃ (v : V) (p₁ : ArrowWalk Q s v) (c : ArrowWalk Q v v) (p₂ : ArrowWalk Q v t),
      0 < c.length ∧ p = p₁.comp (c.comp p₂) := by
  induction p with
  | nil => exact absurd (isPath_nil s) hp
  | @cons x y p e ih =>
    by_cases hpath : IsPath (Q := Q) p
    · -- `p` is a path, so the last arrow returns to a vertex `y` of `p`
      have hy : y ∈ vertices (Q := Q) p := by_contra fun hy ↦ hp (hpath.cons hy e)
      obtain ⟨p₁, p₂, rfl⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q⟩ _ _ p _ hy
      exact ⟨y, p₁, cons (Q := Q) p₂ e, nil y, by simp, by simp [comp]⟩
    · obtain ⟨v, p₁, c, p₂, hc, rfl⟩ := ih hpath
      exact ⟨v, p₁, c, cons (Q := Q) p₂ e, hc, by simp [comp]⟩

/-- Induction on closed walks by splitting off positive-length closed subwalks.
It suffices to handle the empty walk, a path with its closing arrow, and insertion of a
closed subwalk into another nonempty closed walk. -/
@[elab_as_elim]
theorem closed_induction {motive : ∀ a : V, ArrowWalk Q a a → Prop}
    (nil : ∀ a, motive a (.nil a))
    (cycle : ∀ {a b} (p : ArrowWalk Q a b) (e : Q b a), p.IsPath → motive a (p.cons e))
    (split : ∀ {a b c} (q : ArrowWalk Q a c) (r : ArrowWalk Q c c)
      (s : ArrowWalk Q c b) (e : Q b a), 0 < r.length → motive c r →
        motive a ((q.comp s).cons e) → motive a ((q.comp (r.comp s)).cons e))
    {a : V} (p : ArrowWalk Q a a) : motive a p := by
  suffices ∀ n, ∀ (a : V) (p : ArrowWalk Q a a), p.length = n → motive a p from
    this p.length a p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro a p hn
    classical
    cases p with
    | nil => exact nil a
    | @cons b _ p e =>
      by_cases hp : IsPath (Q := Q) p
      · exact cycle p e hp
      obtain ⟨c, q, r, s, hr, rfl⟩ := exists_eq_comp_comp_of_not_isPath (Q := Q) hp
      simp only [length, Quiver.Path.length_cons, Quiver.Path.length_comp] at hn hr
      apply split q r s e hr
      · apply ih _ ?_ c r rfl
        simp only [length]
        omega
      · apply ih _ ?_ a ((q.comp s).cons e) rfl
        simp only [length, Quiver.Path.length_cons, Quiver.Path.length_comp]
        omega

/-- A walk traversing only arrows of another walk from the same vertex visits only vertices of that
walk. -/
theorem vertices_subset_of_arrows_subset {s t t' : V} {p : ArrowWalk Q s t}
    {p' : ArrowWalk Q s t'} (h : p'.arrows ⊆ p.arrows) : p'.vertices ⊆ p.vertices := by
  rw [vertices_eq_cons_map_target_arrows p', vertices_eq_cons_map_target_arrows p]
  exact List.cons_subset_cons _ (List.map_subset _ h)

private noncomputable def extractionData {s t : V} (p : ArrowWalk Q s t) :
    {q : ArrowWalk Q s t // q.IsPath ∧ q.arrows ⊆ p.arrows} := by
  classical
  by_cases hp : p.IsPath
  · exact ⟨p, hp, fun _ ↦ id⟩
  · let h := p.exists_isPath_arrows_subset
    exact ⟨Classical.choose h, (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩

/-- Choose a simple path with the same endpoints as `p`, using only arrows traversed by `p`.
An already simple path is left unchanged. -/
noncomputable def extractPath {s t : V} (p : ArrowWalk Q s t) : ArrowWalk Q s t :=
  (extractionData p).val

/-- The path extracted from a directed walk is simple. -/
@[simp]
theorem isPath_extractPath {s t : V} (p : ArrowWalk Q s t) : p.extractPath.IsPath :=
  (extractionData p).property.1

/-- Extracting a path introduces no arrows. -/
theorem arrows_extractPath_subset {s t : V} (p : ArrowWalk Q s t) :
    p.extractPath.arrows ⊆ p.arrows :=
  (extractionData p).property.2

/-- Extracting a path introduces no vertices. -/
theorem vertices_extractPath_subset {s t : V} (p : ArrowWalk Q s t) :
    p.extractPath.vertices ⊆ p.vertices :=
  vertices_subset_of_arrows_subset p.arrows_extractPath_subset

/-- Extracting a path from an already simple path leaves it unchanged. -/
theorem IsPath.extractPath_eq_self {s t : V} {p : ArrowWalk Q s t} (hp : p.IsPath) :
    p.extractPath = p := by
  classical
  simp [extractPath, extractionData, hp]

/-- A directed walk is fixed by path extraction exactly when it is already a path. -/
@[simp]
theorem extractPath_eq_self_iff_isPath {s t : V} {p : ArrowWalk Q s t} :
    p.extractPath = p ↔ p.IsPath :=
  ⟨fun h ↦ h ▸ p.isPath_extractPath, IsPath.extractPath_eq_self⟩

/-- A vertex of a walk other than its source is a vertex after the first. -/
theorem mem_tail_vertices_of_ne {s t v : V} {p : ArrowWalk Q s t} (hv : v ∈ p.vertices)
    (hvs : v ≠ s) : v ∈ p.vertices.tail := by
  have h : p.vertices = s :: p.vertices.tail :=
    List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨Q⟩ s t p)
  rw [h, List.mem_cons] at hv
  exact hv.resolve_left hvs

/-- A vertex of a walk other than its target is a vertex before the last. -/
theorem mem_dropLast_vertices_of_ne {s t v : V} {p : ArrowWalk Q s t} (hv : v ∈ p.vertices)
    (hvt : v ≠ t) : v ∈ p.vertices.dropLast := by
  have h : p.vertices.dropLast ++ [t] = p.vertices :=
    @Quiver.Path.dropLast_append_end_eq V ⟨Q⟩ _ _ p
  rw [← h, List.mem_append, List.mem_singleton] at hv
  exact hv.resolve_right hvt

/-- The vertices after the first of a walk extended by an arrow. -/
theorem tail_vertices_cons {s x y : V} (p : ArrowWalk Q s x) (e : Q x y) :
    (cons p e).vertices.tail = p.vertices.tail ++ [y] := by
  simp [@Quiver.Path.vertices_ne_nil V ⟨Q⟩ _ _ p]

/-- The target of a walk of positive length is a vertex after the first. -/
theorem end_mem_tail_vertices {s t : V} {p : ArrowWalk Q s t} (hp : p.length ≠ 0) :
    t ∈ p.vertices.tail := by
  cases p with
  | nil => exact absurd rfl hp
  | cons p e =>
    rw [tail_vertices_cons p e]
    exact List.mem_append_right _ (List.mem_singleton_self _)

/-- The source of a walk of positive length is a vertex before the last. -/
theorem start_mem_dropLast_vertices {s t : V} {p : ArrowWalk Q s t} (hp : p.length ≠ 0) :
    s ∈ p.vertices.dropLast := by
  have htail : p.vertices.tail ≠ [] := List.ne_nil_of_mem (end_mem_tail_vertices hp)
  have h : p.vertices = s :: p.vertices.tail :=
    List.eq_cons_of_mem_head? (@Quiver.Path.vertices_head? V ⟨Q⟩ s t p)
  rw [h, List.dropLast_cons_of_ne_nil htail]
  exact List.mem_cons_self

/-- The vertices after the first of a composite walk are those of the first walk followed by
those of the second. -/
theorem tail_vertices_comp {s t x : V} (p : ArrowWalk Q s t) (p' : ArrowWalk Q t x) :
    (p.comp p').vertices.tail = p.vertices.tail ++ p'.vertices.tail := by
  rw [← map_target_arrows, ← map_target_arrows, ← map_target_arrows, arrows_comp, List.map_append]

/-- The vertices before the last of a composite walk are those of the first walk followed by
those of the second. -/
theorem dropLast_vertices_comp {s t x : V} (p : ArrowWalk Q s t) (p' : ArrowWalk Q t x) :
    (p.comp p').vertices.dropLast = p.vertices.dropLast ++ p'.vertices.dropLast := by
  rw [vertices_comp, List.dropLast_append_of_ne_nil (@Quiver.Path.vertices_ne_nil V ⟨Q⟩ _ _ p')]

/-- The vertices of a walk after its first remain vertices after the first when the walk is
extended. -/
theorem tail_vertices_subset_tail_vertices_comp {s t x : V} (p : ArrowWalk Q s t)
    (p' : ArrowWalk Q t x) : p.vertices.tail ⊆ (p.comp p').vertices.tail := by
  rw [tail_vertices_comp]
  exact List.subset_append_left _ _

/-- The vertices of a walk before its last remain vertices before the last when the walk is
prefixed by another walk. -/
theorem dropLast_vertices_subset_dropLast_vertices_comp {s t x : V} (p : ArrowWalk Q s t)
    (p' : ArrowWalk Q t x) : p'.vertices.dropLast ⊆ (p.comp p').vertices.dropLast := by
  rw [dropLast_vertices_comp]
  exact List.subset_append_right _ _

/-- The vertices of a contiguous segment of a walk are vertices of the whole walk. -/
theorem vertices_subset_of_eq_comp_comp {s a b t : V} {p : ArrowWalk Q s t}
    {before : ArrowWalk Q s a} {q : ArrowWalk Q a b} {after : ArrowWalk Q b t}
    (h : p = before.comp (q.comp after)) : q.vertices ⊆ p.vertices := by
  rw [h, vertices_comp]
  have harrows : q.arrows ⊆ (q.comp after).arrows := by
    rw [arrows_comp]
    exact List.subset_append_left _ _
  exact List.Subset.trans (vertices_subset_of_arrows_subset harrows)
    (List.subset_append_right _ _)

/-- The arrows of a contiguous segment of a walk are arrows of the whole walk. -/
theorem arrows_subset_of_eq_comp_comp {s a b t : V} {p : ArrowWalk Q s t}
    {before : ArrowWalk Q s a} {q : ArrowWalk Q a b} {after : ArrowWalk Q b t}
    (h : p = before.comp (q.comp after)) : q.arrows ⊆ p.arrows := by
  rw [h, arrows_comp, arrows_comp]
  exact List.Subset.trans (List.subset_append_left _ _) (List.subset_append_right _ _)

/-- A walk of length zero is the walk of length zero at its source. -/
theorem heq_nil_of_length_eq_zero {s t : V} {p : ArrowWalk Q s t} (hp : p.length = 0) :
    HEq p (nil s : ArrowWalk Q s s) := by
  cases p with
  | nil => rfl
  | cons => simp at hp

/-- The vertex sequence of a walk is `[s]` exactly when the walk has length zero. -/
theorem vertices_eq_singleton_iff {s t : V} {p : ArrowWalk Q s t} :
    p.vertices = [s] ↔ p.length = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hlen := congrArg List.length h
    rw [@Quiver.Path.vertices_length V ⟨Q⟩] at hlen
    simpa using hlen
  · cases p with
    | nil => rfl
    | cons => simp at h

/-- Every walk contains a path with the same endpoints that visits only vertices of the walk. -/
theorem exists_isPath_vertices_subset {s t : V} (p : ArrowWalk Q s t) :
    ∃ p' : ArrowWalk Q s t, p'.IsPath ∧ p'.vertices ⊆ p.vertices :=
  let ⟨p', hp', hsub⟩ := exists_isPath_arrows_subset p
  ⟨p', hp', vertices_subset_of_arrows_subset hsub⟩

/-- A walk that visits a vertex of `A` splits at its last vertex in `A`: the rest of the walk
visits no vertex of `A` after its first. -/
theorem exists_eq_comp_forall_tail_vertices_notMem {A : Set V} {s t : V} (p : ArrowWalk Q s t)
    (h : ∃ v ∈ p.vertices, v ∈ A) :
    ∃ a ∈ A, ∃ (before : ArrowWalk Q s a) (rest : ArrowWalk Q a t),
      p = before.comp rest ∧ ∀ v ∈ rest.vertices.tail, v ∉ A := by
  induction p with
  | nil =>
    obtain ⟨v, hv, hvA⟩ := h
    rw [vertices_nil, List.mem_singleton] at hv
    exact ⟨s, hv ▸ hvA, nil s, nil s, by simp, by simp⟩
  | @cons x y p e ih =>
    by_cases hy : y ∈ A
    · exact ⟨y, hy, cons p e, nil y, by simp, by simp⟩
    have hp : ∃ v ∈ vertices (Q := Q) p, v ∈ A := by
      obtain ⟨v, hv, hvA⟩ := h
      simp only [vertices_cons, List.concat_eq_append, List.mem_append,
        List.mem_singleton] at hv
      exact ⟨v, hv.resolve_right fun hvy ↦ hy (hvy ▸ hvA), hvA⟩
    obtain ⟨a, ha, before, rest, rfl, hrest⟩ := ih hp
    refine ⟨a, ha, before, cons rest e, by simp, fun v hv ↦ ?_⟩
    rw [tail_vertices_cons, List.mem_append, List.mem_singleton] at hv
    rcases hv with hv | rfl
    · exact hrest v hv
    · exact hy

/-- A walk that visits a vertex of `B` splits at its first vertex in `B`: the initial walk visits
no vertex of `B` before its last. -/
theorem exists_eq_comp_forall_dropLast_vertices_notMem {B : Set V} {s t : V}
    (p : ArrowWalk Q s t) (h : ∃ v ∈ p.vertices, v ∈ B) :
    ∃ b ∈ B, ∃ (q : ArrowWalk Q s b) (after : ArrowWalk Q b t),
      p = q.comp after ∧ ∀ v ∈ q.vertices.dropLast, v ∉ B := by
  induction p with
  | nil =>
    obtain ⟨v, hv, hvB⟩ := h
    rw [vertices_nil, List.mem_singleton] at hv
    exact ⟨s, hv ▸ hvB, nil s, nil s, by simp, by simp⟩
  | @cons x y p e ih =>
    by_cases hp : ∃ v ∈ vertices (Q := Q) p, v ∈ B
    · obtain ⟨b, hb, q, after, rfl, hq⟩ := ih hp
      exact ⟨b, hb, q, cons after e, by simp, hq⟩
    push Not at hp
    obtain ⟨v, hv, hvB⟩ := h
    simp only [vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
    obtain rfl := hv.resolve_left fun hv ↦ hp v hv hvB
    exact ⟨v, hvB, cons p e, nil v, by simp, by simpa using hp⟩

/-- The split of a walk at its last vertex in `A` is unique. -/
theorem comp_inj_of_forall_tail_vertices_notMem {A : Set V} {s a a' t : V}
    {before : ArrowWalk Q s a} {rest : ArrowWalk Q a t} {before' : ArrowWalk Q s a'}
    {rest' : ArrowWalk Q a' t} (ha : a ∈ A) (ha' : a' ∈ A)
    (hrest : ∀ v ∈ rest.vertices.tail, v ∉ A)
    (hrest' : ∀ v ∈ rest'.vertices.tail, v ∉ A) :
    before.comp rest = before'.comp rest' ↔
      a = a' ∧ HEq before before' ∧ HEq rest rest' := by
  constructor
  · intro h
    induction rest with
    | nil =>
      cases rest' with
      | nil =>
        simp only [Quiver.Path.comp_nil] at h
        exact ⟨rfl, heq_of_eq h, HEq.rfl⟩
      | cons r' e' => exact absurd ha (hrest' _ (end_mem_tail_vertices (by simp)))
    | @cons y t r e ih =>
      cases rest' with
      | nil => exact absurd ha' (hrest _ (end_mem_tail_vertices (by simp)))
      | cons r' e' =>
        simp only [Quiver.Path.comp_cons, Quiver.Path.cons.injEq] at h
        obtain ⟨hy, hcomp, he⟩ := h
        subst hy
        obtain ⟨rfl, hbefore, hr⟩ := ih
          (fun v hv ↦ hrest v (by rw [tail_vertices_cons]; exact List.mem_append_left _ hv))
          (fun v hv ↦ hrest' v (by rw [tail_vertices_cons]; exact List.mem_append_left _ hv))
          (eq_of_heq hcomp)
        obtain rfl := eq_of_heq hr
        obtain rfl := eq_of_heq he
        exact ⟨rfl, hbefore, HEq.rfl⟩
  · rintro ⟨rfl, hbefore, hrest'⟩
    obtain rfl := eq_of_heq hbefore
    obtain rfl := eq_of_heq hrest'
    rfl

/-- The split of a walk at its first vertex in `B` is unique. -/
theorem comp_inj_of_forall_dropLast_vertices_notMem {B : Set V} {s b b' t : V}
    {q : ArrowWalk Q s b} {after : ArrowWalk Q b t} {q' : ArrowWalk Q s b'}
    {after' : ArrowWalk Q b' t} (hb : b ∈ B) (hb' : b' ∈ B)
    (hq : ∀ v ∈ q.vertices.dropLast, v ∉ B)
    (hq' : ∀ v ∈ q'.vertices.dropLast, v ∉ B) :
    q.comp after = q'.comp after' ↔ b = b' ∧ HEq q q' ∧ HEq after after' := by
  constructor
  · intro h
    induction after with
    | nil =>
      cases after' with
      | nil =>
        simp only [Quiver.Path.comp_nil] at h
        exact ⟨rfl, heq_of_eq h, HEq.rfl⟩
      | cons r' e' =>
        simp only [Quiver.Path.comp_nil] at h
        refine absurd hb' (hq _ ?_)
        rw [h]
        exact dropLast_vertices_subset_dropLast_vertices_comp _ _
          (start_mem_dropLast_vertices (by simp))
    | @cons y t r e ih =>
      cases after' with
      | nil =>
        simp only [Quiver.Path.comp_nil] at h
        refine absurd hb (hq' _ ?_)
        rw [← h]
        exact dropLast_vertices_subset_dropLast_vertices_comp _ _
          (start_mem_dropLast_vertices (by simp))
      | cons r' e' =>
        simp only [Quiver.Path.comp_cons, Quiver.Path.cons.injEq] at h
        obtain ⟨hy, hcomp, he⟩ := h
        subst hy
        obtain ⟨rfl, hq₁, hr⟩ := ih (eq_of_heq hcomp)
        obtain rfl := eq_of_heq hq₁
        obtain rfl := eq_of_heq hr
        obtain rfl := eq_of_heq he
        exact ⟨rfl, HEq.rfl, HEq.rfl⟩
  · rintro ⟨rfl, hq', hafter⟩
    obtain rfl := eq_of_heq hq'
    obtain rfl := eq_of_heq hafter
    rfl

/-- A walk from a vertex of `A` to a vertex of `B` has a contiguous segment from its last vertex
in `A` to the first vertex in `B` at or after it. -/
theorem exists_eq_comp_comp_forall_notMem {A B : Set V} {s t : V} (p : ArrowWalk Q s t)
    (hs : s ∈ A) (ht : t ∈ B) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ (q : ArrowWalk Q a b) (before : ArrowWalk Q s a)
      (after : ArrowWalk Q b t), p = before.comp (q.comp after) ∧
        (∀ v ∈ (q.comp after).vertices.tail, v ∉ A) ∧ ∀ v ∈ q.vertices.dropLast, v ∉ B := by
  obtain ⟨a, ha, before, rest, rfl, hrest⟩ :=
    p.exists_eq_comp_forall_tail_vertices_notMem
      ⟨s, @Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ p, hs⟩
  obtain ⟨b, hb, q, after, rfl, hq⟩ :=
    rest.exists_eq_comp_forall_dropLast_vertices_notMem
      ⟨t, @Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ rest, ht⟩
  exact ⟨a, ha, b, hb, q, before, after, rfl, hrest, hq⟩

/-- The segment of a walk from its last vertex in `A` to the first vertex in `B` at or after it is
unique. -/
theorem comp_comp_inj_of_forall_notMem {A B : Set V} {s a a' b b' t : V}
    {before : ArrowWalk Q s a} {q : ArrowWalk Q a b}
    {after : ArrowWalk Q b t} {before' : ArrowWalk Q s a'} {q' : ArrowWalk Q a' b'}
    {after' : ArrowWalk Q b' t} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B)
    (hb' : b' ∈ B) (hA : ∀ v ∈ (q.comp after).vertices.tail, v ∉ A)
    (hA' : ∀ v ∈ (q'.comp after').vertices.tail, v ∉ A) (hB : ∀ v ∈ q.vertices.dropLast, v ∉ B)
    (hB' : ∀ v ∈ q'.vertices.dropLast, v ∉ B) :
    before.comp (q.comp after) = before'.comp (q'.comp after') ↔
      a = a' ∧ b = b' ∧ HEq before before' ∧ HEq q q' ∧ HEq after after' := by
  constructor
  · intro h
    obtain ⟨rfl, hbefore, hrest⟩ :=
      (comp_inj_of_forall_tail_vertices_notMem ha ha' hA hA').mp h
    obtain ⟨rfl, hq, hafter⟩ :=
      (comp_inj_of_forall_dropLast_vertices_notMem hb hb' hB hB').mp (eq_of_heq hrest)
    exact ⟨rfl, rfl, hbefore, hq, hafter⟩
  · rintro ⟨rfl, rfl, hbefore, hq, hafter⟩
    obtain rfl := eq_of_heq hbefore
    obtain rfl := eq_of_heq hq
    obtain rfl := eq_of_heq hafter
    rfl

/-- **Trimming a walk between two vertex sets.** A walk from a vertex of `A` to a vertex of `B`
contains a path from a vertex `a ∈ A` to a vertex `b ∈ B` whose vertices other than `a` and `b`
lie in neither `A` nor `B`, and which visits only vertices and traverses only arrows of the
walk. -/
theorem exists_isPath_interior_notMem {A B : Set V} {s t : V} (p : ArrowWalk Q s t) (hs : s ∈ A)
    (ht : t ∈ B) :
    ∃ a ∈ A, ∃ b ∈ B, ∃ q : ArrowWalk Q a b, q.IsPath ∧ q.vertices ⊆ p.vertices ∧
      q.arrows ⊆ p.arrows ∧ ∀ v ∈ q.vertices, v ≠ a → v ≠ b → v ∉ A ∧ v ∉ B := by
  obtain ⟨p', hp', hsub⟩ := exists_isPath_arrows_subset p
  obtain ⟨a, ha, b, hb, q, before, after, rfl, hA, hB⟩ :=
    p'.exists_eq_comp_comp_forall_notMem hs ht
  exact ⟨a, ha, b, hb, q, hp'.of_comp_right.of_comp_left,
    List.Subset.trans (vertices_subset_of_eq_comp_comp rfl) (vertices_subset_of_arrows_subset hsub),
    List.Subset.trans (arrows_subset_of_eq_comp_comp rfl) hsub, fun v hv hva hvb ↦
      ⟨hA v (tail_vertices_subset_tail_vertices_comp q after (mem_tail_vertices_of_ne hv hva)),
        hB v (mem_dropLast_vertices_of_ne hv hvb)⟩⟩

/-- **Cycle extraction.** Every closed walk of positive length contains a cycle at the same vertex
that traverses only arrows of the walk. -/
theorem exists_isCycle_arrows_subset {s : V} (c : ArrowWalk Q s s) (hc : 0 < c.length) :
    ∃ c' : ArrowWalk Q s s, c'.IsCycle ∧ c'.arrows ⊆ c.arrows := by
  cases c with
  | nil => simp at hc
  | @cons u _ p e =>
    obtain ⟨p', hp', hsub⟩ := exists_isPath_arrows_subset (Q := Q) p
    refine ⟨p'.cons e, hp'.isCycle_cons e, ?_⟩
    rw [arrows_cons, arrows_cons]
    exact List.append_subset.2
      ⟨List.subset_append_of_subset_left _ hsub, List.subset_append_right _ _⟩

/-! ### Bottlenecks -/

section Bottleneck

variable {K : Type w} [LinearOrder K]

/-- The *bottleneck* of a walk `p` that traverses at least one arrow, for the capacities `c`: the
least capacity of an arrow traversed by `p`. -/
def bottleneck (c : Assignment Q K) {s t : V} (p : ArrowWalk Q s t) (hne : p.arrows ≠ []) : K :=
  (p.arrows.map fun a ↦ c a.2.2).min (by simpa using hne)

variable {c : Assignment Q K} {s t : V} {p : ArrowWalk Q s t} {hne : p.arrows ≠ []}

/-- A value is at most the bottleneck exactly when it is at most every capacity along the walk. -/
theorem le_bottleneck_iff {x : K} :
    x ≤ p.bottleneck c hne ↔ ∀ a ∈ p.arrows, x ≤ c a.2.2 := by
  simp only [bottleneck, List.le_min_iff, List.forall_mem_map]

theorem bottleneck_le {a : Σ x y, Q x y} (ha : a ∈ p.arrows) : p.bottleneck c hne ≤ c a.2.2 :=
  le_bottleneck_iff.1 le_rfl a ha

/-- The bottleneck is attained on an arrow traversed by the walk. -/
theorem exists_mem_bottleneck_eq : ∃ a ∈ p.arrows, p.bottleneck c hne = c a.2.2 := by
  simpa [bottleneck, eq_comm] using List.min_mem (l := p.arrows.map fun a ↦ c a.2.2)
    (by simpa using hne)

/-- The bottleneck lies in every set that contains the capacities along the walk. -/
theorem bottleneck_mem {A : Set K} (h : ∀ a ∈ p.arrows, c a.2.2 ∈ A) : p.bottleneck c hne ∈ A := by
  obtain ⟨a, ha, hb⟩ := exists_mem_bottleneck_eq (c := c) (hne := hne)
  exact hb ▸ h a ha

/-- A value is below the bottleneck exactly when it is below every capacity along the walk. -/
theorem lt_bottleneck_iff {x : K} :
    x < p.bottleneck c hne ↔ ∀ a ∈ p.arrows, x < c a.2.2 :=
  ⟨fun h _ ha ↦ h.trans_le (bottleneck_le ha), bottleneck_mem (A := {y | x < y})⟩

end Bottleneck

end ArrowWalk

/-- An arrow-disjoint family of walks between distinct vertices has distinct members: a walk
between distinct vertices traverses some arrow, which a second copy of it would share. -/
theorem injective_of_pairwise_disjoint_arrows {s t : V} (hst : s ≠ t) {ι : Type*}
    {P : ι → ArrowWalk Q s t} (hP : Pairwise fun i j ↦ (P i).arrows.Disjoint (P j).arrows) :
    Function.Injective P := by
  intro i j hij
  by_contra hne
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ((P j).arrows_ne_nil hst)
  exact hP hne (hij ▸ ha) ha

/-! ### Reachability along arrows of positive capacity -/

section PositiveReachable

variable {K : Type w} [Zero K] [LT K]

/-- The vertex `t` is *positively reachable* from `s` for the capacities `c` when some walk from `s`
to `t` traverses only arrows of positive capacity. For the residual capacities of a flow, such a
walk is an augmenting walk. -/
def PositiveReachable (c : Assignment Q K) (s t : V) : Prop :=
  ∃ p : ArrowWalk Q s t, ∀ a ∈ p.arrows, 0 < c a.2.2

variable {c : Assignment Q K} {s t x : V}

theorem positiveReachable_def :
    PositiveReachable c s t ↔ ∃ p : ArrowWalk Q s t, ∀ a ∈ p.arrows, 0 < c a.2.2 :=
  Iff.rfl

/-- Positive reachability is unchanged by a coefficient map that preserves and reflects
positivity. -/
theorem positiveReachable_map_iff {L : Type*} [Zero L] [LT L] {φ : K → L}
    (hφ : ∀ x, 0 < φ x ↔ 0 < x) : PositiveReachable (c.map φ) s t ↔ PositiveReachable c s t := by
  simp only [positiveReachable_def, Assignment.map_apply, hφ]

@[refl, simp]
theorem PositiveReachable.refl (c : Assignment Q K) (s : V) : PositiveReachable c s s :=
  ⟨ArrowWalk.nil s, by simp⟩

/-- A positively reachable vertex stays reachable along a further arrow of positive capacity. -/
theorem PositiveReachable.tail (h : PositiveReachable c s t) (e : Q t x) (he : 0 < c e) :
    PositiveReachable c s x := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.cons e, fun a ha ↦ ?_⟩
  rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  exacts [hp a ha, he]

/-- The head of an arrow of positive capacity is positively reachable from its tail. -/
theorem PositiveReachable.single (e : Q s t) (he : 0 < c e) : PositiveReachable c s t :=
  (PositiveReachable.refl c s).tail e he

@[trans]
theorem PositiveReachable.trans (h : PositiveReachable c s t) (h' : PositiveReachable c t x) :
    PositiveReachable c s x := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨p', hp'⟩ := h'
  refine ⟨p.comp p', fun a ha ↦ ?_⟩
  rw [ArrowWalk.arrows_comp, List.mem_append] at ha
  exact ha.elim (hp a) (hp' a)

/-- The target of every arrow on a walk from `s` along arrows of positive capacity is positively
reachable from `s`. -/
theorem positiveReachable_of_mem_arrows {p : ArrowWalk Q s t} (hp : ∀ a ∈ p.arrows, 0 < c a.2.2)
    {a : Σ x y, Q x y} (ha : a ∈ p.arrows) : PositiveReachable c s a.2.1 := by
  induction p with
  | nil => simp at ha
  | cons p e ih =>
    simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hp ha
    rcases ha with ha | rfl
    · exact ih (fun a ha ↦ hp a (.inl ha)) ha
    · exact positiveReachable_def.2 ⟨ArrowWalk.cons p e, fun a ha ↦ hp a (by simpa using ha)⟩

/-- Positive reachability is witnessed by a path. -/
theorem positiveReachable_iff_exists_isPath :
    PositiveReachable c s t ↔ ∃ p : ArrowWalk Q s t, p.IsPath ∧ ∀ a ∈ p.arrows, 0 < c a.2.2 := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩⟩
  obtain ⟨p', hp', hsub⟩ := p.exists_isPath_arrows_subset
  exact ⟨p', hp', fun a ha ↦ hp a (hsub ha)⟩

/-- Positive reachability is the reflexive transitive closure of being joined by an arrow of
positive capacity. -/
theorem positiveReachable_iff_reflTransGen :
    PositiveReachable c s t ↔ Relation.ReflTransGen (fun v w ↦ ∃ e : Q v w, 0 < c e) s t := by
  constructor
  · rintro ⟨p, hp⟩
    induction p with
    | nil => exact .refl
    | cons p e ih =>
      simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hp
      exact .tail (ih fun a ha ↦ hp a (.inl ha)) ⟨e, hp _ (.inr rfl)⟩
  · intro h
    induction h with
    | refl => exact .refl c s
    | tail _ he ih => exact ih.tail he.choose he.choose_spec

/-- **Cycles of positive arrows.** Some cycle at `v` traverses only arrows of positive capacity
exactly when `v` reaches itself in one or more steps along arrows of positive capacity. -/
theorem exists_isCycle_iff_transGen {v : V} :
    (∃ p : ArrowWalk Q v v, p.IsCycle ∧ ∀ a ∈ p.arrows, 0 < c a.2.2) ↔
      Relation.TransGen (fun v w ↦ ∃ e : Q v w, 0 < c e) v v := by
  constructor
  · rintro ⟨p, hp, hpos⟩
    cases p with
    | nil => simp [ArrowWalk.isCycle_def] at hp
    | cons p e =>
      simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hpos
      exact Relation.TransGen.tail'_iff.2 ⟨_, positiveReachable_iff_reflTransGen.1
        ⟨p, fun a ha ↦ hpos a (.inl ha)⟩, e, hpos _ (.inr rfl)⟩
  · intro h
    obtain ⟨u, hvu, e, he⟩ := Relation.TransGen.tail'_iff.1 h
    obtain ⟨p, hp⟩ := positiveReachable_iff_reflTransGen.2 hvu
    obtain ⟨p', hp', hsub⟩ := (p.cons e).exists_isCycle_arrows_subset (by simp)
    refine ⟨p', hp', fun a ha ↦ ?_⟩
    have ha := hsub ha
    rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    exacts [hp a ha, he]

namespace Assignment

/-- An arrow assignment is *acyclic* when no directed cycle traverses only arrows of positive
value. -/
def IsAcyclic (f : Assignment Q K) : Prop :=
  ∀ ⦃v : V⦄ (c : ArrowWalk Q v v), c.IsCycle → ¬∀ a ∈ c.arrows, 0 < f a.2.2

theorem isAcyclic_def (f : Assignment Q K) :
    f.IsAcyclic ↔ ∀ ⦃v : V⦄ (c : ArrowWalk Q v v), c.IsCycle → ¬∀ a ∈ c.arrows, 0 < f a.2.2 :=
  Iff.rfl

/-- An assignment is acyclic exactly when no vertex reaches itself in one or more steps along
arrows of positive value. -/
theorem isAcyclic_iff_forall_not_transGen (f : Assignment Q K) :
    f.IsAcyclic ↔ ∀ v, ¬Relation.TransGen (fun v w ↦ ∃ e : Q v w, 0 < f e) v v := by
  simp only [← exists_isCycle_iff_transGen, not_exists, not_and]
  exact ⟨fun h v c ↦ h c, fun h v c ↦ h v c⟩

end Assignment

variable (c) in
/-- The arrows of positive capacity for `c`, retaining their identities: the arrow family of the
part of `Q` along which positive reachability travels. -/
abbrev PositiveHom (v w : V) : Type v :=
  {e : Q v w // 0 < c e}

variable (c) in
/-- The inclusion of the arrows of positive capacity into the arrow family `Q`. -/
abbrev PositiveHom.incl : @Prefunctor V ⟨PositiveHom c⟩ V ⟨Q⟩ :=
  @Prefunctor.mk V ⟨PositiveHom c⟩ V ⟨Q⟩ (fun v ↦ v) fun e ↦ e.val

/-- A walk along the arrows of positive capacity traverses, in `Q`, the underlying arrows. -/
theorem PositiveHom.arrows_mapPath_incl (p : ArrowWalk (PositiveHom c) s t) :
    ArrowWalk.arrows (Q := Q) (@Prefunctor.mapPath V ⟨PositiveHom c⟩ V ⟨Q⟩ (incl c) s t p) =
      p.arrows.map fun a ↦ ⟨a.1, a.2.1, a.2.2.val⟩ :=
  Prefunctor.arrows_mapPath (incl c) p

/-- Every arrow traversed in `Q` by a walk along the arrows of positive capacity has positive
capacity. -/
theorem PositiveHom.pos_of_mem_arrows_mapPath_incl (p : ArrowWalk (PositiveHom c) s t)
    {a : Σ x y, Q x y} (ha : a ∈ ArrowWalk.arrows (Q := Q)
      (@Prefunctor.mapPath V ⟨PositiveHom c⟩ V ⟨Q⟩ (incl c) s t p)) :
    0 < c a.2.2 := by
  rw [arrows_mapPath_incl] at ha
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 ha
  exact a.2.2.property

/-- A walk along the arrows of positive capacity is a path exactly when it is a path in `Q`. -/
@[simp] theorem PositiveHom.isPath_mapPath_incl_iff {p : ArrowWalk (PositiveHom c) s t} :
    ArrowWalk.IsPath (Q := Q) (@Prefunctor.mapPath V ⟨PositiveHom c⟩ V ⟨Q⟩ (incl c) s t p) ↔
      p.IsPath := by
  rw [ArrowWalk.isPath_def, ArrowWalk.isPath_def, ArrowWalk.vertices_mapPath_of_obj_eq_id _ rfl]

/-- A walk along the arrows of positive capacity is a cycle exactly when it is a cycle in `Q`. -/
theorem PositiveHom.isCycle_mapPath_incl_iff {p : ArrowWalk (PositiveHom c) s s} :
    ArrowWalk.IsCycle (Q := Q) (@Prefunctor.mapPath V ⟨PositiveHom c⟩ V ⟨Q⟩ (incl c) s s p) ↔
      p.IsCycle := by
  rw [ArrowWalk.isCycle_def, ArrowWalk.isCycle_def, ArrowWalk.vertices_mapPath_of_obj_eq_id _ rfl,
    ← ArrowWalk.length_arrows, arrows_mapPath_incl, List.length_map, ArrowWalk.length_arrows]

/-- A walk traversing only arrows of positive capacity is the image of a walk along the arrows of
positive capacity. -/
theorem PositiveHom.exists_mapPath_incl_eq (p : ArrowWalk Q s t)
    (hp : ∀ a ∈ p.arrows, 0 < c a.2.2) :
    ∃ p' : ArrowWalk (PositiveHom c) s t,
      @Prefunctor.mapPath V ⟨PositiveHom c⟩ V ⟨Q⟩ (incl c) s t p' = p := by
  induction p with
  | nil => exact ⟨ArrowWalk.nil s, rfl⟩
  | cons q e ih =>
    simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hp
    obtain ⟨q', rfl⟩ := ih fun a ha ↦ hp a (.inl ha)
    exact ⟨q'.cons ⟨e, hp _ (.inr rfl)⟩, rfl⟩

/-- Positive reachability is reachability along the arrows of positive capacity. -/
theorem positiveReachable_iff_nonempty_arrowWalk :
    PositiveReachable c s t ↔ Nonempty (ArrowWalk (PositiveHom c) s t) := by
  rw [positiveReachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨ArrowWalk.nil s⟩
    | tail _ he ih => exact ⟨ih.some.cons ⟨he.choose, he.choose_spec⟩⟩
  · rintro ⟨p⟩
    induction p with
    | nil => exact .refl
    | cons _ e ih => exact .tail ih ⟨e.val, e.property⟩

/-- A vertex set that no arrow of positive capacity leaves is closed under positive reachability.
-/
theorem PositiveReachable.mem_of_mem {C : Set V} (h : PositiveReachable c s t) (hs : s ∈ C)
    (hC : ∀ ⦃v w : V⦄ (e : Q v w), v ∈ C → 0 < c e → w ∈ C) : t ∈ C := by
  rw [positiveReachable_iff_reflTransGen] at h
  induction h with
  | refl => exact hs
  | tail _ he ih => exact hC he.choose ih he.choose_spec

end PositiveReachable

/-- Positive reachability is unchanged by a strictly monotone coefficient map fixing zero. -/
theorem positiveReachable_map_iff_of_strictMono {K L : Type*} [Zero K] [LinearOrder K] [Zero L]
    [Preorder L] {c : Assignment Q K} {φ : K → L} (hφ : StrictMono φ) (hφ₀ : φ 0 = 0) {s t : V} :
    PositiveReachable (c.map φ) s t ↔ PositiveReachable c s t :=
  positiveReachable_map_iff fun x ↦ by rw [← hφ₀, hφ.lt_iff_lt]

open Relation in
/-- If no vertex reaches itself along positive arrows and some arrow is positive, there is a
positive path between distinct vertices, with no positive arrow entering its initial vertex and no
positive arrow leaving its final vertex. -/
lemma exists_isPath_of_isAcyclic {K : Type w} [Zero K] [LinearOrder K] [Finite V]
    {f : Assignment Q K} (hf : 0 ≤ f) (hacyc : f.IsAcyclic) {x y : V} (e : Q x y)
    (he : 0 < f e) :
    ∃ (s t : V) (p : ArrowWalk Q s t), p.IsPath ∧ s ≠ t ∧ (∀ a ∈ p.arrows, 0 < f a.2.2) ∧
      (∀ w (e : Q w s), f e = 0) ∧ ∀ w (e : Q t w), f e = 0 := by
  rw [Assignment.isAcyclic_iff_forall_not_transGen] at hacyc
  set R : V → V → Prop := fun v w ↦ ∃ e : Q v w, 0 < f e
  have : IsTrans V (TransGen R) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have : IsTrans V (flip (TransGen R)) := ⟨fun _ _ _ h₁ h₂ ↦ TransGen.trans h₂ h₁⟩
  have : Std.Irrefl (TransGen R) := ⟨hacyc⟩
  have : Std.Irrefl (flip (TransGen R)) := ⟨hacyc⟩
  obtain ⟨s, hs, hmin⟩ := (Finite.wellFounded_of_trans_of_irrefl (TransGen R)).has_min
    {s | ReflTransGen R s x} ⟨x, .refl⟩
  obtain ⟨t, ht, hmax⟩ := (Finite.wellFounded_of_trans_of_irrefl (flip (TransGen R))).has_min
    {t | ReflTransGen R y t} ⟨y, .refl⟩
  have hst : TransGen R s t := (TransGen.tail' hs ⟨e, he⟩).trans_left ht
  obtain ⟨p, hp, hpos⟩ :=
    positiveReachable_iff_exists_isPath.1 (positiveReachable_iff_reflTransGen.2 hst.to_reflTransGen)
  refine ⟨s, t, p, hp, fun h ↦ hacyc s (h ▸ hst), hpos, fun w e' ↦ ?_, fun w e' ↦ ?_⟩
  · refine le_antisymm (not_lt.1 fun h ↦ ?_) (hf _ _ e')
    exact hmin w (ReflTransGen.head ⟨e', h⟩ hs) (.single ⟨e', h⟩)
  · refine le_antisymm (not_lt.1 fun h ↦ ?_) (hf _ _ e')
    exact hmax w (ht.tail ⟨e', h⟩) (.single ⟨e', h⟩)

/-! ### Reachability after deleting arrows -/

section ReachableWithout

variable {F G : Set (Σ x y, Q x y)} {s t x : V}

/-- The vertex `t` is *reachable from `s` without the arrows of `F`* when some walk from `s` to `t`
traverses no arrow of `F`: reachability after deleting the arrows of `F`, which are identified in
the total arrow type, so that parallel arrows are deleted separately. -/
def ReachableWithout (F : Set (Σ x y, Q x y)) (s t : V) : Prop :=
  ∃ p : ArrowWalk Q s t, ∀ a ∈ p.arrows, a ∉ F

theorem reachableWithout_def :
    ReachableWithout F s t ↔ ∃ p : ArrowWalk Q s t, ∀ a ∈ p.arrows, a ∉ F :=
  Iff.rfl

/-- Deleting no arrows, reachability is the existence of a walk. -/
@[simp]
theorem reachableWithout_empty_iff :
    ReachableWithout (∅ : Set (Σ x y, Q x y)) s t ↔ Nonempty (ArrowWalk Q s t) := by
  simp [reachableWithout_def]

@[refl, simp]
theorem ReachableWithout.refl (F : Set (Σ x y, Q x y)) (s : V) : ReachableWithout F s s :=
  ⟨ArrowWalk.nil s, by simp⟩

/-- A reachable vertex stays reachable along a further arrow outside `F`. -/
theorem ReachableWithout.tail (h : ReachableWithout F s t) (e : Q t x) (he : ⟨t, x, e⟩ ∉ F) :
    ReachableWithout F s x := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.cons e, fun a ha ↦ ?_⟩
  rw [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
  rcases ha with ha | rfl
  exacts [hp a ha, he]

@[trans]
theorem ReachableWithout.trans (h : ReachableWithout F s t) (h' : ReachableWithout F t x) :
    ReachableWithout F s x := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨p', hp'⟩ := h'
  refine ⟨p.comp p', fun a ha ↦ ?_⟩
  rw [ArrowWalk.arrows_comp, List.mem_append] at ha
  exact ha.elim (hp a) (hp' a)

/-- Deleting fewer arrows preserves reachability. -/
theorem ReachableWithout.mono (hFG : F ⊆ G) (h : ReachableWithout G s t) :
    ReachableWithout F s t :=
  let ⟨p, hp⟩ := h
  ⟨p, fun a ha haF ↦ hp a ha (hFG haF)⟩

/-- Reachability after deleting arrows is witnessed by a path. -/
theorem reachableWithout_iff_exists_isPath :
    ReachableWithout F s t ↔ ∃ p : ArrowWalk Q s t, p.IsPath ∧ ∀ a ∈ p.arrows, a ∉ F := by
  refine ⟨fun ⟨p, hp⟩ ↦ ?_, fun ⟨p, _, hp⟩ ↦ ⟨p, hp⟩⟩
  obtain ⟨p', hp', hsub⟩ := p.exists_isPath_arrows_subset
  exact ⟨p', hp', fun a ha ↦ hp a (hsub ha)⟩

/-- A vertex set that no arrow outside `F` leaves contains every vertex reachable without the
arrows of `F` from one of its members. -/
theorem ReachableWithout.mem_of_mem {C : Set V} (h : ReachableWithout F s t) (hs : s ∈ C)
    (hC : ∀ ⦃v w : V⦄ (e : Q v w), v ∈ C → ⟨v, w, e⟩ ∉ F → w ∈ C) : t ∈ C := by
  obtain ⟨p, hp⟩ := h
  induction p with
  | nil => exact hs
  | cons p e ih =>
    simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hp
    exact hC e (ih fun a ha ↦ hp a (.inl ha)) (hp _ (.inr rfl))

variable (F) in
/-- The arrows outside `F`, retaining their identities: the arrow family of `Q` with the arrows of
`F` deleted, along which reachability without the arrows of `F` travels. -/
abbrev WithoutHom (v w : V) : Type v :=
  {e : Q v w // ⟨v, w, e⟩ ∉ F}

variable (F) in
/-- The inclusion of the arrows outside `F` into the arrow family `Q`. -/
abbrev WithoutHom.incl : @Prefunctor V ⟨WithoutHom F⟩ V ⟨Q⟩ :=
  @Prefunctor.mk V ⟨WithoutHom F⟩ V ⟨Q⟩ (fun v ↦ v) fun e ↦ e.val

/-- A walk traversing no arrow of `F` is the image of a walk along the arrows outside `F`. -/
theorem WithoutHom.exists_mapPath_incl_eq (p : ArrowWalk Q s t) (hp : ∀ a ∈ p.arrows, a ∉ F) :
    ∃ p' : ArrowWalk (WithoutHom F) s t,
      @Prefunctor.mapPath V ⟨WithoutHom F⟩ V ⟨Q⟩ (incl F) s t p' = p := by
  induction p with
  | nil => exact ⟨ArrowWalk.nil s, rfl⟩
  | cons q e ih =>
    simp only [ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at hp
    obtain ⟨q', rfl⟩ := ih fun a ha ↦ hp a (.inl ha)
    exact ⟨q'.cons ⟨e, hp _ (.inr rfl)⟩, rfl⟩

/-- Reachability without the arrows of `F` is reachability along the arrows outside `F`. -/
theorem reachableWithout_iff_nonempty_arrowWalk :
    ReachableWithout F s t ↔ Nonempty (ArrowWalk (WithoutHom F) s t) := by
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨(WithoutHom.exists_mapPath_incl_eq p hp).choose⟩
  · rintro ⟨p⟩
    induction p with
    | nil => exact .refl F s
    | cons _ e ih => exact ih.tail e.val e.property

end ReachableWithout

/-! ### Reachability avoiding a vertex set -/

section ReachableAvoiding

variable {X Y : Set V} {s t x : V}

/-- A walk between distinct vertices `s` and `t`, with no arrow from `s` to `t`, visits a vertex
other than `s` and `t`. -/
theorem ArrowWalk.exists_mem_vertices_ne_ne (hst : s ≠ t) (hadj : IsEmpty (Q s t))
    (p : ArrowWalk Q s t) : ∃ v ∈ p.vertices, v ≠ s ∧ v ≠ t := by
  suffices h : ∀ {x : V} (p : ArrowWalk Q s x), x = t → ∃ v ∈ p.vertices, v ≠ s ∧ v ≠ t from
    h p rfl
  intro x p
  induction p with
  | nil => exact fun h ↦ absurd h hst
  | @cons y z q e ih =>
    intro hz
    subst z
    have hmem {v : V} (hv : v ∈ ArrowWalk.vertices (Q := Q) q) :
        v ∈ (ArrowWalk.cons q e).vertices := by
      simp [ArrowWalk.vertices, Quiver.Path.vertices_cons, hv]
    by_cases hys : y = s
    · subst hys
      exact isEmptyElim e
    by_cases hyt : y = t
    · obtain ⟨v, hv, h⟩ := ih hyt
      exact ⟨v, hmem hv, h⟩
    · exact ⟨y, hmem (@Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ q), hys, hyt⟩

variable (Q) in
/-- The vertex `t` is *reachable from `s` avoiding `X`* when some walk from `s` to `t` visits no
vertex of `X`: reachability after deleting the vertices of `X`. In particular neither endpoint lies
in `X`. -/
def ReachableAvoiding (X : Set V) (s t : V) : Prop :=
  ∃ p : ArrowWalk Q s t, ∀ v ∈ p.vertices, v ∉ X

theorem reachableAvoiding_def :
    ReachableAvoiding Q X s t ↔ ∃ p : ArrowWalk Q s t, ∀ v ∈ p.vertices, v ∉ X :=
  Iff.rfl

/-- With no direct arrow between distinct terminals, deleting all nonterminals separates them. -/
theorem not_reachableAvoiding_nonterminals (hst : s ≠ t) (hadj : IsEmpty (Q s t)) :
    ¬ReachableAvoiding Q {v | v ≠ s ∧ v ≠ t} s t := by
  intro h
  obtain ⟨p, hp⟩ := reachableAvoiding_def.1 h
  obtain ⟨v, hv, hvs, hvt⟩ := p.exists_mem_vertices_ne_ne hst hadj
  exact hp v hv ⟨hvs, hvt⟩

theorem ReachableAvoiding.source_notMem (h : ReachableAvoiding Q X s t) : s ∉ X :=
  let ⟨p, hp⟩ := h
  hp s (@Quiver.Path.start_mem_vertices V ⟨Q⟩ _ _ p)

theorem ReachableAvoiding.target_notMem (h : ReachableAvoiding Q X s t) : t ∉ X :=
  let ⟨p, hp⟩ := h
  hp t (@Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ p)

theorem ReachableAvoiding.refl (hs : s ∉ X) : ReachableAvoiding Q X s s :=
  ⟨ArrowWalk.nil s, by simpa [ArrowWalk.vertices] using hs⟩

@[simp]
theorem reachableAvoiding_self_iff : ReachableAvoiding Q X s s ↔ s ∉ X :=
  ⟨ReachableAvoiding.source_notMem, ReachableAvoiding.refl⟩

@[trans]
theorem ReachableAvoiding.trans (h : ReachableAvoiding Q X s t) (h' : ReachableAvoiding Q X t x) :
    ReachableAvoiding Q X s x := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨p', hp'⟩ := h'
  refine ⟨p.comp p', fun v hv ↦ ?_⟩
  rw [ArrowWalk.vertices_comp, List.mem_append] at hv
  exact hv.elim (fun hv ↦ hp v (List.mem_of_mem_dropLast hv)) (hp' v)

/-- A reachable vertex stays reachable along a further arrow to a vertex outside `X`. -/
theorem ReachableAvoiding.tail (h : ReachableAvoiding Q X s t) (e : Q t x) (hx : x ∉ X) :
    ReachableAvoiding Q X s x := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.cons e, fun v hv ↦ ?_⟩
  rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton] at hv
  rcases hv with hv | rfl
  exacts [hp v hv, hx]

/-- A vertex set that no arrow between vertices outside `X` leaves contains every vertex reachable
avoiding `X` from one of its members. -/
theorem ReachableAvoiding.mem_of_mem {C : Set V} (h : ReachableAvoiding Q X s t) (hs : s ∈ C)
    (hC : ∀ ⦃v w : V⦄, Q v w → v ∈ C → v ∉ X → w ∉ X → w ∈ C) : t ∈ C := by
  obtain ⟨p, hp⟩ := h
  induction p with
  | nil => exact hs
  | @cons y z p e ih =>
    have hp' : ∀ v ∈ ArrowWalk.vertices (Q := Q) p, v ∉ X := fun v hv ↦
      hp v (by simp [ArrowWalk.vertices, Quiver.Path.vertices_cons, hv])
    exact hC e (ih hp') (hp' y (@Quiver.Path.end_mem_vertices V ⟨Q⟩ _ _ p))
      (hp z (by simp [ArrowWalk.vertices, Quiver.Path.vertices_cons]))

/-- Deleting arrows with an endpoint in `X` does not change reachability avoiding `X`. -/
theorem ReachableAvoiding.withoutHom {F : Set (Σ x y, Q x y)} (h : ReachableAvoiding Q X s t)
    (hF : ∀ a ∈ F, a.1 ∈ X ∨ a.2.1 ∈ X) : ReachableAvoiding (WithoutHom F) X s t :=
  h.mem_of_mem (C := {v | ReachableAvoiding (WithoutHom F) X s v}) (.refl h.source_notMem)
    fun _ _ e hv hvX hwX ↦ hv.tail ⟨e, fun he ↦ (hF _ he).elim hvX hwX⟩ hwX

/-- Avoiding fewer vertices preserves reachability. -/
theorem ReachableAvoiding.mono (hXY : X ⊆ Y) (h : ReachableAvoiding Q Y s t) :
    ReachableAvoiding Q X s t :=
  let ⟨p, hp⟩ := h
  ⟨p, fun v hv hvX ↦ hp v hv (hXY hvX)⟩

/-- Avoiding no vertices, reachability is the existence of a walk. -/
@[simp]
theorem reachableAvoiding_empty_iff :
    ReachableAvoiding Q ∅ s t ↔ Nonempty (ArrowWalk Q s t) := by
  simp [reachableAvoiding_def]

end ReachableAvoiding

/-! ### Internally disjoint walks -/

section InternallyDisjoint

variable {s t : V} {p q : ArrowWalk Q s t}

/-- Two walks from `s` to `t` are *internally disjoint* when they share no vertex other than `s`
and `t`. -/
def ArrowWalk.InternallyDisjoint (p q : ArrowWalk Q s t) : Prop :=
  ∀ v ∈ p.vertices, v ∈ q.vertices → v = s ∨ v = t

theorem ArrowWalk.internallyDisjoint_def :
    p.InternallyDisjoint q ↔ ∀ v ∈ p.vertices, v ∈ q.vertices → v = s ∨ v = t :=
  Iff.rfl

theorem ArrowWalk.InternallyDisjoint.symm (h : p.InternallyDisjoint q) : q.InternallyDisjoint p :=
  fun v hq hp ↦ h v hp hq

theorem ArrowWalk.internallyDisjoint_comm : p.InternallyDisjoint q ↔ q.InternallyDisjoint p :=
  ⟨.symm, .symm⟩

/-- A family of pairwise internally disjoint walks from `s` to `t`, each visiting a vertex other
than `s` and `t`, has distinct members: such a vertex would be shared by two copies of a walk. -/
theorem injective_of_pairwise_internallyDisjoint {ι : Type*} {P : ι → ArrowWalk Q s t}
    (hP : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    (h : ∀ i, ∃ v ∈ (P i).vertices, v ≠ s ∧ v ≠ t) : Function.Injective P := by
  intro i j hij
  by_contra hne
  obtain ⟨v, hv, hvs, hvt⟩ := h i
  exact (hP hne v hv (hij ▸ hv)).elim hvs hvt

end InternallyDisjoint

end TauCeti
