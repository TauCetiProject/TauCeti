/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Equiv.Bool
public import TauCeti.Combinatorics.CombinatorialMap.Bipartite
public import TauCeti.Combinatorics.CombinatorialMap.DeleteEdge.Basic
import TauCeti.Dynamics.Ergodic.InducedMap.Perm
import TauCeti.Dynamics.PeriodicPts.Basic
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit

/-!
# Inserting an edge into a combinatorial map

Let `M` be a combinatorial map with darts `D`. This file adds one edge to `M`, with the two darts
`inr true` and `inr false` of `D ⊕ Bool`. This is the inverse operation of the deletion of an edge
(`TauCeti.CombinatorialMap.deleteEdge`).

An end of the new edge is placed at a corner, given by the dart before which it is inserted in the
rotation, or at a new vertex (`TauCeti.CombinatorialMap.insertEdge`). All maps on `D ⊕ Bool` in
which the two new darts form an edge are obtained in this way.

If both ends are placed at corners of the same finite face, then the new edge is a chord that cuts
this face into two (`TauCeti.CombinatorialMap.insertChord`). It is described by the dart `a` after
the first corner and by a number `k`. If the face has degree `n` and `k ≤ n`, then `k` is the number
of darts of the face between the two corners, and the two parts have degrees `k + 1` and
`n - k + 1`. The two extreme values `k = 0` and `k = n` insert a loop at the corner before `a`, with
one or the other of its sides empty. Values `k > n` give the same map as `k = n`.

If the face of `a` is infinite, then for every `k` the map `insertChord a k` has a loop at the
corner before `a`, with nothing on the side of `inr true`. An edge between two different corners of
an infinite face is not of this form.

Inserting a chord does not change the vertices and the other faces, nor whether the map is
connected. For finitely many darts it does not change the genus either.

If there are finitely many darts and an old dart starts at the vertex of `inr true`, then the chords
are the inserted edges that have different faces on their two sides. Hence such a map corresponds to
a map with one edge less, a dart `a` and a number `k` between `0` and the degree of the face of `a`.

A map without darts has no corner to start from, and a loop at a new vertex takes the place of the
chord. The map `TauCeti.CombinatorialMap.insertChordAt` has a dart or `none` as its argument and
covers both cases, so that every edge of a finite connected map that lies between two different
faces is obtained in this way.

## Main definitions

* `TauCeti.CombinatorialMap.insertEdge`: the map after inserting an edge at two corners.
* `TauCeti.CombinatorialMap.insertChord`: the map after cutting a face into two by a chord.
* `TauCeti.CombinatorialMap.insertChordAt`: the chord at a root, or the loop if there is no root.

## Main statements

* `TauCeti.CombinatorialMap.exists_transport_eq_deleteEdge_insertEdge`: deleting the inserted edge
  gives back the original map.
* `TauCeti.CombinatorialMap.exists_insertEdge_eq`, `TauCeti.CombinatorialMap.insertEdge_inj`: every
  map in which the new darts form an edge comes from exactly one map and one pair of places
  `a`, `b` for the two ends with `a ≠ inr false`.
* `TauCeti.CombinatorialMap.vertexCount_insertEdge`: the inserted edge adds one vertex for each of
  its ends at a new vertex.
* `TauCeti.CombinatorialMap.apply_insertEdge_σ`: how to extend a function that is constant around
  the vertices to the new darts.
* `TauCeti.CombinatorialMap.faceDegree_insertChord_inr_false`,
  `TauCeti.CombinatorialMap.faceDegree_insertChord_inr_true`,
  `TauCeti.CombinatorialMap.faceDegree_insertChord_inl`: the degrees of the two parts of the face,
  and of the other faces.
* `TauCeti.CombinatorialMap.faceOf_insertChord_inl_eq_iff`,
  `TauCeti.CombinatorialMap.faceOf_insertChord_inl_ne_inr`: the faces other than that of `a` keep
  their darts, and they are different from the two faces of the chord.
* `TauCeti.CombinatorialMap.eulerChar_insertChord`,
  `TauCeti.CombinatorialMap.isConnected_insertChord_iff`,
  `TauCeti.CombinatorialMap.isPlanar_insertChord_iff`: a chord does not change whether the map is
  connected. For finitely many darts it changes neither the Euler characteristic, nor whether the
  map is planar.
* `TauCeti.CombinatorialMap.isBipartite_insertChord_iff`: the map with the chord is bipartite iff
  the original map is and `k` is odd, for `k` at most the degree of the face.
* `TauCeti.CombinatorialMap.exists_insertChord_eq`, `TauCeti.CombinatorialMap.insertChord_inj`:
  for finitely many darts, every map in which the new edge lies between two different faces, and in
  which an old dart starts at the vertex of `inr true`, comes from exactly one map, dart `a` and
  number `k` at most the degree of the face of `a`.
* `TauCeti.CombinatorialMap.exists_sumCongr_eq_of_insertEdge_transport_eq`,
  `TauCeti.CombinatorialMap.exists_sumCongr_eq_of_insertChord_transport_eq`,
  `TauCeti.CombinatorialMap.exists_sumCongr_eq_of_insertChordAt_transport_eq`: an isomorphism that
  preserves the new dart `inr true` comes from an isomorphism of the original maps.
* `TauCeti.CombinatorialMap.IsConnected.exists_insertChordAt_eq`: for finitely many darts, a
  connected map in which the new edge lies between two different faces is a chord inserted at the
  root of a connected map, or a loop inserted into the map without darts.

## References

* W. T. Tutte, *Combinatorial oriented maps*, Canad. J. Math. 31 (1979), 986-1004, §4 (deletion of
  an edge).
* G. Miermont, *Aspects of random maps*, Saint-Flour lecture notes, draft of 9 October 2014, §2.1
  (deletion of the root edge of a rooted planar map).
-/

open Equiv Function Set Sum

public section

namespace TauCeti

namespace CombinatorialMap

variable {D D' : Type*} (M : CombinatorialMap D)

/-! ### Insertion of an edge at two corners -/

section InsertEdge

variable [DecidableEq D] [DecidableEq D'] (a b : D ⊕ Bool)

/-- Insert an edge into a map at two corners. The new darts are `inr true` and `inr false`,
exchanged by the edge involution, and the darts of `M` become `inl d`.

Suppose that `a ≠ inr false`. Then the dart `inr true` is inserted into the rotation just before
`a`, and then `inr false` is inserted just before `b`. If `a = inr true`, then `inr true` starts at
a new vertex, which `inr false` joins if also `b = inr true`. If `b = inr false`, then `inr false`
is alone at a new vertex.

Since `inr true` is inserted first, it cannot be inserted before `inr false`. For `a = inr false`
the definition still gives a map, but the description above does not apply to it; the lemmas exclude
this value where it matters. -/
def insertEdge : CombinatorialMap (D ⊕ Bool) where
  σ := swap (inr false) b * swap (inr true) a * Perm.sumCongr M.σ 1
  α := Perm.sumCongr M.α boolNot
  α_involutive := by rintro (d | i) <;> simp
  α_free := by rintro (d | i) <;> simp [M.α_free]

/-- The rotation of `M.insertEdge a b` inserts the two new fixed points into the rotation of `M` by
two transpositions. -/
theorem insertEdge_σ :
    (M.insertEdge a b).σ = swap (inr false) b * swap (inr true) a * Perm.sumCongr M.σ 1 := (rfl)

/-- The old edges are kept. -/
@[simp]
theorem insertEdge_α_inl (d : D) : (M.insertEdge a b).α (inl d) = inl (M.α d) := (rfl)

/-- The two new darts form an edge. -/
@[simp]
theorem insertEdge_α_inr (i : Bool) : (M.insertEdge a b).α (inr i) = inr !i := (rfl)

variable {a b}

/-- For `a ≠ inr false`, the dart after `inr false` in the rotation is `b`. -/
theorem insertEdge_σ_inr_false (ha : a ≠ inr false) :
    (M.insertEdge a b).σ (inr false) = b := by
  simp [insertEdge_σ, swap_apply_of_ne_of_ne, ha.symm]

/-- For `a ≠ inr false`, the dart after `inr true` in the rotation is `a`, unless `inr false` was
then inserted before the same dart `a = b`; in that case it is `inr false`. -/
theorem insertEdge_σ_inr_true (ha : a ≠ inr false) :
    (M.insertEdge a b).σ (inr true) = if a = b then inr false else a := by
  simp [insertEdge_σ, swap_apply_def, ha]

/-- In the rotation, the dart after an old dart is the one of `M`, unless a new dart was inserted
before that one. -/
theorem insertEdge_σ_inl (d : D) : (M.insertEdge a b).σ (inl d) =
    if inl (M.σ d) = a then if b = inr true then inr false else inr true
    else if inl (M.σ d) = b then inr false else inl (M.σ d) := by
  simp only [insertEdge_σ, Perm.mul_apply, Perm.sumCongr_apply, map_inl, swap_apply_def,
    reduceCtorEq, ite_false]
  grind

/-- The map and the places `a`, `b` of the two ends are determined by the map with the inserted
edge, if `inr false` is excluded as a value of `a`. -/
theorem insertEdge_inj {M M' : CombinatorialMap D} {a b a' b' : D ⊕ Bool} (ha : a ≠ inr false)
    (ha' : a' ≠ inr false) :
    M.insertEdge a b = M'.insertEdge a' b' ↔ M = M' ∧ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  have hb : b = b' := by
    rw [← M.insertEdge_σ_inr_false (b := b) ha, h, insertEdge_σ_inr_false _ ha']
  have ha : a = a' := by
    have h₁ := M.insertEdge_σ_inr_true (b := b) ha
    rw [h, insertEdge_σ_inr_true _ ha', hb] at h₁
    grind
  subst ha hb
  refine ⟨CombinatorialMap.ext ?_ ?_, rfl, rfl⟩
  · have h₁ := congrArg σ h
    rw [insertEdge_σ, insertEdge_σ, mul_right_inj] at h₁
    ext d
    simpa using DFunLike.congr_fun h₁ (inl d)
  · ext d
    simpa using DFunLike.congr_fun (congrArg α h) (inl d)

/-- A function on the darts that is constant along the rotation of `M`, and that has the same value
at each new dart as at the dart before which it is inserted, is constant along the rotation of
`M.insertEdge a b`. -/
theorem apply_insertEdge_σ {β : Type*} {f : D ⊕ Bool → β}
    (hσ : ∀ d, f (inl (M.σ d)) = f (inl d)) (ha : f (inr true) = f a) (hb : f (inr false) = f b)
    (x : D ⊕ Bool) : f ((M.insertEdge a b).σ x) = f x := by
  rw [insertEdge_σ, Perm.mul_apply, Perm.mul_apply, apply_swap_eq_self hb, apply_swap_eq_self ha]
  obtain d | i := x
  · simpa using hσ d
  · simp

variable (a b)

/-- Inserting an edge commutes with relabelling the darts. -/
theorem insertEdge_transport (e : D ≃ D') :
    (M.transport e).insertEdge (a.map e id) (b.map e id) =
      (M.insertEdge a b).transport (e.sumCongr (Equiv.refl Bool)) := by
  let f := e.sumCongr (Equiv.refl Bool)
  have hswap (x y : D ⊕ Bool) : f.permCongr (swap x y) = swap (f x) (f y) := by
    rw [permCongr_def, symm_trans_swap_trans]
  have hf (x : D ⊕ Bool) : x.map e id = f x := by rcases x with d | i <;> simp [f]
  have hσ : Perm.sumCongr (M.transport e).σ (1 : Perm Bool) =
      f.permCongr (Perm.sumCongr M.σ 1) := by
    ext (d | i) : 1 <;> simp [f]
  refine CombinatorialMap.ext ?_ ?_
  · rw [insertEdge_σ, transport_σ (M.insertEdge a b), insertEdge_σ, permCongr_mul, permCongr_mul,
      hswap, hswap, hσ, hf, hf]
    simp [f]
  · ext (d | i) : 1 <;> simp

variable {a b}

/-- Every map on `D ⊕ Bool` in which `inr true` and `inr false` form an edge is obtained by
inserting this edge into a map on `D`. -/
theorem exists_insertEdge_eq {N : CombinatorialMap (D ⊕ Bool)}
    (hN : N.α (inr true) = inr false) :
    ∃ M a b, a ≠ inr false ∧ insertEdge M a b = N := by
  have hN' : N.α (inr false) = inr true := by rw [← hN, α_α]
  have hne : N.σ (inr true) ≠ N.σ (inr false) := N.σ.injective.ne (by simp)
  obtain ⟨b, hb⟩ : ∃ b, N.σ (inr false) = b := ⟨_, rfl⟩
  obtain ⟨a, ha, hσr⟩ : ∃ a, a ≠ inr false ∧ N.σ (inr true) = if a = b then inr false else a := by
    by_cases h : N.σ (inr true) = inr false
    · exact ⟨b, by grind, by simpa using h⟩
    · exact ⟨N.σ (inr true), h, by grind⟩
  obtain ⟨σ, hσ⟩ := (Perm.exists_sumCongr_one_eq_iff
    (σ := swap (inr true) a * swap (inr false) b * N.σ)).2 (by
      rintro (_ | _)
      · simp [hb, swap_apply_of_ne_of_ne, ha.symm]
      · by_cases h : a = b <;> simp [hσr, h, swap_apply_of_ne_of_ne, ha])
  let A := PerfectMatching.restrictInl ⟨N.α, N.isPerfectMatching_α⟩
    (by rintro (_ | _) <;> simp [hN, hN'])
  have hA (d : D) : N.α (inl d) = inl (A.val d) :=
    (PerfectMatching.inl_restrictInl_val ⟨N.α, N.isPerfectMatching_α⟩ _ d).symm
  let M : CombinatorialMap D :=
    { σ := σ
      α := A.val
      α_involutive := A.apply_apply
      α_free := A.apply_ne }
  have hMσ : M.σ = σ := rfl
  have hMα : M.α = A.val := rfl
  refine ⟨M, a, b, ha, CombinatorialMap.ext ?_ ?_⟩
  · rw [insertEdge_σ, hMσ, hσ]
    ext x : 1
    simp
  · ext (d | _ | _) : 1 <;> simp [hA, hN, hN', hMα]

variable (a b) in
/-- Forgetting the inserted edge gives back `M`: the edge involution of `M` is the restriction of
that of `M.insertEdge a b`, and its rotation is the first return to the old darts. -/
theorem isSubmapOn_insertEdge : (M.insertEdge a b).IsSubmapOn {inr true, inr false}ᶜ M inl := by
  refine isSubmapOn_iff.2 ⟨inl_injective, ?_, fun d ↦ ⟨(M.insertEdge_α_inl a b d).symm, ?_⟩⟩
  · ext (d | _ | _) <;> simp
  have hd := M.insertEdge_σ_inl (a := a) (b := b) d
  have hr : (M.insertEdge a b).σ (inr true) = swap (inr false) b a := by simp [insertEdge_σ]
  have hs : (M.insertEdge a b).σ (inr false) =
      swap (inr false) b (swap (inr true) a (inr false)) := by simp [insertEdge_σ]
  rw [swap_apply_def] at hr hs
  have hinj := (M.insertEdge a b).σ.injective
  obtain h | h | ⟨x, h⟩ : (M.insertEdge a b).σ (inl d) = inr true ∨
      (M.insertEdge a b).σ (inl d) = inr false ∨ ∃ x, (M.insertEdge a b).σ (inl d) = inl x := by
    grind
  · rw [hinj.inducedMap_compl_pair_of_apply_eq (by simp) h]
    grind
  · rw [pair_comm, hinj.inducedMap_compl_pair_of_apply_eq (by simp) h]
    grind
  · rw [inducedMap_of_apply_mem (by simp [h])]
    grind

variable (a b) in
/-- Inserting an edge neither merges nor splits the vertices of the old darts. -/
@[simp]
theorem vertexOf_insertEdge_inl_eq_iff {d d' : D} :
    (M.insertEdge a b).vertexOf (inl d) = (M.insertEdge a b).vertexOf (inl d') ↔
      M.vertexOf d = M.vertexOf d' :=
  (M.isSubmapOn_insertEdge a b).vertexOf_eq_iff.symm

variable (a b) in
/-- Two old darts lie on the same edge after inserting an edge iff they did before. -/
@[simp]
theorem edgeOf_insertEdge_inl_eq_iff {d d' : D} :
    (M.insertEdge a b).edgeOf (inl d) = (M.insertEdge a b).edgeOf (inl d') ↔
      M.edgeOf d = M.edgeOf d' :=
  (M.isSubmapOn_insertEdge a b).edgeOf_eq_iff.symm

variable (a b) in
/-- For finitely many darts, deleting the inserted edge gives back `M`, with its darts renamed by
`d ↦ inl d`. -/
theorem exists_transport_eq_deleteEdge_insertEdge [Finite D] :
    ∃ e : D ≃ ({inr true, (M.insertEdge a b).α (inr true)}ᶜ : Set (D ⊕ Bool)),
      (∀ d, (e d : D ⊕ Bool) = inl d) ∧
        M.transport e = (M.insertEdge a b).deleteEdge (inr true) := by
  have hsub : (M.insertEdge a b).IsSubmapOn {inr true, (M.insertEdge a b).α (inr true)}ᶜ M inl := by
    simpa only [insertEdge_α_inr, Bool.not_true] using M.isSubmapOn_insertEdge a b
  obtain ⟨e, he, h⟩ := hsub.exists_equiv ((M.insertEdge a b).isSubmapOn_deleteEdge (inr true))
  refine ⟨e, he, CombinatorialMap.ext ?_ ?_⟩
  · ext d : 1
    simpa using (h (e.symm d)).1
  · ext d : 1
    simpa using (h (e.symm d)).2

variable {M} in
/-- **Isomorphisms between maps with an inserted edge.** An isomorphism that preserves the new dart
`inr true` preserves both new darts, and it is an isomorphism of the maps without the new edge that
carries the places of the two ends to each other. The place of `inr true` is required to differ from
`inr false`, which makes the two places unique, see
`TauCeti.CombinatorialMap.insertEdge_inj`. -/
theorem exists_sumCongr_eq_of_insertEdge_transport_eq {M' : CombinatorialMap D'}
    {a b : D ⊕ Bool} {a' b' : D' ⊕ Bool} (ha : a ≠ inr false) (ha' : a' ≠ inr false)
    {e : D ⊕ Bool ≃ D' ⊕ Bool} (he : e (inr true) = inr true)
    (h : (M.insertEdge a b).transport e = M'.insertEdge a' b') :
    ∃ f : D ≃ D', f.sumCongr (Equiv.refl Bool) = e ∧ M.transport f = M' ∧
      a.map f id = a' ∧ b.map f id = b' := by
  have he' : e (inr false) = inr false := by
    simpa [he] using (transport_eq_iff.1 h (inr true)).2
  have hpre : e ⁻¹' {inr true, inr false}ᶜ = {inr true, inr false}ᶜ := by
    ext x
    simp [← he, ← he']
  obtain ⟨f, hf, -⟩ := ((isSubmapOn_transport_iff (M := M.insertEdge a b) (e := e ∘ inl) e).2
    (by simpa [← comp_assoc, hpre] using M.isSubmapOn_insertEdge a b)).exists_equiv
    (h ▸ M'.isSubmapOn_insertEdge a' b')
  obtain rfl : f.sumCongr (Equiv.refl Bool) = e := by
    ext (d | _ | _) : 1 <;> simp [he, he', hf]
  rw [← insertEdge_transport, insertEdge_inj (by rcases a with _ | _ | _ <;> simp_all) ha'] at h
  exact ⟨f, rfl, h⟩

/-- The dart `inr true` inserted before an old dart `a` starts at the vertex of `a`. -/
@[simp]
theorem vertexOf_insertEdge_inl_inr_true (a : D) (b : D ⊕ Bool) :
    (M.insertEdge (inl a) b).vertexOf (inr true) = (M.insertEdge (inl a) b).vertexOf (inl a) := by
  have h₁ := M.insertEdge_σ_inr_true (b := b) (inl_ne_inr (a := a))
  have h₂ := M.insertEdge_σ_inr_false (b := b) (inl_ne_inr (a := a))
  have h₃ := (M.insertEdge (inl a) b).vertexOf_σ (inr true)
  have h₄ := (M.insertEdge (inl a) b).vertexOf_σ (inr false)
  grind

/-- For `a ≠ inr false`, the dart `inr false` inserted before `b` starts at the vertex of `b`. -/
theorem vertexOf_insertEdge_inr_false (ha : a ≠ inr false) :
    (M.insertEdge a b).vertexOf (inr false) = (M.insertEdge a b).vertexOf b := by
  rw [← vertexOf_σ, M.insertEdge_σ_inr_false ha]

/-- For finitely many darts, inserting an edge adds one edge. -/
@[simp]
theorem edgeCount_insertEdge [Finite D] : (M.insertEdge a b).edgeCount = M.edgeCount + 1 := by
  have h := (M.insertEdge a b).two_mul_edgeCount
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    ← M.two_mul_edgeCount] at h
  omega

/-- If `M` has finitely many vertices and `a ≠ inr false`, then inserting an edge adds one vertex
for `inr true` if `a = inr true`, and one for `inr false` if `b = inr false`. -/
theorem vertexCount_insertEdge [Finite M.Vertex] (ha : a ≠ inr false) :
    (M.insertEdge a b).vertexCount =
      M.vertexCount + ((if a = inr true then 1 else 0) + if b = inr false then 1 else 0) := by
  have hfin : Finite (M.insertEdge a b).Vertex := by
    refine Finite.of_surjective (Sum.elim
      (Quotient.lift (s := Perm.SameCycle.setoid M.σ) (fun d ↦ (M.insertEdge a b).vertexOf (inl d))
        fun _ _ h ↦ (M.vertexOf_insertEdge_inl_eq_iff a b).2 (M.vertexOf_eq_vertexOf_iff.2 h))
      fun i : Bool ↦ (M.insertEdge a b).vertexOf (inr i)) fun v ↦ ?_
    obtain ⟨d | i, rfl⟩ := (M.insertEdge a b).vertexOf_surjective v
    · exact ⟨inl (M.vertexOf d), by rw [vertexOf_def]; rfl⟩
    · exact ⟨inr i, rfl⟩
  have h := M.isSubmapOn_insertEdge a b
  have hr := M.insertEdge_σ_inr_true (b := b) ha
  have hs := M.insertEdge_σ_inr_false (b := b) ha
  rw [vertexCount_def, vertexCount_def]
  by_cases hab : a = inr true ∧ b = inr true
  · obtain ⟨rfl, rfl⟩ := hab
    simpa using (Semiconj.orbitCount_add_one_of_inducedMap_compl_pair_of_exchange h.apply_σ
      h.injective h.range_eq (by simpa using hr) hs).symm
  · rw [← Semiconj.orbitCount_add_of_inducedMap_compl_pair h.apply_σ h.injective h.range_eq
      (by grind), hr, hs]
    grind

variable {M} in
/-- A connected map stays connected when an edge is inserted whose first dart starts at an old
vertex. -/
theorem IsConnected.insertEdge (hM : M.IsConnected) (a : D) (b : D ⊕ Bool) :
    (M.insertEdge (inl a) b).IsConnected := by
  obtain ⟨-, h⟩ := M.isConnected_iff_forall_invariant.1 hM
  refine (isConnected_iff_forall_invariant _).2 ⟨⟨inl a⟩, fun p hσ hα ↦ ?_⟩
  have hv {x y : D ⊕ Bool} (hxy : (M.insertEdge (inl a) b).vertexOf x =
      (M.insertEdge (inl a) b).vertexOf y) : p x ↔ p y :=
    Iff.of_eq (((vertexOf_eq_vertexOf_iff _).1 hxy).apply_eq_of_apply_eq fun z ↦ propext (hσ z))
  have hold := h (fun d ↦ p (inl d))
    (fun d ↦ hv ((M.vertexOf_insertEdge_inl_eq_iff _ _).2 (M.vertexOf_σ d)))
    (fun d ↦ by simpa only [insertEdge_α_inl] using hα (inl d))
  have hr : p (inr true) ↔ p (inl a) := hv (M.vertexOf_insertEdge_inl_inr_true a b)
  have hs : p (inr false) ↔ p (inl a) := by
    simpa only [insertEdge_α_inr, Bool.not_true, hr] using hα (inr true)
  have key (x : D ⊕ Bool) : p x ↔ p (inl a) := by
    rcases x with d | _ | _
    · exact ⟨hold d a, hold a d⟩
    · exact hs
    · exact hr
  exact fun x y hx ↦ (key y).2 ((key x).1 hx)

end InsertEdge

/-! ### Insertion of a chord across a face -/

section InsertChord

variable {a : D} {k : ℕ}

variable (a k)
variable [DecidableEq D] [DecidableEq D']

/-- Insert a *chord* across the face of `a`. The new dart `inr true` starts at the corner before
`a`.

If the face of `a` is finite and `k ≤ M.faceDegree a`, then the chord cuts off the first `k` darts
of the face: the new dart `inr false` starts at the corner reached from `a` after `k` steps along
the face, the face of `inr false` consists of `inr false` and the `k` darts
`a, …, M.facePerm^[k - 1] a`, and the face of `inr true` consists of `inr true` and the other darts
of the face of `a`. For `k = 0` and for `k = M.faceDegree a` the chord is a loop, with nothing on
the side of `inr false` or of `inr true` respectively.

Values `k > M.faceDegree a` give the same map as `k = M.faceDegree a`. If the face of `a` is
infinite, then its degree is `0`, and for every `k` the chord is a loop with nothing on the side of
`inr true`. -/
noncomputable def insertChord : CombinatorialMap (D ⊕ Bool) :=
  M.insertEdge (inl a) (if k < M.faceDegree a then inl (M.facePerm^[k] a) else inr true)

/-- A chord is an inserted edge whose first end is before `a`. For `k < M.faceDegree a` its second
end is before the dart `k` steps after `a` in its face. Otherwise, that is, after a full turn of a
finite face or for any `k` if the face is infinite, the second end is before the first one,
`inr true`. -/
theorem insertChord_def : M.insertChord a k =
    M.insertEdge (inl a) (if k < M.faceDegree a then inl (M.facePerm^[k] a) else inr true) := (rfl)

variable {a k}

/-- The old edges are kept. -/
@[simp]
theorem insertChord_α_inl (d : D) : (M.insertChord a k).α (inl d) = inl (M.α d) := (rfl)

/-- The two new darts form an edge. -/
@[simp]
theorem insertChord_α_inr (i : Bool) : (M.insertChord a k).α (inr i) = inr !i := (rfl)

/-- Inserting a chord commutes with relabelling the darts. -/
theorem insertChord_transport (e : D ≃ D') : (M.transport e).insertChord (e a) k =
    (M.insertChord a k).transport (e.sumCongr (Equiv.refl Bool)) := by
  have h : (M.transport e).facePerm^[k] (e a) = e (M.facePerm^[k] a) := by
    rw [facePerm_transport]
    have h : Semiconj e M.facePerm (e.permCongr M.facePerm) := fun d ↦ by simp
    exact (h.iterate_right k a).symm
  rw [insertChord_def, insertChord_def, ← insertEdge_transport, faceDegree_transport,
    symm_apply_apply, h]
  split_ifs <;> rfl

/-- The dart after `inr true` in its face is the first dart of the face of `a` that is not cut off,
or `inr true` itself if `k` is not less than the degree, in particular if the face is infinite. -/
theorem facePerm_insertChord_inr_true : (M.insertChord a k).facePerm (inr true) =
    if k < M.faceDegree a then inl (M.facePerm^[k] a) else inr true := by
  rw [facePerm_apply, insertChord_α_inr, Bool.not_true, insertChord_def,
    insertEdge_σ_inr_false _ inl_ne_inr]

/-- The dart after `inr false` in its face is `a`, or `inr false` itself if no dart is cut off from
a finite face. -/
theorem facePerm_insertChord_inr_false : (M.insertChord a k).facePerm (inr false) =
    if k = 0 ∧ M.faceDegree a ≠ 0 then inr false else inl a := by
  rw [facePerm_apply, insertChord_α_inr, Bool.not_false, insertChord_def,
    insertEdge_σ_inr_true _ inl_ne_inr]
  have h : k < M.faceDegree a → (M.facePerm^[k] a = a ↔ k = 0) := M.iterate_facePerm_eq_self_iff
  grind

/-- The dart after an old dart in its face is the one of `M`, unless a new dart was inserted at the
corner between them. -/
theorem facePerm_insertChord_inl (d : D) : (M.insertChord a k).facePerm (inl d) =
    if M.facePerm d = a then if k < M.faceDegree a then inr true else inr false
    else if k < M.faceDegree a ∧ M.facePerm d = M.facePerm^[k] a then inr false
    else inl (M.facePerm d) := by
  rw [facePerm_apply, insertChord_α_inl, insertChord_def, insertEdge_σ_inl, ← facePerm_apply]
  grind

/-- For `k ≤ M.faceDegree a`, the walk along the face of `inr false` goes through the first `k`
darts of the face of `a`. -/
theorem iterate_facePerm_insertChord_inr_false {i : ℕ} (hi : i < k) (hk : k ≤ M.faceDegree a) :
    (M.insertChord a k).facePerm^[i + 1] (inr false) = inl (M.facePerm^[i] a) := by
  induction i with
  | zero =>
    rw [zero_add, iterate_one, facePerm_insertChord_inr_false, ite_eq_right (by omega),
      iterate_zero_apply]
  | succ i ih =>
    rw [iterate_succ_apply', ih (by omega), facePerm_insertChord_inl,
      ← iterate_succ_apply' M.facePerm, ite_eq_right, ite_eq_right]
    · rintro ⟨hk', h⟩
      exact hi.ne ((M.iterate_facePerm_eq_iterate_iff (by omega) hk').1 h)
    · exact fun h ↦ i.succ_ne_zero ((M.iterate_facePerm_eq_self_iff (by omega)).1 h)

/-- If the face of `a` is finite and `k ≤ M.faceDegree a`, then the walk along the face of
`inr false` returns to `inr false` after `k + 1` steps. -/
theorem iterate_facePerm_insertChord_inr_false_self (ha : M.faceDegree a ≠ 0)
    (hk : k ≤ M.faceDegree a) :
    (M.insertChord a k).facePerm^[k + 1] (inr false) = inr false := by
  obtain _ | k := k
  · rw [zero_add, iterate_one, facePerm_insertChord_inr_false, ite_eq_left ⟨rfl, ha⟩]
  rw [iterate_succ_apply', M.iterate_facePerm_insertChord_inr_false k.lt_succ_self hk,
    facePerm_insertChord_inl, ← iterate_succ_apply' M.facePerm]
  obtain hk | hk := hk.lt_or_eq
  · rw [ite_eq_right (by simp only [M.iterate_facePerm_eq_self_iff hk]; omega),
      ite_eq_left ⟨hk, rfl⟩]
  · simp [hk]

/-- If the face of `a` is finite, then the walk along the face of `inr true` goes through the darts
`M.facePerm^[j] a` of the face of `a` with `k ≤ j < M.faceDegree a`. -/
theorem iterate_facePerm_insertChord_inr_true {i : ℕ} (hi : k + i < M.faceDegree a) :
    (M.insertChord a k).facePerm^[i + 1] (inr true) = inl (M.facePerm^[k + i] a) := by
  induction i with
  | zero =>
    rw [add_zero] at hi ⊢
    rw [zero_add, iterate_one, facePerm_insertChord_inr_true, ite_eq_left hi]
  | succ i ih =>
    rw [iterate_succ_apply', ih (by omega), facePerm_insertChord_inl,
      ← iterate_succ_apply' M.facePerm, ite_eq_right, ite_eq_right, ← add_assoc]
    · rintro ⟨hk, h⟩
      have := (M.iterate_facePerm_eq_iterate_iff hi hk).1 h
      omega
    · exact fun h ↦ (k + i).succ_ne_zero ((M.iterate_facePerm_eq_self_iff hi).1 h)

/-- The walk along the face of `inr true` returns to `inr true` after `M.faceDegree a - k + 1`
steps. This is one step if `k` is at least the degree, in particular if the face is infinite. -/
theorem iterate_facePerm_insertChord_inr_true_self :
    (M.insertChord a k).facePerm^[M.faceDegree a - k + 1] (inr true) = inr true := by
  obtain hk | hk := le_or_gt (M.faceDegree a) k
  · rw [Nat.sub_eq_zero_of_le hk, zero_add, iterate_one, facePerm_insertChord_inr_true,
      ite_eq_right hk.not_gt]
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt hk
  have hlast : (M.insertChord a k).facePerm^[n + 1] (inr true) = inl (M.facePerm^[k + n] a) :=
    M.iterate_facePerm_insertChord_inr_true (by omega)
  have hnext : M.facePerm (M.facePerm^[k + n] a) = a := by
    rw [← iterate_succ_apply' M.facePerm, ← Nat.add_one, ← hn, iterate_facePerm_faceDegree]
  rw [show M.faceDegree a - k = n + 1 by omega, iterate_succ_apply', hlast,
    facePerm_insertChord_inl, ite_eq_left hnext, ite_eq_left hk]

/-- If the face of `a` is finite and `k ≤ M.faceDegree a`, then the face of `inr false` has degree
`k + 1`: it consists of `inr false` and of the `k` darts that are cut off. -/
theorem faceDegree_insertChord_inr_false (ha : M.faceDegree a ≠ 0) (hk : k ≤ M.faceDegree a) :
    (M.insertChord a k).faceDegree (inr false) = k + 1 := by
  rw [faceDegree_def]
  refine minimalPeriod_eq_add_one (fun i hi ↦ ?_)
    (M.iterate_facePerm_insertChord_inr_false_self ha hk)
  rw [M.iterate_facePerm_insertChord_inr_false hi hk]
  exact inl_ne_inr

/-- The face of `inr true` has degree `M.faceDegree a - k + 1`: it consists of `inr true` and of the
darts of the face of `a` that are not cut off, or of `inr true` alone if `k` is at least the degree,
in particular if the face of `a` is infinite. -/
@[simp]
theorem faceDegree_insertChord_inr_true :
    (M.insertChord a k).faceDegree (inr true) = M.faceDegree a - k + 1 := by
  rw [faceDegree_def]
  refine minimalPeriod_eq_add_one (fun i hi ↦ ?_) M.iterate_facePerm_insertChord_inr_true_self
  rw [M.iterate_facePerm_insertChord_inr_true (by omega)]
  exact inl_ne_inr

/-- Values of `k` beyond the degree of the face give the same map as the degree. -/
theorem insertChord_eq_of_faceDegree_le (hk : M.faceDegree a ≤ k) :
    M.insertChord a k = M.insertChord a (M.faceDegree a) := by
  rw [insertChord_def, insertChord_def, ite_eq_right hk.not_gt, ite_eq_right (lt_irrefl _)]

variable (a k)

/-- The two sides of a chord are different faces. -/
@[simp]
theorem faceOf_insertChord_inr_true_ne :
    (M.insertChord a k).faceOf (inr true) ≠ (M.insertChord a k).faceOf (inr false) := by
  intro h
  obtain hk | hk := le_or_gt (M.faceDegree a) k
  · have hfix : IsFixedPt (M.insertChord a k).facePerm (inr true) := by
      rw [IsFixedPt, facePerm_insertChord_inr_true, ite_eq_right hk.not_gt]
    simpa using (((faceOf_eq_faceOf_iff _).1 h).eq_of_left hfix)
  · have hper := M.iterate_facePerm_insertChord_inr_false_self (by omega) hk.le
    obtain ⟨n, hlt, hn⟩ := (Perm.image_iterate_Iio_minimalPeriod
      (mk_mem_periodicPts k.succ_pos hper)).ge ((faceOf_eq_faceOf_iff _).1 h.symm)
    rw [Set.mem_Iio, ← faceDegree_def, M.faceDegree_insertChord_inr_false (by omega) hk.le] at hlt
    obtain _ | i := n
    · simp at hn
    · exact inl_ne_inr
        ((M.iterate_facePerm_insertChord_inr_false (by omega) hk.le).symm.trans hn)

variable {a k}

/-- The walks along the faces other than that of `a` do not change. -/
theorem iterate_facePerm_insertChord_inl {d : D} (hd : M.faceOf d ≠ M.faceOf a) (n : ℕ) :
    (M.insertChord a k).facePerm^[n] (inl d) = inl (M.facePerm^[n] d) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h (i : ℕ) : M.facePerm^[n + 1] d ≠ M.facePerm^[i] a := fun h ↦
      hd (by rw [← M.faceOf_iterate_facePerm (n + 1) d, h, faceOf_iterate_facePerm])
    have h₀ : M.facePerm^[n + 1] d ≠ a := by
      simpa only [iterate_zero_apply] using h 0
    rw [iterate_succ_apply', ih, facePerm_insertChord_inl, ← iterate_succ_apply' M.facePerm,
      ite_eq_right h₀, ite_eq_right fun h' ↦ h k h'.2]

/-- The degrees of the faces other than that of `a` do not change. -/
theorem faceDegree_insertChord_inl {d : D} (hd : M.faceOf d ≠ M.faceOf a) :
    (M.insertChord a k).faceDegree (inl d) = M.faceDegree d := by
  rw [faceDegree_def, faceDegree_def, minimalPeriod_eq_minimalPeriod_iff]
  intro n
  rw [IsPeriodicPt, IsFixedPt, M.iterate_facePerm_insertChord_inl hd, inl_injective.eq_iff,
    IsPeriodicPt, IsFixedPt]

/-- The integer powers of the face permutation do not change on the faces other than that of `a`. -/
private theorem zpow_facePerm_insertChord_inl {d : D} (hd : M.faceOf d ≠ M.faceOf a) (n : ℤ) :
    ((M.insertChord a k).facePerm ^ n) (inl d) = inl ((M.facePerm ^ n) d) := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa only [zpow_natCast, Perm.coe_pow] using M.iterate_facePerm_insertChord_inl hd n
  · obtain ⟨e, rfl⟩ := (M.facePerm ^ n).surjective d
    rw [Perm.coe_pow, faceOf_iterate_facePerm] at hd
    have h := M.iterate_facePerm_insertChord_inl (k := k) hd n
    rw [← Perm.coe_pow, ← Perm.coe_pow] at h
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, Perm.inv_eq_iff_eq, ← Perm.mul_apply _ _ e,
      inv_mul_cancel, Perm.one_apply, h]

/-- The faces other than that of `a` keep their darts: if `d` is not in the face of `a`, then an old
dart is in the face of `d` after inserting the chord iff it was before. -/
theorem faceOf_insertChord_inl_eq_iff {d d' : D} (hd : M.faceOf d ≠ M.faceOf a) :
    (M.insertChord a k).faceOf (inl d) = (M.insertChord a k).faceOf (inl d') ↔
      M.faceOf d = M.faceOf d' := by
  simp only [faceOf_eq_faceOf_iff, Perm.SameCycle, M.zpow_facePerm_insertChord_inl hd,
    inl_injective.eq_iff]

/-- The faces other than that of `a` are different from the faces on the two sides of the chord. -/
theorem faceOf_insertChord_inl_ne_inr {d : D} (hd : M.faceOf d ≠ M.faceOf a) (i : Bool) :
    (M.insertChord a k).faceOf (inl d) ≠ (M.insertChord a k).faceOf (inr i) := by
  rw [Ne, faceOf_eq_faceOf_iff]
  rintro ⟨n, hn⟩
  exact inl_ne_inr ((M.zpow_facePerm_insertChord_inl hd n).symm.trans hn)

/-- For `k ≤ M.faceDegree a`, the first `k` darts of the face of `a` lie in the face of
`inr false`. -/
theorem faceOf_insertChord_inl_iterate_of_lt {i : ℕ} (hi : i < k) (hk : k ≤ M.faceDegree a) :
    (M.insertChord a k).faceOf (inl (M.facePerm^[i] a)) =
      (M.insertChord a k).faceOf (inr false) := by
  rw [← M.iterate_facePerm_insertChord_inr_false hi hk, faceOf_iterate_facePerm]

/-- If the face of `a` is finite, then its darts `M.facePerm^[i] a` with `k ≤ i < M.faceDegree a`
lie in the face of `inr true`. If the face of `a` is infinite, then its degree is `0` and there is
no such `i`. -/
theorem faceOf_insertChord_inl_iterate_of_le {i : ℕ} (hki : k ≤ i) (hi : i < M.faceDegree a) :
    (M.insertChord a k).faceOf (inl (M.facePerm^[i] a)) =
      (M.insertChord a k).faceOf (inr true) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hki
  rw [← M.iterate_facePerm_insertChord_inr_true hi, faceOf_iterate_facePerm]

variable (a k) in
/-- Inserting a chord neither merges nor splits the vertices. -/
@[simp]
theorem vertexOf_insertChord_inl_eq_iff {d d' : D} :
    (M.insertChord a k).vertexOf (inl d) = (M.insertChord a k).vertexOf (inl d') ↔
      M.vertexOf d = M.vertexOf d' := by
  rw [insertChord_def, vertexOf_insertEdge_inl_eq_iff]

variable (a k) in
/-- Two old darts lie on the same edge after inserting a chord iff they did before. -/
@[simp]
theorem edgeOf_insertChord_inl_eq_iff {d d' : D} :
    (M.insertChord a k).edgeOf (inl d) = (M.insertChord a k).edgeOf (inl d') ↔
      M.edgeOf d = M.edgeOf d' := by
  rw [insertChord_def, edgeOf_insertEdge_inl_eq_iff]

variable (a k) in
/-- The dart `inr true` starts at the vertex of `a`. -/
@[simp]
theorem vertexOf_insertChord_inr_true :
    (M.insertChord a k).vertexOf (inr true) = (M.insertChord a k).vertexOf (inl a) := by
  rw [insertChord_def, vertexOf_insertEdge_inl_inr_true]

/-- For `k ≤ M.faceDegree a`, the dart `inr false` starts at the vertex reached from `a` after `k`
steps along the face. -/
theorem vertexOf_insertChord_inr_false (hk : k ≤ M.faceDegree a) :
    (M.insertChord a k).vertexOf (inr false) =
      (M.insertChord a k).vertexOf (inl (M.facePerm^[k] a)) := by
  have h := M.vertexOf_insertEdge_inr_false (a := inl a)
    (b := if k < M.faceDegree a then inl (M.facePerm^[k] a) else inr true) inl_ne_inr
  rw [← insertChord_def] at h
  rw [h]
  obtain hk | rfl := hk.lt_or_eq
  · rw [ite_eq_left hk]
  · rw [ite_eq_right (lt_irrefl _), vertexOf_insertChord_inr_true, iterate_facePerm_faceDegree]

variable (a k) in
/-- Inserting a chord does not change the number of vertices. If there are infinitely many vertices,
then both numbers are `0`. -/
@[simp]
theorem vertexCount_insertChord : (M.insertChord a k).vertexCount = M.vertexCount := by
  have h : (M.insertChord a k).IsSubmapOn {inr true, inr false}ᶜ M inl := by
    rw [insertChord_def]
    exact M.isSubmapOn_insertEdge _ _
  refine (h.vertexCount_eq fun x ↦ ?_).symm
  obtain d | _ | _ := x
  · exact ⟨inl d, by simp, rfl⟩
  · obtain hk | hk := le_total k (M.faceDegree a)
    · exact ⟨_, by simp, (M.vertexOf_insertChord_inr_false hk).symm⟩
    · rw [M.insertChord_eq_of_faceDegree_le hk]
      exact ⟨_, by simp, (M.vertexOf_insertChord_inr_false le_rfl).symm⟩
  · exact ⟨inl a, by simp, (M.vertexOf_insertChord_inr_true a k).symm⟩

variable (a k) in
/-- A map with a chord inserted is connected iff the original map is. -/
@[simp]
theorem isConnected_insertChord_iff : (M.insertChord a k).IsConnected ↔ M.IsConnected := by
  rw [insertChord_def]
  refine ⟨fun hC ↦ ?_, fun hM ↦ hM.insertEdge a _⟩
  obtain ⟨-, h⟩ := (isConnected_iff_forall_invariant _).1 hC
  refine M.isConnected_iff_forall_invariant.2 ⟨⟨a⟩, fun p hσ hα d d' hd ↦ ?_⟩
  -- Extend the invariant set `p` to the new darts, which start at vertices of the face of `a`.
  have hφ (d : D) : p (M.facePerm d) ↔ p d := by rw [facePerm_apply, hσ, hα]
  have hb : Sum.elim p (fun _ ↦ p a)
      (if k < M.faceDegree a then inl (M.facePerm^[k] a) else inr true) ↔ p a := by
    split_ifs
    · simpa only [elim_inl] using iterate_iff hφ k a
    · simp only [elim_inr]
  refine h (Sum.elim p fun _ ↦ p a) ?_ ?_ (inl d) (inl d') hd
  · exact fun x ↦ Iff.of_eq (M.apply_insertEdge_σ (by simpa using hσ) (by simp)
      (by simpa only [elim_inr] using (propext hb).symm) x)
  · rintro (x | _ | _) <;> simp [hα]

section Finite

variable [Finite D] (a k)

/-- For finitely many darts, deleting the chord gives back `M`, with its darts renamed by
`d ↦ inl d`. -/
theorem exists_transport_eq_deleteEdge_insertChord :
    ∃ e : D ≃ ({inr true, (M.insertChord a k).α (inr true)}ᶜ : Set (D ⊕ Bool)),
      (∀ d, (e d : D ⊕ Bool) = inl d) ∧
        M.transport e = (M.insertChord a k).deleteEdge (inr true) := by
  rw [insertChord_def]
  exact M.exists_transport_eq_deleteEdge_insertEdge _ _

/-- For finitely many darts, inserting a chord adds one edge. -/
@[simp]
theorem edgeCount_insertChord : (M.insertChord a k).edgeCount = M.edgeCount + 1 := by
  rw [insertChord_def, edgeCount_insertEdge]

/-- For finitely many darts, inserting a chord does not change the Euler characteristic. -/
@[simp]
theorem eulerChar_insertChord : (M.insertChord a k).eulerChar = M.eulerChar := by
  obtain ⟨e, he, h⟩ := M.exists_transport_eq_deleteEdge_insertChord a k
  rw [← eulerChar_deleteEdge (by simp) ⟨e a, by rw [he, vertexOf_insertChord_inr_true]⟩,
    ← h, eulerChar_transport]

/-- For finitely many darts, inserting a chord adds one face. -/
@[simp]
theorem faceCount_insertChord : (M.insertChord a k).faceCount = M.faceCount + 1 := by
  have h := M.eulerChar_insertChord a k
  rw [eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount,
    eulerChar_eq_vertexCount_sub_edgeCount_add_faceCount, vertexCount_insertChord,
    edgeCount_insertChord] at h
  omega

/-- For finitely many darts, inserting a chord does not change the genus. -/
@[simp]
theorem genus_insertChord : (M.insertChord a k).genus = M.genus := by
  rw [genus_eq_toNat, genus_eq_toNat, eulerChar_insertChord]

/-- For finitely many darts, a map with a chord inserted is planar iff the original map is. -/
@[simp]
theorem isPlanar_insertChord_iff : (M.insertChord a k).IsPlanar ↔ M.IsPlanar := by
  rw [isPlanar_iff, isPlanar_iff, isConnected_insertChord_iff, eulerChar_insertChord]

end Finite

/-- For `k ≤ M.faceDegree a`, the map with the chord is bipartite iff the original map is and `k` is
odd. -/
theorem isBipartite_insertChord_iff (hk : k ≤ M.faceDegree a) :
    (M.insertChord a k).IsBipartite ↔ M.IsBipartite ∧ Odd k := by
  constructor
  · intro hC
    have hM : M.IsBipartite := by
      obtain ⟨c, hc⟩ := (isBipartite_iff_exists_vertex_coloring _).1 hC
      refine M.isBipartite_iff_exists_dart_coloring.2
        ⟨fun d ↦ c ((M.insertChord a k).vertexOf (inl d)), fun d ↦ ?_,
          fun d ↦ by simpa only [insertChord_α_inl] using hc (inl d)⟩
      exact congrArg c ((M.vertexOf_insertChord_inl_eq_iff a k).2 (M.vertexOf_σ d))
    refine ⟨hM, ?_⟩
    have h₁ := hC.even_faceDegree (inr true)
    have h₂ := hM.even_faceDegree a
    rw [faceDegree_insertChord_inr_true] at h₁
    grind
  · rintro ⟨hM, hk'⟩
    have hlt : k < M.faceDegree a := hk.lt_of_ne fun h ↦
      Nat.not_even_iff_odd.2 hk' (h ▸ hM.even_faceDegree a)
    obtain ⟨c, hσ, hα⟩ := M.isBipartite_iff_exists_dart_coloring.1 hM
    have hck : c (M.facePerm^[k] a) = !c a := by
      have h : Semiconj c M.facePerm Bool.not := color_facePerm M hσ hα
      rw [h.iterate_right k a, Bool.involutive_not.iterate_odd hk']
    refine (isBipartite_iff_exists_dart_coloring _).2
      ⟨Sum.elim c fun i ↦ if i then c a else !c a, ?_, ?_⟩
    · rw [insertChord_def, ite_eq_left hlt]
      exact M.apply_insertEdge_σ (by simpa using hσ) (by simp) (by simp [hck])
    · rintro (d | _ | _) <;> simp [hα]

/-- The map, the dart `a` and the parameter `k` of the insertion are determined by the map with the
chord, if `k` is at most the degree of the face of `a`. If this face is infinite, then its degree is
`0`, so `k = 0`. -/
theorem insertChord_inj {M M' : CombinatorialMap D} {a a' : D} {k k' : ℕ}
    (hk : k ≤ M.faceDegree a) (hk' : k' ≤ M'.faceDegree a') :
    M.insertChord a k = M'.insertChord a' k' ↔ M = M' ∧ a = a' ∧ k = k' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl, rfl⟩; rfl⟩
  rw [insertChord_def, insertChord_def, insertEdge_inj inl_ne_inr inl_ne_inr] at h
  obtain ⟨rfl, ha, hb⟩ := h
  obtain rfl := inl_injective ha
  refine ⟨rfl, rfl, ?_⟩
  split_ifs at hb with h₁ h₂ h₂
  · exact (M.iterate_facePerm_eq_iterate_iff h₁ h₂).1 (inl_injective hb)
  · omega

/-- An isomorphism between maps with a chord that preserves the new dart `inr true` is an
isomorphism of the maps without the chord. It carries the dart `a` to the dart `a'`, and the
parameters `k` and `k'` are equal, if they are at most the degrees of the faces. -/
theorem exists_sumCongr_eq_of_insertChord_transport_eq {M : CombinatorialMap D}
    {M' : CombinatorialMap D'} {a : D} {a' : D'} {k k' : ℕ} (hk : k ≤ M.faceDegree a)
    (hk' : k' ≤ M'.faceDegree a') {e : D ⊕ Bool ≃ D' ⊕ Bool} (he : e (inr true) = inr true)
    (h : (M.insertChord a k).transport e = M'.insertChord a' k') :
    ∃ f : D ≃ D', f.sumCongr (Equiv.refl Bool) = e ∧ M.transport f = M' ∧ f a = a' ∧ k = k' := by
  obtain ⟨f, rfl, -⟩ := exists_sumCongr_eq_of_insertEdge_transport_eq inl_ne_inr inl_ne_inr he
    (by rwa [insertChord_def, insertChord_def] at h)
  rw [← insertChord_transport, insertChord_inj (by simpa using hk) hk'] at h
  exact ⟨f, rfl, h⟩

/-- Let `D` be finite. If `inr true` and `inr false` form an edge that separates two different faces
of `N`, and an old dart `inl d` starts at the vertex of `inr true`, then `N` is obtained from a map
on `D` by inserting this edge as a chord. Here `k` is at most the degree of the face of `a`. Without
the condition on `inl d`, `inr true` and `inr false` could be the two ends of a loop at a vertex
without other darts. -/
theorem exists_insertChord_eq [Finite D] {N : CombinatorialMap (D ⊕ Bool)}
    (hα : N.α (inr true) = inr false) (hN : N.faceOf (inr true) ≠ N.faceOf (inr false))
    (hv : ∃ d : D, N.vertexOf (inl d) = N.vertexOf (inr true)) :
    ∃ M a k, k ≤ M.faceDegree a ∧ insertChord M a k = N := by
  obtain ⟨M, a, b, ha, rfl⟩ := exists_insertEdge_eq hα
  have hσr := M.insertEdge_σ_inr_true (b := b) ha
  have hσs := M.insertEdge_σ_inr_false (b := b) ha
  -- The dart after `inr true` in its face is `b`, and the dart after `inr false` is `σ (inr true)`.
  have hr : (M.insertEdge a b).faceOf b = (M.insertEdge a b).faceOf (inr true) := by
    simpa [hσs] using (M.insertEdge a b).faceOf_σ_α (inr true)
  have hs := (M.insertEdge a b).faceOf_σ_α (inr false)
  rw [insertEdge_α_inr, Bool.not_false, hσr] at hs
  obtain a | _ | _ := a
  · obtain b | _ | _ := b
    · have hab : M.faceOf b = M.faceOf a := by
        obtain ⟨e, he, h⟩ :=
          M.exists_transport_eq_deleteEdge_insertEdge (inl a) (inl b)
        have h' : (M.transport e).faceOf (e b) = (M.transport e).faceOf (e a) := by
          rw [h, faceOf_deleteEdge_eq_iff (by simpa using hN), he, he]
          refine Or.inr ⟨Or.inl hr, ?_⟩
          by_cases hab : (inl a : D ⊕ Bool) = inl b
          · exact Or.inl (hab ▸ hr)
          · exact Or.inr (by simpa [hab] using hs)
        simpa using h'
      have hper := M.facePerm.injective.mem_periodicPts a
      obtain ⟨n, hlt, rfl⟩ :=
        (Perm.image_iterate_Iio_minimalPeriod hper).ge (M.faceOf_eq_faceOf_iff.1 hab.symm)
      rw [Set.mem_Iio, ← faceDegree_def] at hlt
      exact ⟨M, a, n, hlt.le, by rw [insertChord_def, ite_eq_left hlt]⟩
    · exact absurd hr.symm hN
    · exact ⟨M, a, M.faceDegree a, le_rfl, by rw [insertChord_def, ite_eq_right (lt_irrefl _)]⟩
  · exact absurd rfl ha
  · by_cases hb : inr true = b
    · subst hb
      -- The rotation exchanges the two new darts, which is excluded by `hv`.
      obtain ⟨d, hd⟩ := hv
      exact absurd ⟨by simpa using hσr, by simpa using hσs⟩
        (not_σ_eq_α_and_σ_α_eq ⟨⟨inl d, by simp⟩, hd⟩)
    · rw [ite_eq_right hb] at hs
      exact absurd hs hN

end InsertChord

/-! ### Insertion of a chord at a root -/

section InsertChordAt

variable [DecidableEq D] [DecidableEq D'] (a : Option D) (k : ℕ)

/-- Insert an edge into the face of a root. For a root `r`, this is the chord `M.insertChord r k`,
which starts at the corner of `r`. For `a = none`, it is a loop at a new vertex, for every `k`. This
is meant for a map without darts. In a map with darts, the loop is a separate component. -/
noncomputable def insertChordAt : CombinatorialMap (D ⊕ Bool) :=
  a.elim (M.insertEdge (inr true) (inr true)) (M.insertChord · k)

/-- At a root `r`, the inserted edge is a chord. -/
@[simp]
theorem insertChordAt_some (r : D) : M.insertChordAt (some r) k = M.insertChord r k := (rfl)

/-- Without a root, the inserted edge is a loop at a new vertex. -/
theorem insertChordAt_none :
    M.insertChordAt none k = M.insertEdge (inr true) (inr true) := (rfl)

/-- The old edges are kept. -/
@[simp]
theorem insertChordAt_α_inl (d : D) : (M.insertChordAt a k).α (inl d) = inl (M.α d) := by
  cases a <;> simp [insertChordAt_none]

/-- The two new darts form an edge. -/
@[simp]
theorem insertChordAt_α_inr (i : Bool) : (M.insertChordAt a k).α (inr i) = inr !i := by
  cases a <;> simp [insertChordAt_none]

/-- Away from the two new darts, the map with the chord at a root, or with the loop, is `M`. -/
theorem isSubmapOn_insertChordAt :
    (M.insertChordAt a k).IsSubmapOn {inr true, inr false}ᶜ M inl := by
  cases a
  · exact M.isSubmapOn_insertEdge _ _
  · rw [insertChordAt_some, insertChord_def]
    exact M.isSubmapOn_insertEdge _ _

/-- For finitely many darts, deleting the edge inserted at a root gives back `M`, with its darts
renamed by `d ↦ inl d`. -/
theorem exists_transport_eq_deleteEdge_insertChordAt [Finite D] :
    ∃ e : D ≃ ({inr true, (M.insertChordAt a k).α (inr true)}ᶜ : Set (D ⊕ Bool)),
      (∀ d, (e d : D ⊕ Bool) = inl d) ∧
        M.transport e = (M.insertChordAt a k).deleteEdge (inr true) := by
  cases a
  · exact M.exists_transport_eq_deleteEdge_insertEdge _ _
  · exact M.exists_transport_eq_deleteEdge_insertChord _ k

/-- Inserting a chord at a root is compatible with renaming the darts. -/
theorem insertChordAt_transport (e : D ≃ D') :
    (M.transport e).insertChordAt (a.map e) k =
      (M.insertChordAt a k).transport (e.sumCongr (Equiv.refl Bool)) := by
  cases a
  · simpa [insertChordAt_none] using M.insertEdge_transport (inr true) (inr true) e
  · simpa using M.insertChord_transport e

/-- Without a root, the rotation exchanges the two new darts, which form a loop at a vertex of their
own. -/
@[simp]
theorem insertChordAt_none_σ_inr (i : Bool) :
    (M.insertChordAt none k).σ (inr i) = inr !i := by
  cases i <;> simp [insertChordAt_none, insertEdge_σ_inr_true, insertEdge_σ_inr_false]

/-- The two new darts lie in different faces. -/
@[simp]
theorem faceOf_insertChordAt_inr_true_ne :
    (M.insertChordAt a k).faceOf (inr true) ≠ (M.insertChordAt a k).faceOf (inr false) := by
  cases a
  · rw [Ne, faceOf_eq_faceOf_iff]
    intro h
    simpa using h.eq_of_left (by simp [IsFixedPt])
  · exact M.faceOf_insertChord_inr_true_ne _ k

/-- The face of `inr true` consists of `inr true` and of the darts of the root face that are not cut
off, or of `inr true` alone if `k` is at least the degree of the root face, in particular if the
root face is infinite, in which case its degree is `0`. Without a root, the face of `inr true` has
degree `1`. -/
@[simp]
theorem faceDegree_insertChordAt_inr_true :
    (M.insertChordAt a k).faceDegree (inr true) = a.elim 0 M.faceDegree - k + 1 := by
  cases a
  · simp [faceDegree_def, minimalPeriod_eq_one_iff_isFixedPt, IsFixedPt]
  · simp

/-- If the root face is finite, then the face of `inr false` consists of `inr false` and of the `k`
darts that are cut off, for `k` at most the degree of the root face. Without a root, `k = 0`. -/
theorem faceDegree_insertChordAt_inr_false (ha : ∀ r ∈ a, M.faceDegree r ≠ 0)
    (hk : k ≤ a.elim 0 M.faceDegree) :
    (M.insertChordAt a k).faceDegree (inr false) = k + 1 := by
  cases a with
  | none =>
    obtain rfl : k = 0 := by simpa using hk
    simp [faceDegree_def, minimalPeriod_eq_one_iff_isFixedPt, IsFixedPt]
  | some r => exact M.faceDegree_insertChord_inr_false (ha r rfl) hk

/-- For finitely many darts, inserting a chord at a root adds one edge. -/
@[simp]
theorem edgeCount_insertChordAt [Finite D] :
    (M.insertChordAt a k).edgeCount = M.edgeCount + 1 := by
  cases a <;> simp [insertChordAt_none]

/-- If there are finitely many vertices, then a chord inserted at a root does not change their
number. Without a root, the loop adds one vertex. -/
@[simp]
theorem vertexCount_insertChordAt [Finite M.Vertex] :
    (M.insertChordAt a k).vertexCount = M.vertexCount + if a.isNone then 1 else 0 := by
  cases a <;> simp [insertChordAt_none, vertexCount_insertEdge]

variable {M a}

/-- Inserting a chord at the root of a connected map gives a connected map, as does the loop
inserted into the map without darts. -/
theorem IsConnectedAt.insertChordAt (hM : M.IsConnectedAt a) :
    (M.insertChordAt a k).IsConnected := by
  rcases a with _ | r
  · have := isConnectedAt_none_iff.1 hM
    refine (isConnectedAt_some_iff (r := inr true)).1 (isConnectedAt_iff.2 fun x ↦ ⟨_, rfl, ?_⟩)
    rcases x with d | _ | _
    · exact isEmptyElim d
    · simpa using (M.insertChordAt none k).componentOf_α (inr true)
    · rfl
  · simpa using isConnectedAt_some_iff.1 hM

/-- For finitely many darts, inserting a chord at the root of a planar map gives a planar map, and
conversely. The loop is planar. -/
theorem isPlanar_insertChordAt_iff [Finite D] (hM : M.IsConnectedAt a) :
    (M.insertChordAt a k).IsPlanar ↔ ∀ r ∈ a, M.IsPlanar := by
  rcases a with _ | r
  · have := isConnectedAt_none_iff.1 hM
    have hE : M.edgeCount = 0 := by simpa using M.two_mul_edgeCount
    simpa using (hM.insertChordAt k).isPlanar_of_edgeCount_le_one (by simp [hE])
  · simp

/-- An isomorphism between maps with a chord inserted at the root that preserves the new dart
`inr true` is an isomorphism of the original maps that preserves the root, and the parameters `k`
and `k'` are equal, if they are at most the degrees of the root faces. -/
theorem exists_sumCongr_eq_of_insertChordAt_transport_eq {M' : CombinatorialMap D'}
    {a' : Option D'} {k k' : ℕ} (hk : k ≤ a.elim 0 M.faceDegree)
    (hk' : k' ≤ a'.elim 0 M'.faceDegree) {e : D ⊕ Bool ≃ D' ⊕ Bool}
    (he : e (inr true) = inr true)
    (h : (M.insertChordAt a k).transport e = M'.insertChordAt a' k') :
    ∃ f : D ≃ D', f.sumCongr (Equiv.refl Bool) = e ∧ M.transport f = M' ∧ a.map f = a' ∧
      k = k' := by
  rcases a with _ | r <;> rcases a' with _ | r' <;>
    simp only [insertChordAt_none, insertChordAt_some] at h
  · obtain ⟨f, hf, hM, -, -⟩ := exists_sumCongr_eq_of_insertEdge_transport_eq
      (by simp) (by simp) he h
    exact ⟨f, hf, hM, rfl, by simp_all⟩
  · rw [insertChord_def] at h
    obtain ⟨f, -, -, ha, -⟩ := exists_sumCongr_eq_of_insertEdge_transport_eq
      (by simp) (by simp) he h
    simp at ha
  · rw [insertChord_def] at h
    obtain ⟨f, -, -, ha, -⟩ := exists_sumCongr_eq_of_insertEdge_transport_eq
      (by simp) (by simp) he h
    simp at ha
  · obtain ⟨f, hf, hM, hr, hk⟩ := exists_sumCongr_eq_of_insertChord_transport_eq hk hk' he h
    exact ⟨f, hf, hM, by simp [hr], hk⟩

/-- Let `X` be a connected map on `D ⊕ Bool`, with `D` finite. If `inr true` and `inr false` form an
edge that lies between two different faces, then this edge is a chord inserted at the root of a
connected map, or a loop inserted into the map without darts. -/
theorem IsConnected.exists_insertChordAt_eq [Finite D] {X : CombinatorialMap (D ⊕ Bool)}
    (hX : X.IsConnected) (hα : X.α (inr true) = inr false)
    (hf : X.faceOf (inr true) ≠ X.faceOf (inr false)) :
    ∃ (M : CombinatorialMap D) (a : Option D) (k : ℕ), M.IsConnectedAt a ∧
      k ≤ a.elim 0 M.faceDegree ∧ M.insertChordAt a k = X := by
  rcases isEmpty_or_nonempty D with hD | ⟨⟨d⟩⟩
  · obtain ⟨M, u, v, hu, rfl⟩ := exists_insertEdge_eq hα
    obtain rfl : u = inr true := by
      rcases u with d | _ | _
      exacts [isEmptyElim d, absurd rfl hu, rfl]
    refine ⟨M, none, 0, isConnectedAt_none_iff.2 hD, le_rfl, ?_⟩
    rcases v with d | _ | _
    · exact isEmptyElim d
    · have h := faceOf_α_of_σ_eq (M.insertEdge (inr true) (inr false)) (d := inr true)
        (by simp [insertEdge_σ_inr_true])
      exact absurd (by simpa using h.symm) hf
    · rfl
  · have : Nonempty ({inr true, X.α (inr true)}ᶜ : Set (D ⊕ Bool)) := ⟨⟨inl d, by simp [hα]⟩⟩
    obtain ⟨⟨x, hx⟩, hv⟩ := hX.exists_vertexOf_eq_of_faceOf_ne (r := inr true) (by rwa [hα])
    obtain ⟨y, rfl⟩ : ∃ y, x = inl y := by
      rcases x with y | _ | _
      exacts [⟨y, rfl⟩, by simp [hα] at hx, by simp at hx]
    obtain ⟨M, r, k, hk, rfl⟩ := exists_insertChord_eq hα hf ⟨y, hv⟩
    exact ⟨M, some r, k, isConnectedAt_some_iff.2 ((M.isConnected_insertChord_iff r k).1 hX), hk,
      rfl⟩

end InsertChordAt

end CombinatorialMap

end TauCeti
