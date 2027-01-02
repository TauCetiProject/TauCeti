/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.JoinEdge
public import TauCeti.Combinatorics.CombinatorialMap.Rooted.OfMap

/-!
# Deleting and inserting the root edge of a rooted map

There are two ways to add a root edge to finite rooted maps.

* Two rooted maps `b` and `c` are joined by a bridge, from the root corner of `b` to the root corner
  of `c` (`TauCeti.RootedMap.joinRootEdge`).
* An edge is inserted into the root face of a rooted map `b`, from the root corner to the corner
  that is `k` steps further along the root face, for `k` between `0` and the degree of this face
  (`TauCeti.RootedMap.insertRootEdge`).

This file proves that every planar rooted map with an edge is obtained in exactly one of these ways,
from planar rooted maps and for exactly one choice of `b`, `c` or of `b`, `k`. The first case
occurs if the two sides of the root edge lie in one face, and the second case if they lie in two
different faces. The vertex map is allowed for `b` and `c`. For example, joining two vertex maps
gives the single edge, and inserting an edge into the vertex map gives the loop.

Both operations are defined on representatives. They can be computed on any map that represents the
rooted map, as `TauCeti.CombinatorialMap.joinEdge` and `TauCeti.CombinatorialMap.insertChordAt`.

## Main definitions

* `TauCeti.RootedMap.joinRootEdge`: join two rooted maps by a root edge.
* `TauCeti.RootedMap.insertRootEdge`: insert a root edge into the root face of a rooted map.
* `TauCeti.RootedMap.rootEdgeEquiv`: the decomposition of the planar rooted maps with an edge.

## Main statements

* `TauCeti.RootedMap.joinRootEdge_ofMap`, `TauCeti.RootedMap.insertRootEdge_ofMap`: the two
  operations on representatives.
* `TauCeti.RootedMap.rootFaceDegree_joinRootEdge`,
  `TauCeti.RootedMap.rootFaceDegree_insertRootEdge`: the degree of the root face after the
  operations.
* `TauCeti.RootedMap.joinRootEdge_inj`, `TauCeti.RootedMap.insertRootEdge_inj`,
  `TauCeti.RootedMap.joinRootEdge_ne_insertRootEdge`: the result determines the operation and the
  rooted maps.
* `TauCeti.RootedMap.IsPlanar.exists_joinRootEdge_eq_or_exists_insertRootEdge_eq`: every planar
  rooted map with an edge is the result of one of the operations.
* `TauCeti.RootedMap.edgeCount_eq_one_iff`: the rooted maps with one edge.

## References

* W. T. Tutte, *Combinatorial oriented maps*, Canad. J. Math. 31 (1979), 986-1004, §4 (deletion of
  an edge).
* G. Miermont, *Aspects of random maps*, Saint-Flour lecture notes, draft of 9 October 2014, §2.1
  (the decomposition of rooted planar maps at the root edge).
-/

open Equiv Function Sum

public section

namespace TauCeti

namespace RootedMap

open CombinatorialMap

variable {D E : Type*} [Finite D] [Finite E] [DecidableEq D] [DecidableEq E]
  {M : CombinatorialMap D} {N : CombinatorialMap E} {a : Option D} {a' : Option E}

/-! ### Joining two rooted maps by a root edge -/

/-- Join two finite rooted maps by a new root edge, which is a bridge. The root is the dart of this
edge at the root corner of `b`, and the opposite dart is at the root corner of `c`. For the vertex
map, the edge is attached to its vertex. -/
noncomputable def joinRootEdge (b c : RootedMap) : RootedMap :=
  ofMap (b.toMap.joinEdge c.toMap b.root c.root) (some (inr true))
    (isConnectedAt_some_iff.2 (b.isConnectedAt_toMap.joinEdge c.isConnectedAt_toMap))

/-- The join can be computed on any two maps that represent the rooted maps. -/
theorem joinRootEdge_ofMap (hM : M.IsConnectedAt a) (hN : N.IsConnectedAt a') :
    joinRootEdge (ofMap M a hM) (ofMap N a' hN) =
      ofMap (M.joinEdge N a a') (some (inr true)) (isConnectedAt_some_iff.2 (hM.joinEdge hN)) := by
  obtain ⟨e, he, hea⟩ := (ofMap_eq_ofMap_iff _ _).1 (ofMap M a hM).ofMap_toMap
  obtain ⟨f, hf, hfb⟩ := (ofMap_eq_ofMap_iff _ _).1 (ofMap N a' hN).ofMap_toMap
  refine (ofMap_eq_ofMap_iff _ _).2 ⟨(e.sumCongr f).sumCongr (Equiv.refl Bool), ?_, by simp⟩
  rw [← joinEdge_transport, he, hea, hf, hfb]

/-- The join has the edges of both maps and the new edge. -/
@[simp]
theorem edgeCount_joinRootEdge (b c : RootedMap) :
    (joinRootEdge b c).edgeCount = b.edgeCount + c.edgeCount + 1 := by
  obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
  obtain ⟨n, N, s, hN, rfl⟩ := c.exists_ofMap_eq
  simp [joinRootEdge_ofMap]

/-- The join has the vertices of both maps. -/
@[simp]
theorem vertexCount_joinRootEdge (b c : RootedMap) :
    (joinRootEdge b c).vertexCount = b.vertexCount + c.vertexCount := by
  obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
  obtain ⟨n, N, s, hN, rfl⟩ := c.exists_ofMap_eq
  simp [joinRootEdge_ofMap]

/-- The join has an edge, so that it is not the vertex map. -/
@[simp]
theorem joinRootEdge_ne_vertexMap (b c : RootedMap) : joinRootEdge b c ≠ vertexMap :=
  edgeCount_eq_zero_iff.not.1 (by simp)

/-- The root face of the join goes around both root faces and along both sides of the new edge. -/
@[simp]
theorem rootFaceDegree_joinRootEdge (b c : RootedMap) :
    (joinRootEdge b c).rootFaceDegree = b.rootFaceDegree + c.rootFaceDegree + 2 := by
  obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
  obtain ⟨n, N, s, hN, rfl⟩ := c.exists_ofMap_eq
  simp [joinRootEdge_ofMap]

/-- The join is planar iff both maps are planar. -/
@[simp]
theorem isPlanar_joinRootEdge_iff {b c : RootedMap} :
    (joinRootEdge b c).IsPlanar ↔ b.IsPlanar ∧ c.IsPlanar := by
  obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
  obtain ⟨n, N, s, hN, rfl⟩ := c.exists_ofMap_eq
  simp [joinRootEdge_ofMap, isPlanar_joinEdge_iff hM hN]

/-- The join determines both rooted maps. -/
@[simp]
theorem joinRootEdge_inj {b c b' c' : RootedMap} :
    joinRootEdge b c = joinRootEdge b' c' ↔ b = b' ∧ c = c' := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
  obtain ⟨n, N, s, hN, rfl⟩ := c.exists_ofMap_eq
  obtain ⟨m', M', r', hM', rfl⟩ := b'.exists_ofMap_eq
  obtain ⟨n', N', s', hN', rfl⟩ := c'.exists_ofMap_eq
  rw [joinRootEdge_ofMap, joinRootEdge_ofMap, ofMap_eq_ofMap_iff] at h
  obtain ⟨e, he, hr⟩ := h
  obtain ⟨f, g, -, hfr, hgs, hf, hg⟩ :=
    exists_sumCongr_eq_of_joinEdge_transport_eq hM hN (by simpa using hr) he
  exact ⟨(ofMap_eq_ofMap_iff _ _).2 ⟨f, hf, hfr⟩, (ofMap_eq_ofMap_iff _ _).2 ⟨g, hg, hgs⟩⟩

/-! ### Inserting a root edge into the root face -/

/-- Insert a new root edge into the root face of a finite rooted map. For `k ≤ b.rootFaceDegree`,
the edge starts at the root corner and ends at the corner that is `k` steps further along the root
face. Larger values of `k` give the same map as `k = b.rootFaceDegree`. For the vertex map, the edge
is a loop, for every `k`. -/
noncomputable def insertRootEdge (b : RootedMap) (k : ℕ) : RootedMap :=
  ofMap (b.toMap.insertChordAt b.root k) (some (inr true))
    (isConnectedAt_some_iff.2 (b.isConnectedAt_toMap.insertChordAt k))

/-- The insertion can be computed on any map that represents the rooted map. -/
theorem insertRootEdge_ofMap (hM : M.IsConnectedAt a) (k : ℕ) :
    insertRootEdge (ofMap M a hM) k =
      ofMap (M.insertChordAt a k) (some (inr true))
        (isConnectedAt_some_iff.2 (hM.insertChordAt k)) := by
  obtain ⟨e, he, hea⟩ := (ofMap_eq_ofMap_iff _ _).1 (ofMap M a hM).ofMap_toMap
  refine (ofMap_eq_ofMap_iff _ _).2 ⟨e.sumCongr (Equiv.refl Bool), ?_, by simp⟩
  rw [← insertChordAt_transport, he, hea]

/-- Values of `k` beyond the degree of the root face give the same rooted map as the degree. -/
theorem insertRootEdge_eq_of_rootFaceDegree_le {b : RootedMap} {k : ℕ} (hk : b.rootFaceDegree ≤ k) :
    insertRootEdge b k = insertRootEdge b b.rootFaceDegree := by
  obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
  rw [insertRootEdge_ofMap, insertRootEdge_ofMap, ofMap_eq_ofMap_iff]
  refine ⟨Equiv.refl _, ?_, rfl⟩
  rw [transport_refl]
  rcases r with _ | r
  · simp [insertChordAt_none]
  · simpa using M.insertChord_eq_of_faceDegree_le (by simpa using hk)

/-- The insertion adds one edge. -/
@[simp]
theorem edgeCount_insertRootEdge (b : RootedMap) (k : ℕ) :
    (insertRootEdge b k).edgeCount = b.edgeCount + 1 := by
  obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
  simp [insertRootEdge_ofMap]

/-- The insertion does not change the number of vertices. -/
@[simp]
theorem vertexCount_insertRootEdge (b : RootedMap) (k : ℕ) :
    (insertRootEdge b k).vertexCount = b.vertexCount := by
  obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
  simp [insertRootEdge_ofMap]

/-- The result of the insertion has an edge, so that it is not the vertex map. -/
@[simp]
theorem insertRootEdge_ne_vertexMap (b : RootedMap) (k : ℕ) :
    insertRootEdge b k ≠ vertexMap :=
  edgeCount_eq_zero_iff.not.1 (by simp)

/-- For `k ≤ b.rootFaceDegree`, the new edge cuts `k` sides off the root face and adds one. For
larger `k`, the root face only consists of one side of the new edge. -/
@[simp]
theorem rootFaceDegree_insertRootEdge (b : RootedMap) (k : ℕ) :
    (insertRootEdge b k).rootFaceDegree = b.rootFaceDegree - k + 1 := by
  obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
  simp [insertRootEdge_ofMap]

/-- The insertion preserves and reflects planarity. -/
@[simp]
theorem isPlanar_insertRootEdge_iff {b : RootedMap} {k : ℕ} :
    (insertRootEdge b k).IsPlanar ↔ b.IsPlanar := by
  obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
  simp [insertRootEdge_ofMap, isPlanar_insertChordAt_iff k hM]

/-- If `k` is at most the degree of the root face, then the insertion determines the rooted map and
`k`. -/
theorem insertRootEdge_inj {b c : RootedMap} {k l : ℕ} (hk : k ≤ b.rootFaceDegree)
    (hl : l ≤ c.rootFaceDegree) : insertRootEdge b k = insertRootEdge c l ↔ b = c ∧ k = l := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
  obtain ⟨n, N, s, hN, rfl⟩ := c.exists_ofMap_eq
  rw [insertRootEdge_ofMap, insertRootEdge_ofMap, ofMap_eq_ofMap_iff] at h
  obtain ⟨e, he, hr⟩ := h
  obtain ⟨f, -, hf, hfr, hkl⟩ := exists_sumCongr_eq_of_insertChordAt_transport_eq
    (by simpa using hk) (by simpa using hl) (by simpa using hr) he
  exact ⟨(ofMap_eq_ofMap_iff _ _).2 ⟨f, hf, hfr⟩, hkl⟩

/-! ### The decomposition -/

/-- Both sides of the root edge of a join lie in one face, and the sides of an inserted edge lie in
different faces, so that the two operations never give the same rooted map. -/
@[simp]
theorem joinRootEdge_ne_insertRootEdge (b c b' : RootedMap) (k : ℕ) :
    joinRootEdge b c ≠ insertRootEdge b' k := by
  obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
  obtain ⟨n, N, s, hN, rfl⟩ := c.exists_ofMap_eq
  obtain ⟨m', M', r', hM', rfl⟩ := b'.exists_ofMap_eq
  rw [joinRootEdge_ofMap, insertRootEdge_ofMap, Ne, ofMap_eq_ofMap_iff]
  rintro ⟨e, he, hr⟩
  have hr : e (inr true) = inr true := by simpa using hr
  have hs : e (inr false) = inr false := by
    have h : ((M.joinEdge N r s).transport e).α (e (inr true)) = e (inr false) := by simp
    simpa [he, hr] using h.symm
  have h :
      (M'.insertChordAt r' k).faceOf (inr false) = (M'.insertChordAt r' k).faceOf (inr true) := by
    rw [← he, faceOf_transport_eq_iff, ← hr, ← hs]
    simp
  exact M'.faceOf_insertChordAt_inr_true_ne r' k h.symm

/-- The insertion of a root edge is never a join by a root edge. -/
@[simp]
theorem insertRootEdge_ne_joinRootEdge (b b' c' : RootedMap) (k : ℕ) :
    insertRootEdge b k ≠ joinRootEdge b' c' :=
  (joinRootEdge_ne_insertRootEdge b' c' b k).symm

/-- **Deleting the root edge.** A planar rooted map with an edge is the join of two rooted maps by
the root edge, or the insertion of the root edge into the root face of a rooted map `c`, with
`k ≤ c.rootFaceDegree`. These rooted maps are planar by
`TauCeti.RootedMap.isPlanar_joinRootEdge_iff` and `TauCeti.RootedMap.isPlanar_insertRootEdge_iff`.
-/
theorem IsPlanar.exists_joinRootEdge_eq_or_exists_insertRootEdge_eq {b : RootedMap}
    (hb : b.IsPlanar) (h : b ≠ vertexMap) :
    (∃ c d, joinRootEdge c d = b) ∨ ∃ c, ∃ k ≤ c.rootFaceDegree, insertRootEdge c k = b := by
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (edgeCount_eq_zero_iff.not.2 h)
  obtain ⟨X, hX, hα, rfl⟩ := exists_ofMap_inr_true_eq hn
  have hXp : X.IsPlanar := by simpa using hb
  by_cases hf : X.faceOf (inr true) = X.faceOf (inr false)
  · obtain ⟨p, _, M, N, r, s, hM, hN, rfl⟩ := hXp.exists_joinEdge_transport_eq hα hf
    refine .inl ⟨ofMap M r hM, ofMap N s hN, ?_⟩
    rw [joinRootEdge_ofMap, ofMap_eq_ofMap_iff]
    exact ⟨_, rfl, by simp⟩
  · obtain ⟨M, r, k, hM, hk, rfl⟩ := hXp.isConnected.exists_insertChordAt_eq hα hf
    exact .inr ⟨ofMap M r hM, k, by simpa using hk, insertRootEdge_ofMap hM k⟩

/-- The rooted maps with one edge are the join of two vertex maps, which is the single edge, and the
insertion of a root edge into the vertex map, which is the loop. -/
theorem edgeCount_eq_one_iff {b : RootedMap} : b.edgeCount = 1 ↔
    b = joinRootEdge vertexMap vertexMap ∨ b = insertRootEdge vertexMap 0 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  have hb : b.IsPlanar := by
    obtain ⟨m, M, r, hM, rfl⟩ := b.exists_ofMap_eq
    refine (isPlanar_ofMap_iff hM).2 ?_
    rintro r rfl
    exact (isConnectedAt_some_iff.1 hM).isPlanar_of_edgeCount_le_one (by simpa using h.le)
  obtain ⟨c, d, rfl⟩ | ⟨c, k, hk, rfl⟩ :=
    hb.exists_joinRootEdge_eq_or_exists_insertRootEdge_eq (by rintro rfl; simp at h)
  · have h' : c = vertexMap ∧ d = vertexMap := by simpa using h
    exact .inl (by rw [h'.1, h'.2])
  · obtain rfl : c = vertexMap := by simpa using h
    obtain rfl : k = 0 := by simpa using hk
    exact .inr rfl

/-- **The decomposition of planar rooted maps at the root edge.** The planar rooted maps with at
least one edge correspond to the pairs of planar rooted maps, joined by the root edge, and to the
planar rooted maps `b` with a number `k` between `0` and `b.rootFaceDegree`, the number of steps
along the root face from the start of an inserted root edge to its end. The values `0` and
`b.rootFaceDegree` both belong to the root corner, at the start and at the end of the walk around
the root face; they give different maps, unless `b` is the vertex map, for which `k = 0` is the only
value. -/
noncomputable def rootEdgeEquiv :
    ({b : RootedMap // b.IsPlanar} × {b : RootedMap // b.IsPlanar}) ⊕
      (Σ b : {b : RootedMap // b.IsPlanar}, Fin (b.val.rootFaceDegree + 1)) ≃
        {b : RootedMap // b.IsPlanar ∧ b ≠ vertexMap} :=
  .ofBijective
    (Sum.elim
      (fun x ↦ ⟨joinRootEdge x.1 x.2, isPlanar_joinRootEdge_iff.2 ⟨x.1.property, x.2.property⟩,
        joinRootEdge_ne_vertexMap _ _⟩)
      fun x ↦ ⟨insertRootEdge x.1 x.2, isPlanar_insertRootEdge_iff.2 x.1.property,
        insertRootEdge_ne_vertexMap _ _⟩) <| by
    constructor
    · refine Injective.sumElim ?_ ?_ fun x y h ↦
        joinRootEdge_ne_insertRootEdge _ _ _ _ (congrArg Subtype.val h)
      · intro x y h
        obtain ⟨hb, hc⟩ := joinRootEdge_inj.1 (congrArg Subtype.val h)
        exact Prod.ext (Subtype.ext hb) (Subtype.ext hc)
      · rintro ⟨⟨b, hb⟩, k⟩ ⟨⟨b', hb'⟩, k'⟩ h
        obtain ⟨rfl, hk⟩ := (insertRootEdge_inj k.is_le k'.is_le).1 (congrArg Subtype.val h)
        rw [Fin.ext hk]
    · rintro ⟨b, hb, h⟩
      obtain ⟨c, d, rfl⟩ | ⟨c, k, hk, rfl⟩ :=
        hb.exists_joinRootEdge_eq_or_exists_insertRootEdge_eq h
      · have hcd := isPlanar_joinRootEdge_iff.1 hb
        exact ⟨.inl ⟨⟨c, hcd.1⟩, ⟨d, hcd.2⟩⟩, rfl⟩
      · exact ⟨.inr ⟨⟨c, isPlanar_insertRootEdge_iff.1 hb⟩, ⟨k, Nat.lt_succ_of_le hk⟩⟩, rfl⟩

/-- A pair of planar rooted maps corresponds to its join. -/
@[simp]
theorem coe_rootEdgeEquiv_inl (x : {b : RootedMap // b.IsPlanar} × {b : RootedMap // b.IsPlanar}) :
    (rootEdgeEquiv (.inl x) : RootedMap) = joinRootEdge x.1 x.2 := (rfl)

/-- A planar rooted map `b` with a number `k` of steps along its root face, between `0` and
`b.rootFaceDegree`, corresponds to the insertion of a root edge that ends after `k` steps. -/
@[simp]
theorem coe_rootEdgeEquiv_inr
    (x : Σ b : {b : RootedMap // b.IsPlanar}, Fin (b.val.rootFaceDegree + 1)) :
    (rootEdgeEquiv (.inr x) : RootedMap) = insertRootEdge x.1 x.2 := (rfl)

/-- The decomposition of a join consists of the two maps. -/
@[simp]
theorem rootEdgeEquiv_symm_joinRootEdge {b c : RootedMap}
    (h : (joinRootEdge b c).IsPlanar ∧ joinRootEdge b c ≠ vertexMap) :
    rootEdgeEquiv.symm ⟨joinRootEdge b c, h⟩ =
      .inl (⟨b, (isPlanar_joinRootEdge_iff.1 h.1).1⟩,
        ⟨c, (isPlanar_joinRootEdge_iff.1 h.1).2⟩) := by
  rw [symm_apply_eq]
  exact Subtype.ext (by simp)

/-- The decomposition of an insertion consists of the map and of the number `k` of steps along the
root face after which the new edge ends, if `k` is at most the degree of the root face. -/
@[simp]
theorem rootEdgeEquiv_symm_insertRootEdge {b : RootedMap} {k : ℕ} (hk : k ≤ b.rootFaceDegree)
    (h : (insertRootEdge b k).IsPlanar ∧ insertRootEdge b k ≠ vertexMap) :
    rootEdgeEquiv.symm ⟨insertRootEdge b k, h⟩ =
      .inr ⟨⟨b, isPlanar_insertRootEdge_iff.1 h.1⟩, ⟨k, Nat.lt_succ_of_le hk⟩⟩ := by
  rw [symm_apply_eq]
  exact Subtype.ext (by simp)

end RootedMap

end TauCeti
