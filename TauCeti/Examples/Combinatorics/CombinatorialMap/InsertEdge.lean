/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.Rooted.InsertEdge
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SmallMaps

/-!
# Examples of the insertion of an edge

* Inserting an edge into the map without darts gives the loop or the single edge.
* A chord across the face of the single edge, which has degree `2`, cuts off `0`, `1` or `2` darts.
  If it cuts off one dart, then the result is the digon, with two faces of degree `2`. In the two
  other cases the chord is a loop, with nothing on one of its sides.
* The digon is bipartite, and the single edge with a loop is not.
* A disjoint loop lies between two different faces, but it is not a chord. A dart of the original
  map at the vertex of the inserted edge is needed for it to be a chord.
* Every rooted bipartite map with finitely many darts whose root edge lies between two different
  faces, with a dart outside the root edge at the root vertex, comes from a rooted bipartite map by
  a chord that cuts off an odd number of darts. The maps need not be connected.
-/

public section

namespace TauCeti.Examples.CombinatorialMap

open Equiv Sum TauCeti.CombinatorialMap TauCeti.Examples.SmallMaps

/-! ### The map without darts -/

-- Both ends at one new vertex: the loop.
example (M : CombinatorialMap (Fin 0)) :
    ∃ e, (M.insertEdge (inr true) (inr true)).transport e = loop := by
  let e := (emptySum (Fin 0) Bool).trans finTwoEquiv.symm
  refine ⟨e, CombinatorialMap.ext (Equiv.ext fun d ↦ ?_) (Equiv.ext fun d ↦ ?_)⟩ <;>
    obtain ⟨⟨_, ⟨⟩⟩ | _ | _, rfl⟩ := e.surjective d <;>
    simp [e, finTwoEquiv, insertEdge_σ, loop_σ, loop_α]

-- The two ends at two new vertices: the single edge.
example (M : CombinatorialMap (Fin 0)) :
    ∃ e, (M.insertEdge (inr true) (inr false)).transport e = singleEdge := by
  let e := (emptySum (Fin 0) Bool).trans finTwoEquiv.symm
  refine ⟨e, CombinatorialMap.ext (Equiv.ext fun d ↦ ?_) (Equiv.ext fun d ↦ ?_)⟩ <;>
    obtain ⟨⟨_, ⟨⟩⟩ | _ | _, rfl⟩ := e.surjective d <;>
    simp [e, finTwoEquiv, insertEdge_σ, singleEdge, ofFinTwo]

/-! ### The chords of the single edge -/

/-- One step along the face separates the ends of the chord: the digon. The new dart `inr true`
becomes the dart `2`. -/
theorem exists_transport_insertChord_singleEdge_eq_digon :
    ∃ e, (singleEdge.insertChord 0 1).transport e = digon ∧ e (inr true) = 2 := by
  have h : singleEdge.insertChord 0 1 = singleEdge.insertEdge (inl 0) (inl 1) := by
    simp [insertChord_def, faceDegree_singleEdge, facePerm_singleEdge]
  let e : Fin 2 ⊕ Bool ≃ Fin 4 :=
    ((Equiv.refl _).sumCongr (boolNot.trans finTwoEquiv.symm)).trans finSumFinEquiv
  refine ⟨e, h ▸ CombinatorialMap.ext (Equiv.ext fun d ↦ ?_) (Equiv.ext fun d ↦ ?_), by decide⟩ <;>
    obtain ⟨d, rfl⟩ := e.surjective d
  · rw [transport_σ, insertEdge_σ]
    revert d
    decide
  · rw [transport_α]
    obtain d | d := d <;> simp only [permCongr_apply, symm_apply_apply, insertEdge_α_inl,
      insertEdge_α_inr] <;> revert d <;> decide

-- Its two faces have degree `2`.
example : (singleEdge.insertChord 0 1).faceDegree (inr false) = 2 ∧
    (singleEdge.insertChord 0 1).faceDegree (inr true) = 2 := by
  rw [faceDegree_insertChord_inr_false, faceDegree_insertChord_inr_true] <;>
    simp [faceDegree_singleEdge]

-- The two ends at the same corner: a loop, with nothing on one side and the edge on the other.
example : (singleEdge.insertChord 0 0).faceDegree (inr false) = 1 ∧
    (singleEdge.insertChord 0 0).faceDegree (inr true) = 3 := by
  rw [faceDegree_insertChord_inr_false, faceDegree_insertChord_inr_true] <;>
    simp [faceDegree_singleEdge]

-- After a full turn the two sides are exchanged.
example : (singleEdge.insertChord 0 2).faceDegree (inr false) = 3 ∧
    (singleEdge.insertChord 0 2).faceDegree (inr true) = 1 := by
  rw [faceDegree_insertChord_inr_false, faceDegree_insertChord_inr_true] <;>
    simp [faceDegree_singleEdge]

example : (singleEdge.insertChord 0 1).IsPlanar ∧ (singleEdge.insertChord 0 0).IsPlanar := by
  simp [isPlanar_singleEdge]

-- Among the three chords, only the one that cuts off one dart gives a bipartite map.
example {k : ℕ} (hk : k ≤ 2) : (singleEdge.insertChord 0 k).IsBipartite ↔ k = 1 := by
  have h : singleEdge.IsBipartite :=
    singleEdge.isBipartite_iff_exists_dart_coloring.2
      ⟨![false, true], fun d ↦ rfl, by decide⟩
  rw [isBipartite_insertChord_iff _ (by rwa [faceDegree_singleEdge])]
  simp only [h, true_and]
  grind

/-! ### A disjoint loop -/

-- The two sides of the loop are different faces, but `inr true` is not at the vertex of a dart of
-- the single edge, as it is for a chord.
example : (singleEdge.insertEdge (inr true) (inr true)).faceOf (inr true) ≠
      (singleEdge.insertEdge (inr true) (inr true)).faceOf (inr false) ∧
    ∀ M a k, insertChord M a k ≠ singleEdge.insertEdge (inr true) (inr true) := by
  constructor
  · rw [Ne, faceOf_eq_faceOf_iff]
    intro h
    simpa using h.eq_of_left (by
      simp [Function.IsFixedPt, insertEdge_σ_inr_false])
  · intro M a k h
    rw [insertChord_def, insertEdge_inj inl_ne_inr (by simp)] at h
    exact inl_ne_inr h.2.1

/-! ### Rooted bipartite maps -/

-- A property that is kept only by the chords that cut off an odd number of darts, for maps with
-- finitely many darts that need not be connected.
example {D : Type*} [DecidableEq D] [Finite D] (r : D)
    (c : RootedClass (fun N : CombinatorialMap (D ⊕ Bool) ↦ N.IsBipartite ∧
      N.faceOf (inr true) ≠ N.faceOf (N.α (inr true)) ∧
        ∃ d : ({inr true, N.α (inr true)}ᶜ : Set (D ⊕ Bool)),
          N.vertexOf d = N.vertexOf (inr true)) (inr true)) :
    ∃ (c' : RootedClass (fun M : CombinatorialMap D ↦ M.IsBipartite) r) (k : ℕ)
      (hk : k ≤ c'.rootFaceDegree) (hodd : Odd k),
      c'.insertChord k hk (fun M hM hk ↦ ⟨(M.isBipartite_insertChord_iff hk).2 ⟨hM, hodd⟩, by simp,
        ⟨inl r, by simp⟩, by simp⟩) = c :=
  RootedClass.exists_insertChord_eq (K := Odd)
    (fun k hodd M hM hk ↦ ⟨(M.isBipartite_insertChord_iff hk).2 ⟨hM, hodd⟩, by simp,
      ⟨inl r, by simp⟩, by simp⟩)
    (fun _ hN ↦ hN.2)
    (fun M k τ _ hk h ↦ (M.isBipartite_insertChord_iff hk).1 (by simpa using h.1)) c

end TauCeti.Examples.CombinatorialMap
