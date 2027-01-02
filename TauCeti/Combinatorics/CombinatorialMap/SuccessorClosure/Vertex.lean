/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.EulerCharacteristic
public import TauCeti.Combinatorics.CombinatorialMap.Graph
public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Closure
import TauCeti.Combinatorics.CombinatorialMap.Connectivity
import TauCeti.Dynamics.Ergodic.InducedMap.Perm

/-!
# The vertices of the closure of labelled corners

Let `T` be a combinatorial map on finitely many darts, with integer labels `ℓ` on the darts, and let
`A` be a set of active darts that is stable under the rotation of `T`. The closed map
`TauCeti.CombinatorialMap.closureMap` joins every active corner to its successor, or to an extra
vertex when it has none. This file describes the vertices of the closed map. They are

* the vertices of `T` that have active corners: such a vertex carries the departing ends `(d, true)`
  of its corners `d`, and the arriving ends `(i, false)` of the corners `i` whose successor is one
  of its corners;
* one extra vertex for each face of `T` that has active corners: it carries the ends `(i, false)` of
  the active corners `i` of this face without successor.

When `T` is a tree, it has one face, and the extra vertex is the pointed vertex `v*` of the
constructions of Cori–Vauquelin–Schaeffer and Bouttier–Di Francesco–Guitter. No condition on the
labels is needed. The descriptions of the extra vertices and of the vertices of arriving ends do not
need the stability of `A` either.

## Main definitions

* `TauCeti.CombinatorialMap.closureVertexEquiv`: the vertices of the closed map are the vertices and
  the faces of `T` that have active corners.

## Main statements

* `TauCeti.CombinatorialMap.nextVisit_closureRotation_false_of_closureSucc_eq_some`,
  `TauCeti.CombinatorialMap.nextVisit_closureRotation_true_of_mem`: the next departing end around
  the vertex of a dart of the closed map.
* `TauCeti.CombinatorialMap.vertexOf_closureMap_true_eq_iff`,
  `TauCeti.CombinatorialMap.vertexOf_closureMap_false_of_closureSucc_eq_some`,
  `TauCeti.CombinatorialMap.vertexOf_closureMap_false_eq_iff_of_closureSucc_eq_none`,
  `TauCeti.CombinatorialMap.vertexOf_closureMap_true_ne_false_of_closureSucc_eq_none`: when two
  darts of the closed map start at the same vertex.
* `TauCeti.CombinatorialMap.vertexCount_closureMap`: the number of vertices of the closed map.
* `TauCeti.CombinatorialMap.exists_reachable_closureMap_false`: the chain of successors of a corner
  joins its vertex to the extra vertex of its face.
* `TauCeti.CombinatorialMap.isConnected_closureMap_iff`: when all corners are active, the closed map
  is connected iff `T` is.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), 155–211, §5.4.2; pp. 31–33 of arXiv:1101.4856v2.
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} {T : CombinatorialMap D} {ℓ : D → ℤ} {A : Set D}

/-! ### Invariants of the closure rotation -/

/-- The face of `T` in which a dart of the closure sits at an extra vertex, and `none` for a dart
that sits at a corner. -/
private noncomputable def extraFace (T : CombinatorialMap D) (ℓ : D → ℤ) (A : Set D)
    (x : A × Bool) : Option T.Face :=
  (T.closureCorner ℓ A x).elim (some (T.faceOf x.1)) fun _ ↦ none

private theorem extraFace_true (d : A) : extraFace T ℓ A (d, true) = none := by
  simp [extraFace]

private theorem extraFace_false {d : A} (hd : T.closureSucc ℓ A d = none) :
    extraFace T ℓ A (d, false) = some (T.faceOf d) := by
  simp [extraFace, hd]

/-- The closure rotation turns around each extra vertex. -/
private theorem extraFace_closureRotation (x : A × Bool) :
    extraFace T ℓ A (T.closureRotation ℓ A x) = extraFace T ℓ A x := by
  obtain ⟨d, _ | _⟩ := x
  · cases hs : T.closureSucc ℓ A d with
    | some j => simp [extraFace, hs]
    | none =>
      rw [closureRotation_false_of_closureSucc_eq_none T ℓ A hs, extraFace_false hs,
        extraFace_false (mapsTo_inducedMap _ {x | x ∈ A ∧ T.closureSucc ℓ A x = none}
          ⟨d.property, hs⟩).2]
      exact congrArg _ (apply_inducedMap_of_comp_eq T.faceOf_facePerm_symm _ _)
  · by_cases hσ : T.σ d ∈ A
    · simp [extraFace, T.closureCorner_closureRotation_true_of_mem ℓ A hσ]
    · rw [closureRotation_true_of_notMem T ℓ A hσ]

/-- The closure rotation turns around each vertex of `T`. -/
private theorem map_vertexOf_closureCorner_closureRotation (hA : ∀ d ∈ A, T.σ d ∈ A)
    (x : A × Bool) : (T.closureCorner ℓ A (T.closureRotation ℓ A x)).map T.vertexOf =
      (T.closureCorner ℓ A x).map T.vertexOf := by
  obtain ⟨d, _ | _⟩ := x
  · simp
  · simp [T.closureCorner_closureRotation_true_of_mem ℓ A (hA d d.property)]

section Finite

variable [Finite D] (h : Bijective (T.closureRotation ℓ A))

omit h in
/-- **The corner of an arriving end.** Let the active corner `i` have the successor `j`. Turning
with the closure rotation from the arriving end `(i, false)`, the first departing end is
`(j, true)`. -/
theorem nextVisit_closureRotation_false_of_closureSucc_eq_some {i : A} {j : D}
    (hj : T.closureSucc ℓ A i = some j) :
    nextVisit (T.closureRotation ℓ A) {p | p.2 = true} (i, false) =
      some (⟨j, mem_of_closureSucc_eq_some hj⟩, true) := by
  have hjA := mem_of_closureSucc_eq_some hj
  -- The first return of `φ⁻¹` to the closure corner set leads from `i` to `j`.
  obtain ⟨k, hk⟩ : ∃ k, (inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j))^[k] i = j := by
    refine (exists_iterate_inducedMap_eq_iff (T.self_mem_closureCornerSet ℓ A j)).2 ?_
    have hφ := (T.faceOf_eq_faceOf_iff.1 (faceOf_eq_of_closureSucc_eq_some hj).symm).inv
    obtain ⟨n, -, hn⟩ := hφ.exists_pow_eq'
    exact ⟨n, by rw [← hn, Perm.coe_pow, Perm.inv_def]⟩
  induction k generalizing i with
  | zero => exact absurd (hj.trans (congrArg some hk.symm)) closureSucc_ne_some_self
  | succ k ih =>
    have hrot := closureRotation_false_of_closureSucc_eq_some T ℓ A hj
    by_cases hi : inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) i = j
    · rw [closureTarget_of_eq T ℓ A hjA _ hi] at hrot
      rw [← hrot]
      exact nextVisit_of_apply_mem (by simp [hrot])
    · rw [closureTarget_of_ne T ℓ A hjA _ hi] at hrot
      have hi' := (T.mem_closureArrivals_iff ℓ A).1 (inducedMap_mem_closureArrivals_of_ne T ℓ A
        (x := ⟨i, T.mem_closureCornerSet_of_closureSucc ℓ A i.property hj⟩) hi)
      rw [← ih (i := ⟨_, hi'.1⟩) hi'.2 (by rwa [iterate_succ_apply] at hk), ← hrot]
      exact (nextVisit_apply_of_apply_notMem (by simp [hrot])).symm

omit h in
/-- **The next corner of a departing end.** Let `d` and `σ d` be active corners. Turning with the
closure rotation from the departing end `(d, true)`, the next departing end is `(σ d, true)`. -/
theorem nextVisit_closureRotation_true_of_mem {d : A} (hσ : T.σ d ∈ A) :
    nextVisit (T.closureRotation ℓ A) {p | p.2 = true} (d, true) = some (⟨T.σ d, hσ⟩, true) := by
  have hrot := closureRotation_true_of_mem T ℓ A hσ
  by_cases hd : inducedMap T.facePerm.symm (T.closureCornerSet ℓ A (T.σ d)) (T.σ d) = T.σ d
  · rw [closureTarget_of_eq T ℓ A hσ _ hd] at hrot
    rw [← hrot]
    exact nextVisit_of_apply_mem (by simp [hrot])
  · rw [closureTarget_of_ne T ℓ A hσ _ hd] at hrot
    have hd' := (T.mem_closureArrivals_iff ℓ A).1 (inducedMap_mem_closureArrivals_of_ne T ℓ A
      (x := ⟨T.σ d, T.self_mem_closureCornerSet ℓ A _⟩) hd)
    rw [← nextVisit_closureRotation_false_of_closureSucc_eq_some (i := ⟨_, hd'.1⟩) hd'.2, ← hrot]
    exact (nextVisit_apply_of_apply_notMem (by simp [hrot])).symm

omit [Finite D] in
/-- If the closure rotation leads from a dart `p` to a dart `q`, then they start at the same vertex
of the closed map. -/
private theorem vertexOf_closureMap_eq_of_nextVisit {S : Set (A × Bool)} {p q : A × Bool}
    (hpq : nextVisit (T.closureRotation ℓ A) S p = some q) :
    (T.closureMap ℓ A h).vertexOf p = (T.closureMap ℓ A h).vertexOf q := by
  rw [← inducedMap_eq_of_nextVisit_eq_some hpq]
  exact (apply_inducedMap_of_comp_eq (fun p ↦ by
    rw [← closureMap_σ_apply T ℓ A h, vertexOf_σ]) _ _).symm

/-- **The successor is an end of the arc.** If the active corner `i` has the successor `j`, then the
arriving end `(i, false)` starts at the vertex of the departing end `(j, true)`. -/
theorem vertexOf_closureMap_false_of_closureSucc_eq_some {i : A} {j : D}
    (hj : T.closureSucc ℓ A i = some j) :
    (T.closureMap ℓ A h).vertexOf (i, false) =
      (T.closureMap ℓ A h).vertexOf (⟨j, mem_of_closureSucc_eq_some hj⟩, true) :=
  vertexOf_closureMap_eq_of_nextVisit h (nextVisit_closureRotation_false_of_closureSucc_eq_some hj)

/-- If the set of active corners is stable under the rotation of `T`, then two departing ends start
at the same vertex of the closed map iff their corners belong to the same vertex of `T`. -/
theorem vertexOf_closureMap_true_eq_iff (hA : ∀ d ∈ A, T.σ d ∈ A) {d d' : A} :
    (T.closureMap ℓ A h).vertexOf (d, true) = (T.closureMap ℓ A h).vertexOf (d', true) ↔
      T.vertexOf (d : D) = T.vertexOf (d' : D) := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ ?_⟩
  · simpa using ((vertexOf_eq_vertexOf_iff _).1 hd).apply_eq_of_apply_eq
      (f := fun x ↦ (T.closureCorner ℓ A x).map T.vertexOf) fun x ↦ by
        rw [closureMap_σ_apply, map_vertexOf_closureCorner_closureRotation hA]
  · -- The rotation of the closed map leads from the corner `d` to the corner `σ d`.
    have step (d : A) : (T.closureMap ℓ A h).vertexOf (d, true) =
        (T.closureMap ℓ A h).vertexOf (⟨T.σ d, hA d d.property⟩, true) :=
      vertexOf_closureMap_eq_of_nextVisit h
        (nextVisit_closureRotation_true_of_mem (hA d d.property))
    obtain ⟨n, hn⟩ := (T.vertexOf_eq_vertexOf_iff.1 hd).exists_nat_pow_eq
    induction n generalizing d with
    | zero =>
      rw [pow_zero, Perm.one_apply] at hn
      rw [Subtype.ext hn]
    | succ n ih => exact (step d).trans (ih (by simpa using hd) (by simpa [pow_succ] using hn))

omit [Finite D] in
/-- **The extra vertices.** The arcs of two active corners without successor end at the same vertex
of the closed map iff the corners lie in the same face of `T`. In particular, if `T` has one face,
then all these arcs end at one extra vertex. -/
theorem vertexOf_closureMap_false_eq_iff_of_closureSucc_eq_none {d d' : A}
    (hd : T.closureSucc ℓ A d = none) (hd' : T.closureSucc ℓ A d' = none) :
    (T.closureMap ℓ A h).vertexOf (d, false) = (T.closureMap ℓ A h).vertexOf (d', false) ↔
      T.faceOf (d : D) = T.faceOf (d' : D) := by
  -- The rotation, restricted to the arriving ends of the corners without successor, is the first
  -- return of `φ⁻¹` to these corners.
  let g := (T.closureMap ℓ A h).σ.subtypePerm (p := fun x ↦ (extraFace T ℓ A x).isSome)
    fun x ↦ by rw [closureMap_σ_apply, extraFace_closureRotation]
  let e (x : {x // (extraFace T ℓ A x).isSome}) : D := x.val.1
  have hsome {x : A × Bool} (hx : (extraFace T ℓ A x).isSome) :
      ∃ i : A, T.closureSucc ℓ A i = none ∧ x = (i, false) := by
    obtain ⟨i, _ | _⟩ := x
    · cases hi : T.closureSucc ℓ A i with
      | none => exact ⟨i, hi, rfl⟩
      | some j => simp [extraFace, hi] at hx
    · simp [extraFace_true] at hx
  have hg : Semiconj e g
      (inducedMap T.facePerm.symm {x | x ∈ A ∧ T.closureSucc ℓ A x = none}) := by
    rintro ⟨x, hx⟩
    obtain ⟨i, hi, rfl⟩ := hsome hx
    simp [e, g, closureRotation_false_of_closureSucc_eq_none T ℓ A hi]
  have he : Injective e := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨i, -, rfl⟩ := hsome hx
    obtain ⟨j, -, rfl⟩ := hsome hy
    exact Subtype.ext (congrArg (·, false) (Subtype.ext hxy))
  have hrange : range e = {x | x ∈ A ∧ T.closureSucc ℓ A x = none} := by
    refine Subset.antisymm ?_ fun i hi ↦
      ⟨⟨(⟨i, hi.1⟩, false), by simp [extraFace_false (d := ⟨i, hi.1⟩) hi.2]⟩, rfl⟩
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    obtain ⟨i, hi, rfl⟩ := hsome hx
    exact ⟨i.property, hi⟩
  have key := hg.sameCycle_iff_of_inducedMap he hrange
    (x := ⟨(d, false), by simp [extraFace_false hd]⟩)
    (y := ⟨(d', false), by simp [extraFace_false hd']⟩)
  rw [vertexOf_eq_vertexOf_iff, faceOf_eq_faceOf_iff, ← Perm.sameCycle_inv (f := T.facePerm)]
  exact Perm.sameCycle_subtypePerm.symm.trans key

omit [Finite D] in
/-- An extra vertex is not the vertex of a departing end. -/
theorem vertexOf_closureMap_true_ne_false_of_closureSucc_eq_none {d d' : A}
    (hd' : T.closureSucc ℓ A d' = none) :
    (T.closureMap ℓ A h).vertexOf (d, true) ≠ (T.closureMap ℓ A h).vertexOf (d', false) :=
  fun hv ↦ by
    have := ((vertexOf_eq_vertexOf_iff _).1 hv).apply_eq_of_apply_eq (f := extraFace T ℓ A)
      fun x ↦ by rw [closureMap_σ_apply, extraFace_closureRotation]
    simp [extraFace_true, extraFace_false hd'] at this

/-! ### The vertices of the closed map -/

/-- Every vertex of the closed map is the vertex of a departing end, or that of an arriving end
without successor. -/
private theorem exists_eq_vertexOf_closureMap (w : (T.closureMap ℓ A h).Vertex) :
    (∃ d : A, w = (T.closureMap ℓ A h).vertexOf (d, true)) ∨
      ∃ d : A, T.closureSucc ℓ A d = none ∧ w = (T.closureMap ℓ A h).vertexOf (d, false) := by
  obtain ⟨⟨d, _ | _⟩, rfl⟩ := vertexOf_surjective _ w
  · cases hs : T.closureSucc ℓ A d with
    | none => exact .inr ⟨d, hs, rfl⟩
    | some j => exact .inl ⟨_, vertexOf_closureMap_false_of_closureSucc_eq_some h hs⟩
  · exact .inl ⟨d, rfl⟩

omit h in
/-- Every face with active corners has an active corner without successor. -/
private theorem exists_closureSucc_eq_none_of_mem_image {f : T.Face} (hf : f ∈ T.faceOf '' A) :
    ∃ d : A, T.faceOf (d : D) = f ∧ T.closureSucc ℓ A d = none := by
  obtain ⟨d, hd, rfl⟩ := hf
  obtain ⟨d₀, h₀, hf, -, hnone⟩ := exists_closureSucc_eq_none (ℓ := ℓ) hd (toFinite _).bddBelow
  exact ⟨⟨d₀, h₀⟩, hf, hnone⟩

/-- **The vertices of the closed map**, when the set of active corners is stable under the rotation
of `T`: they are the vertices of `T` that have active corners, and one extra vertex for each face of
`T` that has active corners. -/
noncomputable def closureVertexEquiv (hA : ∀ d ∈ A, T.σ d ∈ A) :
    T.vertexOf '' A ⊕ T.faceOf '' A ≃ (T.closureMap ℓ A h).Vertex :=
  .ofBijective
    (Sum.elim (fun v ↦ vertexOf _ (⟨v.property.choose, v.property.choose_spec.1⟩, true))
      fun f ↦ vertexOf _
        ((exists_closureSucc_eq_none_of_mem_image (ℓ := ℓ) f.property).choose, false)) <| by
    have hv (v : T.vertexOf '' A) := v.property.choose_spec.2
    have hf (f : T.faceOf '' A) :=
      (exists_closureSucc_eq_none_of_mem_image (ℓ := ℓ) f.property).choose_spec
    refine ⟨Injective.sumElim (fun v v' hvv' ↦ ?_) (fun f f' hff' ↦ ?_) fun v f ↦ ?_, fun w ↦ ?_⟩
    · exact Subtype.ext <| (hv v).symm.trans <|
        ((vertexOf_closureMap_true_eq_iff h hA).1 hvv').trans (hv v')
    · exact Subtype.ext <| (hf f).1.symm.trans <|
        ((vertexOf_closureMap_false_eq_iff_of_closureSucc_eq_none h (hf f).2 (hf f').2).1
          hff').trans (hf f').1
    · exact vertexOf_closureMap_true_ne_false_of_closureSucc_eq_none h (hf f).2
    · obtain ⟨d, rfl⟩ | ⟨d, hd, rfl⟩ := exists_eq_vertexOf_closureMap h w
      · exact ⟨.inl ⟨_, mem_image_of_mem _ d.property⟩,
          (vertexOf_closureMap_true_eq_iff h hA).2 (hv _)⟩
      · let f : T.faceOf '' A := ⟨_, mem_image_of_mem _ d.property⟩
        exact ⟨.inr f, (vertexOf_closureMap_false_eq_iff_of_closureSucc_eq_none h
          (hf f).2 hd).2 (hf f).1⟩

/-- Under `closureVertexEquiv`, the vertex of `T` of an active corner `d` corresponds to the vertex
of the departing end `(d, true)`. -/
@[simp]
theorem closureVertexEquiv_inl (hA : ∀ d ∈ A, T.σ d ∈ A) (d : A)
    (hd : T.vertexOf (d : D) ∈ T.vertexOf '' A) :
    closureVertexEquiv h hA (.inl ⟨T.vertexOf d, hd⟩) = (T.closureMap ℓ A h).vertexOf (d, true) :=
  (vertexOf_closureMap_true_eq_iff h hA).2 hd.choose_spec.2

/-- Under `closureVertexEquiv`, the face of `T` of an active corner `d` without successor
corresponds to the extra vertex, that of the arriving end `(d, false)`. -/
@[simp]
theorem closureVertexEquiv_inr (hA : ∀ d ∈ A, T.σ d ∈ A) {d : A}
    (hd : T.closureSucc ℓ A d = none) (hd' : T.faceOf (d : D) ∈ T.faceOf '' A) :
    closureVertexEquiv h hA (.inr ⟨T.faceOf d, hd'⟩) =
      (T.closureMap ℓ A h).vertexOf (d, false) :=
  have hf := (exists_closureSucc_eq_none_of_mem_image (ℓ := ℓ) hd').choose_spec
  (vertexOf_closureMap_false_eq_iff_of_closureSucc_eq_none h hf.2 hd).2 hf.1

/-- Under `closureVertexEquiv`, the vertex of the departing end `(d, true)` corresponds to the
vertex of `T` of the corner `d`. -/
@[simp]
theorem closureVertexEquiv_symm_vertexOf_true (hA : ∀ d ∈ A, T.σ d ∈ A) (d : A) :
    (closureVertexEquiv h hA).symm ((T.closureMap ℓ A h).vertexOf (d, true)) =
      .inl ⟨T.vertexOf d, mem_image_of_mem _ d.property⟩ := by
  rw [symm_apply_eq, closureVertexEquiv_inl]

/-- Under `closureVertexEquiv`, the extra vertex at which the arc of a corner `d` without successor
ends corresponds to the face of `T` of this corner. -/
@[simp]
theorem closureVertexEquiv_symm_vertexOf_false (hA : ∀ d ∈ A, T.σ d ∈ A) {d : A}
    (hd : T.closureSucc ℓ A d = none) :
    (closureVertexEquiv h hA).symm ((T.closureMap ℓ A h).vertexOf (d, false)) =
      .inr ⟨T.faceOf d, mem_image_of_mem _ d.property⟩ := by
  rw [symm_apply_eq, closureVertexEquiv_inr h hA hd]

/-- **The number of vertices of the closed map**, when the set of active corners is stable under the
rotation of `T`: it is the number of vertices of `T` that have active corners, plus the number of
faces of `T` that have active corners. -/
theorem vertexCount_closureMap (hA : ∀ d ∈ A, T.σ d ∈ A) :
    (T.closureMap ℓ A h).vertexCount = (T.vertexOf '' A).ncard + (T.faceOf '' A).ncard := by
  rw [← natCard_vertex, ← Nat.card_congr (closureVertexEquiv h hA), Nat.card_sum,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq]

/-- When all corners are active, the closed map has as many vertices as `T` has vertices and faces.
-/
@[simp]
theorem vertexCount_closureMap_univ (h : Bijective (T.closureRotation ℓ univ)) :
    (T.closureMap ℓ univ h).vertexCount = T.vertexCount + T.faceCount := by
  rw [vertexCount_closureMap h fun _ _ ↦ mem_univ _, image_univ, image_univ,
    T.vertexOf_surjective.range_eq, T.faceOf_surjective.range_eq, ncard_univ, ncard_univ,
    natCard_vertex, natCard_face]

/-! ### Connectedness -/

omit [Finite D] in
/-- The arc of an active corner joins the vertices of its two ends. -/
theorem reachable_closureMap_true_false (d : A) :
    (T.closureMap ℓ A h).graph.Reachable ((T.closureMap ℓ A h).vertexOf (d, true))
      ((T.closureMap ℓ A h).vertexOf (d, false)) := by
  simpa using (T.closureMap ℓ A h).reachable_vertexOf_α (d, true)

/-- **The chain of successors** of an active corner `d` leads, in the closed map, from the vertex of
`d` to the extra vertex of the face of `d`, at which the arc of a corner `e` without successor
ends. -/
theorem exists_reachable_closureMap_false (d : A) :
    ∃ e : A, T.faceOf (e : D) = T.faceOf (d : D) ∧ T.closureSucc ℓ A e = none ∧
      (T.closureMap ℓ A h).graph.Reachable ((T.closureMap ℓ A h).vertexOf (d, true))
        ((T.closureMap ℓ A h).vertexOf (e, false)) := by
  have hwf : WellFounded fun a b : A ↦ ℓ a < ℓ b := Finite.wellFounded_of_trans_of_irrefl _
  induction d using hwf.induction with
  | _ d ih =>
    have hd := reachable_closureMap_true_false h d
    cases hs : T.closureSucc ℓ A d with
    | none => exact ⟨d, rfl, hs, hd⟩
    | some j =>
      obtain ⟨e, hej, he, hje⟩ := ih ⟨j, mem_of_closureSucc_eq_some hs⟩
        (by simp [label_eq_of_closureSucc_eq_some hs])
      rw [vertexOf_closureMap_false_of_closureSucc_eq_some h hs] at hd
      exact ⟨e, hej.trans (faceOf_eq_of_closureSucc_eq_some hs), he, hd.trans hje⟩

/-- Two active corners in the same face of `T` belong to vertices in the same connected component of
the closed map. -/
theorem reachable_closureMap_true_of_faceOf_eq {d d' : A} (hd : T.faceOf (d : D) = T.faceOf d') :
    (T.closureMap ℓ A h).graph.Reachable ((T.closureMap ℓ A h).vertexOf (d, true))
      ((T.closureMap ℓ A h).vertexOf (d', true)) := by
  obtain ⟨e, hed, he, hde⟩ := exists_reachable_closureMap_false h d
  obtain ⟨e', hed', he', hde'⟩ := exists_reachable_closureMap_false h d'
  rw [(vertexOf_closureMap_false_eq_iff_of_closureSucc_eq_none h he he').2
    (hed.trans (hd.trans hed'.symm))] at hde
  exact hde.trans hde'.symm

omit [Finite D] in
/-- If the closed map with all corners active is connected, then so is `T`: the darts `(d, true)`
and `(d, false)` at a vertex of the closed map come from darts `d` in one component of `T`. -/
private theorem isConnected_of_isConnected_closureMap (h : Bijective (T.closureRotation ℓ univ))
    (hc : (T.closureMap ℓ univ h).IsConnected) : T.IsConnected := by
  rw [isConnected_iff_forall_invariant] at hc ⊢
  refine ⟨hc.1.map fun x ↦ x.1, fun p hpσ hpα d d' ↦ ?_⟩
  have hφ (x : D) : p (T.facePerm.symm x) = p x := by
    rw [← hpα, ← hpσ, ← facePerm_apply, apply_symm_apply]
  refine hc.2 (fun x ↦ p x.1) ?_ (by simp) (⟨d, mem_univ d⟩, true) (⟨d', mem_univ d'⟩, true)
  rintro ⟨⟨d, _⟩, _ | _⟩
  · cases hs : T.closureSucc ℓ univ d with
    | none =>
      rw [closureMap_σ_apply, closureRotation_false_of_closureSucc_eq_none T ℓ univ hs]
      exact (apply_inducedMap_of_comp_eq hφ _ _).to_iff
    | some j =>
      rw [closureMap_σ_apply, closureRotation_false_of_closureSucc_eq_some T ℓ univ hs,
        ← inducedMap_eq_closureTarget_fst]
      exact (apply_inducedMap_of_comp_eq hφ _ _).to_iff
  · rw [closureMap_σ_apply, closureRotation_true_of_mem T ℓ univ (mem_univ _),
      ← inducedMap_eq_closureTarget_fst]
    exact (apply_inducedMap_of_comp_eq hφ _ _).to_iff.trans (hpσ d)

/-- When all corners are active, the closed map is connected iff `T` is. -/
@[simp]
theorem isConnected_closureMap_iff (h : Bijective (T.closureRotation ℓ univ)) :
    (T.closureMap ℓ univ h).IsConnected ↔ T.IsConnected := by
  refine ⟨isConnected_of_isConnected_closureMap h, fun hT ↦ ?_⟩
  obtain ⟨⟨d₀⟩, hT⟩ := T.isConnected_iff_forall_invariant.1 hT
  -- The vertices of all departing ends are reachable from one of them.
  let p (d : D) : Prop := (T.closureMap ℓ univ h).graph.Reachable
    ((T.closureMap ℓ univ h).vertexOf (⟨d₀, mem_univ _⟩, true))
    ((T.closureMap ℓ univ h).vertexOf (⟨d, mem_univ d⟩, true))
  have hpσ (d : D) : p (T.σ d) ↔ p d := by
    have hv := (vertexOf_closureMap_true_eq_iff h (fun _ _ ↦ mem_univ _) (d := ⟨T.σ d, mem_univ _⟩)
      (d' := ⟨d, mem_univ d⟩)).2 (T.vertexOf_σ d)
    simp only [p, hv]
  have hpα (d : D) : p (T.α d) ↔ p d := by
    have := reachable_closureMap_true_of_faceOf_eq h (d := ⟨T.σ d, mem_univ _⟩)
      (d' := ⟨T.α d, mem_univ _⟩) (T.faceOf_σ d)
    exact Iff.trans ⟨fun hd ↦ hd.trans this.symm, fun hd ↦ hd.trans this⟩ (hpσ d)
  have hp (d : D) : p d := hT p hpσ hpα d₀ d (.refl _)
  rw [isConnected_iff_graph_connected, SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨(T.closureMap ℓ univ h).vertexOf (⟨d₀, mem_univ _⟩, true), fun w ↦ ?_⟩
  obtain ⟨⟨⟨d, _⟩, _ | _⟩, rfl⟩ := vertexOf_surjective _ w
  · exact (hp d).trans (reachable_closureMap_true_false h _)
  · exact hp d

end Finite

end CombinatorialMap

end TauCeti
