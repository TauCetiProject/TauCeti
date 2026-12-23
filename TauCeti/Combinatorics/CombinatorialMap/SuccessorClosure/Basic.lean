/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Logic.Equiv.Bool
public import TauCeti.Combinatorics.CombinatorialMap.EulerCharacteristic
public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Successor
import TauCeti.Data.Set.Card
import TauCeti.Dynamics.Ergodic.InducedMap.Perm

/-!
# The successor closure of a labelled map

Let `M` be a combinatorial map on finitely many darts, with an integer label on every dart, and let
`A` be a set of active darts stable under the rotation `σ`. The *closure* of `M` is the map
`TauCeti.CombinatorialMap.closureMap` with one edge for every active corner `d`, its *arc*, which
goes from `d` to the successor of `d`, or to an extra vertex when `d` has no successor. Its darts
are the pairs `(d, b)` with `d ∈ A` and `b : Bool`: the dart `(d, true)` is the end of the arc of
`d` at the corner `d`, and `(d, false)` is its other end.

The rotation of the closure is, clockwise,

* around a vertex of `M`: in each active corner `j`, the ends `(i, false)` of the arcs arriving at
  `j`, by increasing number of steps of the face permutation `φ` from `i` to `j`, then `(j, true)`,
  and then the same in the corner `σ j`;
* around an extra vertex: the ends `(i, false)` of the corners `i` without successor, in the order
  opposite to `φ`.

There is one extra vertex for each face of `M` with an active corner. A tree drawn in the plane has
one face, so its closure has one extra vertex as soon as there is an active corner, usually denoted
`v*`. With all the corners of a labelled tree active, the closure is the map of the
Cori–Vauquelin–Schaeffer bijection. With the corners of the white vertices of a labelled mobile
active, it is the map of the Bouttier–Di Francesco–Guitter bijection.

This rotation is a permutation for every label function and every active set stable under `σ`. In a
corner `j`, it follows the backward contour `φ⁻¹` from `j` through the corners whose arcs arrive at
`j`, until it comes back to `j`: it is a first-return permutation, for the ends of the arcs placed
on copies of the cycles of `φ⁻¹`, one for each corner and one more for the extra vertices. No
condition on the labels is needed. The unit-drop condition
`TauCeti.CombinatorialMap.IsUnitDrop` matters for the faces of the closure, which are not studied
here.

## Main definitions

* `TauCeti.CombinatorialMap.closureMap`: the closure of a labelled map along its active corners.
* `TauCeti.CombinatorialMap.closureCell`: the vertex of `M`, or the face of `M` with its extra
  vertex, at which a dart of the closure starts.

## Main statements

* `TauCeti.CombinatorialMap.closureMap_σ_true_eq_false_iff`,
  `TauCeti.CombinatorialMap.closureMap_σ_true_eq_true_iff`,
  `TauCeti.CombinatorialMap.closureMap_σ_false_eq_false_iff`,
  `TauCeti.CombinatorialMap.closureMap_σ_false_eq_true_iff`,
  `TauCeti.CombinatorialMap.closureMap_σ_false_eq_iff_of_eq_none`: the rotation of the closure.
* `TauCeti.CombinatorialMap.closureMap_σ_of_unique_arrival`: the rotation around a corner in which
  exactly one arc arrives.
* `TauCeti.CombinatorialMap.vertexOf_closureMap_eq_iff`: two darts of the closure start at the same
  vertex exactly when they have the same cell.
* `TauCeti.CombinatorialMap.vertexCount_closureMap`,
  `TauCeti.CombinatorialMap.edgeCount_closureMap`: the closure has one vertex for each vertex of `M`
  with an active corner and one for each face with an active corner, and one edge for each active
  corner.
* `TauCeti.CombinatorialMap.vertexDegree_closureMap_true`: a vertex of `M` with `k` corners at which
  `a` arcs arrive has degree `k + a` in the closure.
* `TauCeti.CombinatorialMap.isConnected_closureMap`: the closure is connected when there is
  an active corner and all the active corners lie in one face.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), 155–211, §5.4.2; pp. 31–32 of arXiv:1101.4856v2.
* J. Bouttier, P. Di Francesco and E. Guitter, *Planar maps as labeled mobiles*, Electron. J.
  Combin. 11 (2004), R69, §2.
-/

public section

open Equiv Function Set

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (M : CombinatorialMap D) (ℓ : D → ℤ) (A : Set D)

/-! ### The ends of the arcs in one corner -/

/-- The place of an end of an arc: the corner from which the arc departs, and the corner at which
the end is attached, `none` for an extra vertex. -/
private noncomputable def closureEnd : A × Bool → D × Option D
  | (d, true) => (d, some d)
  | (d, false) => (d, M.closureSucc ℓ A d)

private theorem closureEnd_injective : Injective (M.closureEnd ℓ A) := by
  rintro ⟨d, _ | _⟩ ⟨d', _ | _⟩ h <;> simp only [closureEnd, Prod.mk.injEq] at h <;>
    obtain ⟨h₁, h₂⟩ := h <;> obtain rfl := Subtype.ext h₁
  · rfl
  · exact absurd h₂ closureSucc_ne_some_self
  · exact absurd h₂.symm closureSucc_ne_some_self
  · rfl

/-- The backward contour, on one copy of the corners for each place of attachment. -/
private def closureContour : Perm (D × Option D) :=
  M.facePerm.symm.prodCongr (Equiv.refl _)

private theorem iterate_closureContour (n : ℕ) (x : D × Option D) :
    M.closureContour^[n] x = (M.facePerm.symm^[n] x.1, x.2) := by
  simp [closureContour, Prod.map_iterate, Prod.map]

/-- The number of steps of the backward contour from the corner of attachment to the place of an
end: `0` for `(j, true)`, and the time of the successor of `i` for `(i, false)`. -/
private noncomputable def closureEndTime : A × Bool → ℕ∞
  | (_, true) => 0
  | (i, false) => M.closureSuccTime ℓ A i

@[simp]
private theorem closureEnd_true (d : A) : M.closureEnd ℓ A (d, true) = ((d : D), some (d : D)) :=
  (rfl)

@[simp]
private theorem closureEnd_false (d : A) :
    M.closureEnd ℓ A (d, false) = ((d : D), M.closureSucc ℓ A d) := (rfl)

@[simp]
private theorem closureEndTime_true (d : A) : M.closureEndTime ℓ A (d, true) = 0 := (rfl)

@[simp]
private theorem closureEndTime_false (d : A) :
    M.closureEndTime ℓ A (d, false) = M.closureSuccTime ℓ A d := (rfl)

/-! ### The cells of the ends -/

/-- The cell of `M` at which a dart of the closure starts: the vertex of `d` for `(d, true)`, the
vertex of the successor of `d` for `(d, false)`, and the face of `d`, which stands for its extra
vertex, for `(d, false)` when `d` has no successor. -/
noncomputable def closureCell : A × Bool → M.Vertex ⊕ M.Face
  | (d, true) => .inl (M.vertexOf d)
  | (d, false) => (M.closureSucc ℓ A d).elim (.inr (M.faceOf d)) fun j ↦ .inl (M.vertexOf j)

/-- The dart `(d, true)` starts at the vertex of `d`. -/
@[simp]
theorem closureCell_true (d : A) : M.closureCell ℓ A (d, true) = .inl (M.vertexOf d) := (rfl)

variable {M ℓ A} in
/-- The dart `(d, false)` starts at the vertex of the successor of `d`. -/
theorem closureCell_false_of_eq_some {d : A} {j : D} (h : M.closureSucc ℓ A d = some j) :
    M.closureCell ℓ A (d, false) = .inl (M.vertexOf j) := by
  simp [closureCell, h]

variable {M ℓ A} in
/-- The dart `(d, false)` starts at the extra vertex of the face of `d` when `d` has no successor.
-/
theorem closureCell_false_of_eq_none {d : A} (h : M.closureSucc ℓ A d = none) :
    M.closureCell ℓ A (d, false) = .inr (M.faceOf d) := by
  simp [closureCell, h]

section Finite

variable [Finite D]

/-- The next end in the same corner, and after the last one the first one. -/
private noncomputable def closureTurn : Perm (A × Bool) :=
  (M.closureEnd_injective ℓ A).inducedPerm
    fun _ ↦ M.closureContour.injective.mem_periodicPts _

variable {M ℓ A}

private theorem closureTurn_eq_iff {x y : A × Bool} : M.closureTurn ℓ A x = y ↔
    ∃ n, 0 < n ∧ (M.facePerm.symm^[n] (M.closureEnd ℓ A x).1, (M.closureEnd ℓ A x).2) =
      M.closureEnd ℓ A y ∧ ∀ i, 0 < i → i < n →
        (M.facePerm.symm^[i] (M.closureEnd ℓ A x).1, (M.closureEnd ℓ A x).2) ∉
          range (M.closureEnd ℓ A) := by
  simp only [closureTurn, Injective.inducedPerm_apply_eq_iff, iterate_closureContour]

/-- The ends attached at `j` are at the places `φ⁻ⁿ j` for distinct times `n` smaller than the
degree of the face of `j`. -/
private theorem exists_closureEndTime_eq {x : A × Bool} {j : D}
    (hx : (M.closureEnd ℓ A x).2 = some j) :
    ∃ n : ℕ, M.closureEndTime ℓ A x = n ∧ n < M.faceDegree j ∧
      M.facePerm.symm^[n] j = (M.closureEnd ℓ A x).1 := by
  obtain ⟨i, _ | _⟩ := x
  · obtain ⟨n, hn, hj⟩ := closureSucc_eq_some_iff_closureSuccTime.1 hx
    refine ⟨n, hn, ?_, ?_⟩
    · rw [M.faceDegree_eq_of_faceOf_eq (faceOf_eq_of_closureSucc_eq_some hx)]
      exact closureSuccTime_lt_faceDegree hn
    · rw [← hj]
      exact M.facePerm.leftInverse_symm.iterate n i
  · obtain rfl : (i : D) = j := by simpa using hx
    exact ⟨0, by simp, M.faceDegree_pos _, by simp⟩

/-- The time of an end attached at `j` is read off its place on the backward contour from `j`. -/
private theorem closureEndTime_eq_of_closureEnd_eq {x : A × Bool} {j : D} {n : ℕ}
    (hn : n < M.faceDegree j) (hx : M.closureEnd ℓ A x = (M.facePerm.symm^[n] j, some j)) :
    M.closureEndTime ℓ A x = n := by
  obtain ⟨m, hm, hmlt, hmj⟩ := exists_closureEndTime_eq (congrArg Prod.snd hx)
  rw [← minimalPeriod_facePerm_symm] at hn hmlt
  rw [hm, iterate_injOn_Iio_minimalPeriod hmlt hn (hmj.trans (congrArg Prod.fst hx))]

/-- If the time of the end `x` in the corner `j` is `n`, the end `y` is at the place `φ⁻ᵐ j` with
`n < m ≤ deg j`, and no time of an end in the corner `j` lies strictly between `n` and `m`, then `y`
comes after `x`. For `m = deg j`, the place of `y` is that of `(j, true)`. -/
private theorem closureTurn_eq_of_forall_notMem_Ioo {x y : A × Bool} {j : D} {n m : ℕ}
    (hx : (M.closureEnd ℓ A x).2 = some j) (hn : M.closureEndTime ℓ A x = n) (hnm : n < m)
    (hm : m ≤ M.faceDegree j) (hy : M.closureEnd ℓ A y = (M.facePerm.symm^[m] j, some j))
    (hgap : ∀ z, (M.closureEnd ℓ A z).2 = some j → M.closureEndTime ℓ A z ∉ Ioo (n : ℕ∞) m) :
    M.closureTurn ℓ A x = y := by
  obtain ⟨n', hn', -, hnj⟩ := exists_closureEndTime_eq hx
  obtain rfl : n' = n := by exact_mod_cast hn'.symm.trans hn
  refine closureTurn_eq_iff.2 ⟨m - n', by omega, ?_, fun i hi him ⟨z, hz⟩ ↦ ?_⟩
  · rw [← hnj, ← iterate_add_apply, Nat.sub_add_cancel hnm.le, hx, hy]
  · rw [← hnj, ← iterate_add_apply, hx] at hz
    refine hgap z (congrArg Prod.snd hz) ?_
    rw [closureEndTime_eq_of_closureEnd_eq (by omega) hz, mem_Ioo, Nat.cast_lt, Nat.cast_lt]
    omega

/-- The next end in the corner `j` is the one with the next larger time. -/
private theorem closureTurn_eq_of_lt {x y : A × Bool} {j : D}
    (hx : (M.closureEnd ℓ A x).2 = some j) (hy : (M.closureEnd ℓ A y).2 = some j)
    (hxy : M.closureEndTime ℓ A x < M.closureEndTime ℓ A y)
    (hmin : ∀ z, (M.closureEnd ℓ A z).2 = some j →
      M.closureEndTime ℓ A x < M.closureEndTime ℓ A z →
        M.closureEndTime ℓ A y ≤ M.closureEndTime ℓ A z) :
    M.closureTurn ℓ A x = y := by
  obtain ⟨n, hn, -, -⟩ := exists_closureEndTime_eq hx
  obtain ⟨m, hm, hmlt, hmj⟩ := exists_closureEndTime_eq hy
  rw [hn, hm] at hxy
  rw [hn, hm] at hmin
  exact closureTurn_eq_of_forall_notMem_Ioo hx hn (Nat.cast_lt.1 hxy) hmlt.le
    (Prod.ext hmj.symm hy) fun z hz h ↦ (hmin z hz h.1).not_gt h.2

/-- After the last end in the corner `j` comes the departing end `(j, true)`. -/
private theorem closureTurn_eq_of_forall_le {x : A × Bool} {j : A}
    (hx : (M.closureEnd ℓ A x).2 = some (j : D))
    (hmax : ∀ z, (M.closureEnd ℓ A z).2 = some (j : D) →
      M.closureEndTime ℓ A z ≤ M.closureEndTime ℓ A x) :
    M.closureTurn ℓ A x = (j, true) := by
  obtain ⟨n, hn, hnlt, -⟩ := exists_closureEndTime_eq hx
  rw [hn] at hmax
  refine closureTurn_eq_of_forall_notMem_Ioo hx hn hnlt le_rfl ?_
    fun z hz h ↦ (hmax z hz).not_gt h.1
  rw [closureEnd_true, ← minimalPeriod_facePerm_symm, iterate_minimalPeriod]

/-- The turn in a corner, by times: the next larger time, and after the largest one the departing
end. -/
private theorem closureTurn_eq_iff_of_eq_some {x y : A × Bool} {j : A}
    (hx : (M.closureEnd ℓ A x).2 = some (j : D)) : M.closureTurn ℓ A x = y ↔
      ((M.closureEnd ℓ A y).2 = some (j : D) ∧
        M.closureEndTime ℓ A x < M.closureEndTime ℓ A y ∧
        ∀ z, (M.closureEnd ℓ A z).2 = some (j : D) →
          M.closureEndTime ℓ A x < M.closureEndTime ℓ A z →
            M.closureEndTime ℓ A y ≤ M.closureEndTime ℓ A z) ∨
      (y = (j, true) ∧ ∀ z, (M.closureEnd ℓ A z).2 = some (j : D) →
        M.closureEndTime ℓ A z ≤ M.closureEndTime ℓ A x) := by
  refine ⟨?_, ?_⟩
  · rintro rfl
    by_cases h : ∃ z, (M.closureEnd ℓ A z).2 = some (j : D) ∧
        M.closureEndTime ℓ A x < M.closureEndTime ℓ A z
    · obtain ⟨y, ⟨hy, hxy⟩, hmin⟩ := Set.exists_min_image
        {z | (M.closureEnd ℓ A z).2 = some (j : D) ∧
          M.closureEndTime ℓ A x < M.closureEndTime ℓ A z} (M.closureEndTime ℓ A) (Set.toFinite _) h
      rw [closureTurn_eq_of_lt hx hy hxy fun z hz hxz ↦ hmin z ⟨hz, hxz⟩]
      exact .inl ⟨hy, hxy, fun z hz hxz ↦ hmin z ⟨hz, hxz⟩⟩
    · push Not at h
      exact .inr ⟨closureTurn_eq_of_forall_le hx h, h⟩
  · rintro (⟨hy, hxy, hmin⟩ | ⟨rfl, hmax⟩)
    · exact closureTurn_eq_of_lt hx hy hxy hmin
    · exact closureTurn_eq_of_forall_le hx hmax

/-! ### The closure -/

variable (M ℓ A) in
/-- **The successor closure** of a labelled map along a set `A` of active corners stable under the
rotation: one edge for every active corner `d`, from `d` (the dart `(d, true)`) to its successor, or
to an extra vertex if `d` has no successor (the dart `(d, false)`). The ends attached in a corner
`j` are ordered as the corners from which they come on the backward contour from `j`, the end
`(j, true)` being the last one, and it is followed by the first end in the corner `σ j`. The ends
at an extra vertex are in the order of the backward contour. -/
noncomputable def closureMap (hA : MapsTo M.σ A A) : CombinatorialMap (A × Bool) where
  σ := M.closureTurn ℓ A * Equiv.prodCongrLeft fun b ↦ bif b then
    M.σ.subtypePermOfFintype hA else 1
  α := (Equiv.refl A).prodCongr Equiv.boolNot
  α_involutive x := Prod.ext rfl (Bool.not_not x.2)
  α_free x h := by simpa using congrArg Prod.snd h

variable (hA : MapsTo M.σ A A)

/-- The two darts `(d, true)` and `(d, false)` form one edge. -/
@[simp]
theorem closureMap_α_apply (d : A) (b : Bool) : (M.closureMap ℓ A hA).α (d, b) = (d, !b) := (rfl)

private theorem closureMap_σ_true (d : A) : (M.closureMap ℓ A hA).σ (d, true) =
    M.closureTurn ℓ A (⟨M.σ d, hA d.property⟩, true) := (rfl)

private theorem closureMap_σ_false (d : A) : (M.closureMap ℓ A hA).σ (d, false) =
    M.closureTurn ℓ A (d, false) := (rfl)

/-- **From a corner to the first arrival in the next corner.** The dart after `(d, true)` is
`(i, false)` exactly when the successor of `i` is `σ d`, and `i` is the closest to `σ d` along the
contour among the corners with successor `σ d`. -/
theorem closureMap_σ_true_eq_false_iff {d i : A} :
    (M.closureMap ℓ A hA).σ (d, true) = (i, false) ↔
      M.closureSucc ℓ A i = some (M.σ d) ∧ ∀ i' ∈ A, M.closureSucc ℓ A i' = some (M.σ d) →
        M.closureSuccTime ℓ A i ≤ M.closureSuccTime ℓ A i' := by
  rw [closureMap_σ_true, closureTurn_eq_iff_of_eq_some (j := ⟨M.σ d, hA d.property⟩) rfl]
  simp [pos_iff_ne_zero]

/-- **From a corner to the next corner.** The dart after `(d, true)` is `(σ d, true)` exactly when
no arc arrives in the corner `σ d`. -/
theorem closureMap_σ_true_eq_true_iff {d d' : A} :
    (M.closureMap ℓ A hA).σ (d, true) = (d', true) ↔
      (d' : D) = M.σ d ∧ ∀ i ∈ A, M.closureSucc ℓ A i ≠ some (M.σ d) := by
  rw [closureMap_σ_true, closureTurn_eq_iff_of_eq_some (j := ⟨M.σ d, hA d.property⟩) rfl]
  simp [Subtype.ext_iff]

/-- **From an arrival to the next one.** If the arc of `i` arrives in the corner `j`, then the dart
after `(i, false)` is `(i', false)` exactly when the arc of `i'` arrives in the corner `j` too, and
`i'` is the next corner with this property when they are ordered by their distance to `j` along the
contour. -/
theorem closureMap_σ_false_eq_false_iff {i i' : A} {j : D} (hi : M.closureSucc ℓ A i = some j) :
    (M.closureMap ℓ A hA).σ (i, false) = (i', false) ↔
      M.closureSucc ℓ A i' = some j ∧
        M.closureSuccTime ℓ A i < M.closureSuccTime ℓ A i' ∧
        ∀ i'' ∈ A, M.closureSucc ℓ A i'' = some j →
          M.closureSuccTime ℓ A i < M.closureSuccTime ℓ A i'' →
            M.closureSuccTime ℓ A i' ≤ M.closureSuccTime ℓ A i'' := by
  rw [closureMap_σ_false,
    closureTurn_eq_iff_of_eq_some (x := (i, false)) (j := ⟨j, mem_of_closureSucc_eq_some hi⟩) hi]
  simp

/-- **From the last arrival to the corner.** If the arc of `i` arrives in the corner `j`, then the
dart after `(i, false)` is `(d, true)` exactly when `d = j` and `i` is the farthest from `j` along
the contour among the corners with successor `j`. -/
theorem closureMap_σ_false_eq_true_iff {i d : A} {j : D} (hi : M.closureSucc ℓ A i = some j) :
    (M.closureMap ℓ A hA).σ (i, false) = (d, true) ↔
      (d : D) = j ∧ ∀ i' ∈ A, M.closureSucc ℓ A i' = some j →
        M.closureSuccTime ℓ A i' ≤ M.closureSuccTime ℓ A i := by
  rw [closureMap_σ_false,
    closureTurn_eq_iff_of_eq_some (x := (i, false)) (j := ⟨j, mem_of_closureSucc_eq_some hi⟩) hi]
  simp [Subtype.ext_iff]

/-- **Around an extra vertex.** If `i` has no successor, then the dart after `(i, false)` is
`(i', false)`, where `i'` is the first active corner without successor on the backward contour from
`i`. -/
theorem closureMap_σ_false_eq_iff_of_eq_none {i : A} {y : A × Bool}
    (hi : M.closureSucc ℓ A i = none) :
    (M.closureMap ℓ A hA).σ (i, false) = y ↔ y.2 = false ∧
      nextVisit M.facePerm.symm {x | x ∈ A ∧ M.closureSucc ℓ A x = none} i = some (y.1 : D) := by
  have hrange (d : D) : (d, none) ∈ range (M.closureEnd ℓ A) ↔
      d ∈ A ∧ M.closureSucc ℓ A d = none := by
    simp [eq_comm, and_comm]
  rw [closureMap_σ_false, closureTurn_eq_iff, nextVisit_eq_some_iff]
  obtain ⟨d, _ | _⟩ := y
  · simp [hi, hrange, eq_comm (a := none), and_assoc]
  · simp [hi]

/-- If exactly one arc arrives in the corner `σ d`, that of `i`, then `(d, true)`, `(i, false)`,
`(σ d, true)` are consecutive at their vertex. -/
theorem closureMap_σ_of_unique_arrival {d i : A}
    (h : ∀ i' : A, M.closureSucc ℓ A i' = some (M.σ d) ↔ i' = i) :
    (M.closureMap ℓ A hA).σ (d, true) = (i, false) ∧
      (M.closureMap ℓ A hA).σ (i, false) = (⟨M.σ d, hA d.property⟩, true) := by
  have hi := (h i).2 rfl
  have hle (i' : D) (hi' : i' ∈ A) (hs : M.closureSucc ℓ A i' = some (M.σ d)) : i' = i :=
    congrArg Subtype.val ((h ⟨i', hi'⟩).1 hs)
  exact ⟨(closureMap_σ_true_eq_false_iff hA).2 ⟨hi, fun i' hi' hs ↦ (hle i' hi' hs ▸ le_rfl)⟩,
    (closureMap_σ_false_eq_true_iff hA hi).2 ⟨rfl, fun i' hi' hs ↦ (hle i' hi' hs ▸ le_rfl)⟩⟩

/-! ### The vertices of the closure -/

/-- The turn in a corner does not change the cell. -/
private theorem closureCell_closureTurn (x : A × Bool) :
    M.closureCell ℓ A (M.closureTurn ℓ A x) = M.closureCell ℓ A x := by
  have key (z : A × Bool) : M.closureCell ℓ A z =
      (M.closureEnd ℓ A z).2.elim (.inr (M.faceOf (M.closureEnd ℓ A z).1))
        fun j ↦ .inl (M.vertexOf j) := by
    obtain ⟨d, _ | _⟩ := z <;> simp [closureCell]
  obtain ⟨n, -, hn, -⟩ := closureTurn_eq_iff.1 (rfl : M.closureTurn ℓ A x = _)
  rw [key, key, ← hn, faceOf_iterate_facePerm_symm]

/-- The rotation of the closure does not change the cell. -/
@[simp]
theorem closureCell_closureMap_σ (x : A × Bool) :
    M.closureCell ℓ A ((M.closureMap ℓ A hA).σ x) = M.closureCell ℓ A x := by
  obtain ⟨d, _ | _⟩ := x
  · rw [closureMap_σ_false, closureCell_closureTurn]
  · rw [closureMap_σ_true, closureCell_closureTurn, closureCell_true, closureCell_true, vertexOf_σ]

/-- **An arc arrives at the vertex of the successor.** -/
theorem vertexOf_closureMap_false_eq_true {i j : A}
    (hi : M.closureSucc ℓ A i = some (j : D)) :
    (M.closureMap ℓ A hA).vertexOf (i, false) = (M.closureMap ℓ A hA).vertexOf (j, true) := by
  by_contra hne
  -- take the last arrival in the corner `j` for which this fails
  obtain ⟨i, ⟨hi, hne⟩, hmax⟩ := Set.exists_max_image
    {i : A | M.closureSucc ℓ A i = some (j : D) ∧
      (M.closureMap ℓ A hA).vertexOf (i, false) ≠ (M.closureMap ℓ A hA).vertexOf (j, true)}
    (fun i ↦ M.closureSuccTime ℓ A i) (Set.toFinite _) ⟨i, hi, hne⟩
  rw [← vertexOf_σ] at hne
  obtain ⟨⟨i', _ | _⟩, hi'⟩ : ∃ x, (M.closureMap ℓ A hA).σ (i, false) = x := ⟨_, rfl⟩ <;>
    rw [hi'] at hne
  · obtain ⟨hj, hlt, -⟩ := (closureMap_σ_false_eq_false_iff hA hi).1 hi'
    exact (hmax i' ⟨hj, hne⟩).not_gt hlt
  · obtain ⟨hj, -⟩ := (closureMap_σ_false_eq_true_iff hA hi).1 hi'
    exact hne (by rw [Subtype.ext hj])

/-- Active corners of one vertex of `M` start at one vertex of the closure. -/
private theorem vertexOf_closureMap_true_σ (d : A) :
    (M.closureMap ℓ A hA).vertexOf (⟨M.σ d, hA d.property⟩, true) =
      (M.closureMap ℓ A hA).vertexOf (d, true) := by
  rw [← vertexOf_σ _ (d, true)]
  obtain ⟨⟨i, _ | _⟩, hi⟩ : ∃ x, (M.closureMap ℓ A hA).σ (d, true) = x := ⟨_, rfl⟩ <;> rw [hi]
  · exact (vertexOf_closureMap_false_eq_true hA
      ((closureMap_σ_true_eq_false_iff hA).1 hi).1).symm
  · obtain rfl : i = ⟨M.σ d, hA d.property⟩ :=
      Subtype.ext ((closureMap_σ_true_eq_true_iff hA).1 hi).1
    rfl

private theorem vertexOf_closureMap_true_eq_true {d d' : A}
    (h : M.vertexOf (d : D) = M.vertexOf d') :
    (M.closureMap ℓ A hA).vertexOf (d, true) = (M.closureMap ℓ A hA).vertexOf (d', true) := by
  have hcycle : (M.σ.subtypePermOfFintype hA).SameCycle d d' :=
    Perm.sameCycle_subtypePerm.2 (M.vertexOf_eq_vertexOf_iff.1 h)
  exact hcycle.apply_eq_of_apply_eq
    (f := fun z ↦ (M.closureMap ℓ A hA).vertexOf (z, true)) fun z ↦ by
      rw [Perm.subtypePermOfFintype_apply _ hA, vertexOf_closureMap_true_σ]

/-- The turn in a corner does not change the vertex. -/
private theorem vertexOf_closureMap_closureTurn (x : A × Bool) :
    (M.closureMap ℓ A hA).vertexOf (M.closureTurn ℓ A x) = (M.closureMap ℓ A hA).vertexOf x := by
  obtain ⟨d, _ | _⟩ := x
  · rw [← closureMap_σ_false hA, vertexOf_σ]
  · obtain ⟨d', rfl⟩ := (M.σ.subtypePermOfFintype hA).surjective d
    rw [Perm.subtypePermOfFintype_apply _ hA, ← closureMap_σ_true hA, vertexOf_σ,
      vertexOf_closureMap_true_σ]

/-- **The vertices of the closure.** Two darts of the closure start at the same vertex exactly when
they have the same cell: the closure has the vertices of `M` with an active corner, and one extra
vertex for each face with an active corner. -/
theorem vertexOf_closureMap_eq_iff {x y : A × Bool} :
    (M.closureMap ℓ A hA).vertexOf x = (M.closureMap ℓ A hA).vertexOf y ↔
      M.closureCell ℓ A x = M.closureCell ℓ A y := by
  constructor
  · intro h
    exact ((vertexOf_eq_vertexOf_iff _).1 h).apply_eq_of_apply_eq (closureCell_closureMap_σ hA)
  -- it suffices to compare ends at the corners and ends without successor
  · have hnone {i i' : A} (hi : M.closureSucc ℓ A i = none) (hi' : M.closureSucc ℓ A i' = none)
        (hf : M.faceOf (i : D) = M.faceOf i') :
        (M.closureMap ℓ A hA).vertexOf (i, false) = (M.closureMap ℓ A hA).vertexOf (i', false) := by
      have hcycle : (M.closureTurn ℓ A).SameCycle (i, false) (i', false) := by
        rw [closureTurn, Injective.sameCycle_inducedPerm_iff]
        obtain ⟨n, -, hn⟩ := (Perm.sameCycle_inv.2
          (M.faceOf_eq_faceOf_iff.1 hf)).exists_pos_pow_eq_of_mem_periodicPts
            (M.facePerm.symm.injective.mem_periodicPts _)
        refine ⟨n, ?_⟩
        rw [zpow_natCast, Perm.coe_pow, iterate_closureContour]
        exact Prod.ext hn (hi.trans hi'.symm)
      exact hcycle.apply_eq_of_apply_eq (vertexOf_closureMap_closureTurn hA)
    -- every dart starts at the vertex of an end of one of these two kinds
    have hred (x : A × Bool) : (∃ d : A, M.closureCell ℓ A x = .inl (M.vertexOf d) ∧
          (M.closureMap ℓ A hA).vertexOf x = (M.closureMap ℓ A hA).vertexOf (d, true)) ∨
        ∃ i : A, M.closureSucc ℓ A i = none ∧ x = (i, false) := by
      obtain ⟨d, _ | _⟩ := x
      · cases h : M.closureSucc ℓ A d with
        | none => exact .inr ⟨d, h, rfl⟩
        | some j =>
          exact .inl ⟨⟨j, mem_of_closureSucc_eq_some h⟩, closureCell_false_of_eq_some h,
            vertexOf_closureMap_false_eq_true hA h⟩
      · exact .inl ⟨d, rfl, rfl⟩
    intro h
    obtain ⟨d, hd, hdv⟩ | ⟨i, hi, rfl⟩ := hred x <;>
      obtain ⟨d', hd', hdv'⟩ | ⟨i', hi', rfl⟩ := hred y
    · rw [hdv, hdv']
      exact vertexOf_closureMap_true_eq_true hA (by simpa [hd, hd'] using h)
    · simp [hd, closureCell_false_of_eq_none hi'] at h
    · simp [hd', closureCell_false_of_eq_none hi] at h
    · exact hnone hi hi' (by
        simpa [closureCell_false_of_eq_none hi, closureCell_false_of_eq_none hi'] using h)

variable (M ℓ A) in
/-- The cells of the darts of the closure are the vertices and the faces of `M` with an active
corner. -/
theorem range_closureCell :
    range (M.closureCell ℓ A) = .inl '' (M.vertexOf '' A) ∪ .inr '' (M.faceOf '' A) := by
  ext c
  constructor
  · rintro ⟨⟨d, _ | _⟩, rfl⟩
    · cases h : M.closureSucc ℓ A d with
      | none =>
        rw [closureCell_false_of_eq_none h]
        exact .inr ⟨_, ⟨d, d.property, rfl⟩, rfl⟩
      | some j =>
        rw [closureCell_false_of_eq_some h]
        exact .inl ⟨_, ⟨j, mem_of_closureSucc_eq_some h, rfl⟩, rfl⟩
    · exact .inl ⟨_, ⟨d, d.property, rfl⟩, rfl⟩
  · rintro (⟨_, ⟨d, hd, rfl⟩, rfl⟩ | ⟨_, ⟨d, hd, rfl⟩, rfl⟩)
    · exact ⟨(⟨d, hd⟩, true), rfl⟩
    · obtain ⟨d₀, h₀, hf, hnone⟩ := M.exists_closureSucc_eq_none (ℓ := ℓ) hd
      exact ⟨(⟨d₀, h₀⟩, false), by rw [closureCell_false_of_eq_none hnone, hf]⟩

/-- **The number of vertices of the closure**: one for each vertex of `M` with an active corner, and
one extra vertex for each face of `M` with an active corner. -/
theorem vertexCount_closureMap : (M.closureMap ℓ A hA).vertexCount =
    (M.vertexOf '' A).ncard + (M.faceOf '' A).ncard := by
  let f (v : (M.closureMap ℓ A hA).Vertex) : M.Vertex ⊕ M.Face := M.closureCell ℓ A v.out
  have hf : Injective f := fun v w h ↦ by
    rw [← vertexOf_out _ v, ← vertexOf_out _ w]
    exact (vertexOf_closureMap_eq_iff hA).2 h
  have hrange : range f = range (M.closureCell ℓ A) := by
    refine Subset.antisymm (range_subset_iff.2 fun v ↦ ⟨v.out, rfl⟩)
      (range_subset_iff.2 fun x ↦ ⟨(M.closureMap ℓ A hA).vertexOf x, ?_⟩)
    exact (vertexOf_closureMap_eq_iff hA).1 (vertexOf_out _ _)
  have hcard : (M.closureMap ℓ A hA).vertexCount = (range (M.closureCell ℓ A)).ncard := by
    rw [← natCard_vertex, ← Nat.card_range_of_injective hf, hrange, Nat.card_coe_set_eq]
  rw [hcard, range_closureCell, ncard_union_eq disjoint_image_inl_image_inr (Set.toFinite _)
      (Set.toFinite _), ncard_image_of_injective _ Sum.inl_injective,
    ncard_image_of_injective _ Sum.inr_injective]

/-- When all the corners are active, the closure has the vertices of `M` and one extra vertex for
each face of `M`. -/
@[simp]
theorem vertexCount_closureMap_univ : (M.closureMap ℓ univ (mapsTo_univ _ _)).vertexCount =
    M.vertexCount + M.faceCount := by
  rw [vertexCount_closureMap, image_univ, image_univ, M.vertexOf_surjective.range_eq,
    M.faceOf_surjective.range_eq, ncard_univ, ncard_univ, natCard_vertex, natCard_face]

/-- **The number of edges of the closure** is the number of active corners. -/
@[simp]
theorem edgeCount_closureMap : (M.closureMap ℓ A hA).edgeCount = A.ncard := by
  have h := (M.closureMap ℓ A hA).two_mul_edgeCount
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
    Nat.card_coe_set_eq] at h
  omega

/-- The degree of a vertex of the closure is the number of darts in its cell. -/
theorem vertexDegree_closureMap (x : A × Bool) : (M.closureMap ℓ A hA).vertexDegree x =
    {y | M.closureCell ℓ A y = M.closureCell ℓ A x}.ncard := by
  rw [vertexDegree_def, ← Perm.ncard_setOf_sameCycle]
  congr 1
  ext y
  rw [mem_ofPred_eq, mem_ofPred_eq, ← vertexOf_eq_vertexOf_iff, vertexOf_closureMap_eq_iff,
    eq_comm]

/-- The darts in one cell, counted by the corners from which their arcs depart: first the ends at
these corners, then the other ends. -/
private theorem ncard_setOf_closureCell_eq (c : M.Vertex ⊕ M.Face) :
    {y | M.closureCell ℓ A y = c}.ncard =
      {i | ∃ hi : i ∈ A, M.closureCell ℓ A (⟨i, hi⟩, true) = c}.ncard +
        {i | ∃ hi : i ∈ A, M.closureCell ℓ A (⟨i, hi⟩, false) = c}.ncard := by
  rw [ncard_eq_sum_ncard_fiberwise (f := Prod.snd) (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _,
    Fintype.sum_bool]
  congr 1 <;>
  · refine .trans (.symm <| InjOn.ncard_image (f := fun y : A × Bool ↦ (y.1 : D))
      fun y hy z hz h ↦ Prod.ext (Subtype.ext h) (hy.2.trans hz.2.symm)) (congrArg _ ?_)
    ext i
    simp [and_comm]

/-- **The degree of a vertex of `M` in the closure** is the number of its corners plus the number of
arcs that arrive there. -/
theorem vertexDegree_closureMap_true (d : A) : (M.closureMap ℓ A hA).vertexDegree (d, true) =
    M.vertexDegree (d : D) +
      {i | i ∈ A ∧ ∃ j, M.closureSucc ℓ A i = some j ∧
        M.vertexOf j = M.vertexOf (d : D)}.ncard := by
  rw [vertexDegree_closureMap, ncard_setOf_closureCell_eq, vertexDegree_def,
    ← Perm.ncard_setOf_sameCycle]
  congr 2 <;> ext i
  · have hmem (h : M.σ.SameCycle d i) : i ∈ A := by
      obtain ⟨n, -, rfl⟩ := h.exists_pos_pow_eq_of_mem_periodicPts
        (M.σ.injective.mem_periodicPts _)
      exact hA.iterate n d.property
    simpa [vertexOf_eq_vertexOf_iff, Perm.sameCycle_comm] using hmem
  · cases h : M.closureSucc ℓ A i <;>
      simp [h, closureCell_false_of_eq_none, closureCell_false_of_eq_some, and_comm]

/-- **The degree of an extra vertex** is the number of active corners without successor in its
face. -/
theorem vertexDegree_closureMap_false_of_eq_none {i : A} (hi : M.closureSucc ℓ A i = none) :
    (M.closureMap ℓ A hA).vertexDegree (i, false) =
      {x | x ∈ A ∧ M.closureSucc ℓ A x = none ∧ M.faceOf x = M.faceOf (i : D)}.ncard := by
  rw [vertexDegree_closureMap, ncard_setOf_closureCell_eq]
  simp only [closureCell_true, closureCell_false_of_eq_none hi, reduceCtorEq, exists_false,
    ofPred_false, ncard_empty, Nat.zero_add]
  congr 1
  ext x
  cases h : M.closureSucc ℓ A x <;>
    simp [h, closureCell_false_of_eq_none, closureCell_false_of_eq_some, and_comm]

/-! ### Connectedness -/

/-- **The closure is connected** when there is an active corner and all the active corners lie in
one face: every corner is joined to the extra vertex of this face by the arcs of its successive
successors. This applies to a tree drawn in the plane, which has one face. -/
theorem isConnected_closureMap (hne : A.Nonempty)
    (hface : ∀ d ∈ A, ∀ d' ∈ A, M.faceOf d = M.faceOf d') : (M.closureMap ℓ A hA).IsConnected := by
  set Q := M.closureMap ℓ A hA
  let c (x : A × Bool) : Q.ConnectedComponent := Quotient.mk'' x
  have hc {g : Perm (A × Bool)} (hg : g ∈ Q.cartographicGroup) (x : A × Bool) : c (g x) = c x := by
    have horbit := MulAction.mem_orbit x (⟨g, hg⟩ : Q.cartographicGroup)
    rw [Subgroup.smul_def, Perm.smul_def] at horbit
    exact Quotient.sound' (MulAction.orbitRel_apply.2 horbit)
  have hvertex {x y : A × Bool} (h : M.closureCell ℓ A x = M.closureCell ℓ A y) : c x = c y :=
    ((vertexOf_eq_vertexOf_iff _).1 ((vertexOf_closureMap_eq_iff hA).2 h)).apply_eq_of_apply_eq
      (hc Q.σ_mem_cartographicGroup)
  have hedge (d : A) : c (d, false) = c (d, true) := by
    simpa [Q] using hc Q.α_mem_cartographicGroup (d, true)
  obtain ⟨a, ha⟩ := hne
  obtain ⟨d₀, h₀, -, hd₀⟩ := M.exists_closureSucc_eq_none (ℓ := ℓ) ha
  -- an active corner of minimal label outside the component of the extra vertex has no successor
  have hall (d : A) : c (d, true) = c (⟨d₀, h₀⟩, false) := by
    by_contra hd
    obtain ⟨d, hd, hmin⟩ := Set.exists_min_image {d : A | c (d, true) ≠ c (⟨d₀, h₀⟩, false)}
      (fun d ↦ ℓ d) (Set.toFinite _) ⟨d, hd⟩
    refine hd ((hedge d).symm.trans ?_)
    cases h : M.closureSucc ℓ A d with
    | none =>
      exact hvertex (by rw [closureCell_false_of_eq_none h, closureCell_false_of_eq_none hd₀,
        hface d d.property d₀ h₀])
    | some j =>
      have hj := mem_of_closureSucc_eq_some h
      rw [hvertex (y := (⟨j, hj⟩, true)) (closureCell_false_of_eq_some h)]
      by_contra hne
      have hle : ℓ d ≤ ℓ j := hmin ⟨j, hj⟩ hne
      have := label_eq_of_closureSucc_eq_some h
      omega
  have hall' (x : A × Bool) : c x = c (⟨d₀, h₀⟩, false) := by
    obtain ⟨d, _ | _⟩ := x
    · rw [hedge, hall]
    · exact hall d
  refine Q.isConnected_iff.2 ⟨⟨(⟨d₀, h₀⟩, false)⟩,
    (MulAction.pretransitive_iff_subsingleton_quotient _ _).2 ⟨Quotient.ind₂ fun x y ↦ ?_⟩⟩
  exact (hall' x).trans (hall' y).symm

end Finite

end CombinatorialMap

end TauCeti
