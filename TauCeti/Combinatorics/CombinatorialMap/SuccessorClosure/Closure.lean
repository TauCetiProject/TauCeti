/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Successor
import TauCeti.Dynamics.Ergodic.InducedMap.PeriodicPts
import TauCeti.GroupTheory.Perm.Cycle.PeriodicOrbit
import TauCeti.Logic.Function.Iterate
import Mathlib.Logic.Equiv.Bool

/-!
# The closure of labelled corners

Let `T` be a combinatorial map on a type `D` of darts with an integer label `ℓ d` on every dart
`d` and a set `A` of *active* darts. The darts of the closure of `T` along `A` are `A × Bool`: every
active corner `d` has an arc, with the ends `(d, true)` and `(d, false)`, which the edge involution
exchanges. The definitions below make sense for every `T`, `ℓ` and `A`. The following geometric
description of them assumes that `D` is finite and that `A` is stable under `σ`.

The arc of an active corner `d` goes from the corner `d`, where its end `(d, true)` is, to the
successor `T.closureSucc ℓ A d`, or to an extra vertex of the face of `d` when there is no
successor; its end `(d, false)` is there. At an active corner `j`, the rotation `closureRotation`
lists the arriving ends `(i, false)` of the corners `i` with successor `j`, by increasing contour
distance from `i` to `j`, then the departing end `(j, true)`; these are the ends of the arcs of the
corners in `closureCornerSet ℓ A j`. The rotation concatenates these slices along the `σ`-orbits of
active corners. For each face of `T` that has active corners without successor, there is an extra
vertex of that face, around which the rotation lists the ends `(i, false)` of these corners in
decreasing contour order; when `T` has one face, as for a tree, and `A` is nonempty, this is a
single vertex `v*`.

When moreover `T` is a plane tree and the labels satisfy the unit-drop condition
`TauCeti.CombinatorialMap.IsUnitDrop`, as for labelled trees and mobiles, the arcs can be drawn
without crossings, and these are the cyclic orders of the planar closure of
Cori–Vauquelin–Schaeffer and Bouttier–Di Francesco–Guitter. Without the unit-drop condition arcs can
cross. Planarity is not proved here.

For every finite map and every `σ`-stable set of active corners, the closure rotation is a
permutation of `A × Bool`, so the closed map `TauCeti.CombinatorialMap.closureMap` exists. This
does not need the unit-drop condition. The case with all corners active is
`bijective_closureRotation_tree`.

## Main definitions

* `TauCeti.CombinatorialMap.closureArrivals`: the active corners whose successor is a given
  corner.
* `TauCeti.CombinatorialMap.closureCornerSet`, `TauCeti.CombinatorialMap.closureTarget`: a given
  corner together with its arrivals, and the first-return step to this set read as a dart of the
  closure.
* `TauCeti.CombinatorialMap.closureCorner`: the corner at which a dart of the closure sits.
* `TauCeti.CombinatorialMap.closureRotation`, `TauCeti.CombinatorialMap.closureMap`: the rotation
  and the combinatorial map of the closure; the edge involution exchanges the two ends of an arc.

## Main statements

* `TauCeti.CombinatorialMap.closureRotation_true_of_notMem`,
  `TauCeti.CombinatorialMap.closureRotation_true_of_mem`,
  `TauCeti.CombinatorialMap.closureRotation_false_of_closureSucc_eq_some`,
  `TauCeti.CombinatorialMap.closureRotation_false_of_closureSucc_eq_none`: the values of the
  closure rotation in the four cases.
* `TauCeti.CombinatorialMap.exists_closureRotation_false_eq_of_closureSucc_eq_none`: the rotation
  around an extra vertex stays among the corners without successor of one face.
* `TauCeti.CombinatorialMap.closureTarget_of_closureSucc_eq_some`,
  `TauCeti.CombinatorialMap.closureRotation_false_of_iterate_facePerm_eq`,
  `TauCeti.CombinatorialMap.IsUnitDrop.closureRotation_false_of_iterate_facePerm_eq`,
  `TauCeti.CombinatorialMap.IsUnitDrop.closureTarget_of_iterate_facePerm_eq`,
  `TauCeti.CombinatorialMap.IsUnitDrop.closureTarget_of_label_le`: values of the closure rotation
  and of closure targets that are read off the labels along a face, the last three under the
  unit-drop condition.
* `TauCeti.CombinatorialMap.closureCorner_closureTarget`,
  `TauCeti.CombinatorialMap.closureCorner_closureRotation_true_of_mem`,
  `TauCeti.CombinatorialMap.closureCorner_closureRotation_false`: the corners at which a closure
  target and the images of the closure rotation sit.
* `TauCeti.CombinatorialMap.closureTarget_injective`: different positions of the closure corner set
  of a corner on a finite face have different closure targets.
* `TauCeti.CombinatorialMap.σ_mem_iff_of_surjective_closureRotation`: if the active corners are
  `σ`-stable and the closure rotation is surjective, then `σ⁻¹` also preserves the active corners.
* `TauCeti.CombinatorialMap.bijective_closureRotation`,
  `TauCeti.CombinatorialMap.bijective_closureRotation_tree`: the closure rotation is a permutation
  for a finite map with a `σ`-stable set of active corners, and for a finite map with all corners
  active.
* `TauCeti.CombinatorialMap.closureMap_σ_apply`,
  `TauCeti.CombinatorialMap.closureMap_α_apply`,
  `TauCeti.CombinatorialMap.edgeCount_closureMap`: the rotation, edge involution and number of
  edges of the closed map.
* `TauCeti.CombinatorialMap.exists_faceOf_closureMap_false_eq`: every face of the closed map of
  finitely many active corners contains an arriving end.

## References

* J.-F. Le Gall and G. Miermont, *Scaling limits of random trees and planar maps*, Clay Math.
  Proc. 15 (2012), §5.4.2; pp. 31–32 of arXiv:1101.4856v2.
* S. Janson and S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*,
  Ann. Probab. 43 (2015), (2.2); p. 7 of arXiv:1212.5072v2.
* C. Marzouk, *Scaling limits of random bipartite planar maps with a prescribed degree sequence*,
  Random Structures Algorithms 53 (2018), §2.3; p. 7 of arXiv:1612.08618v2.
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (T : CombinatorialMap D) (ℓ : D → ℤ) (A : Set D)

/-! ### The closure corner set of a corner -/

/-- The active corners whose successor is the corner `j`. -/
def closureArrivals (j : D) : Set D :=
  {i | i ∈ A ∧ T.closureSucc ℓ A i = some j}

/-- A corner is an arrival at `j` exactly when it is active and `j` is its successor. -/
@[simp]
theorem mem_closureArrivals_iff {i j : D} :
    i ∈ T.closureArrivals ℓ A j ↔ i ∈ A ∧ T.closureSucc ℓ A i = some j :=
  Iff.rfl

/-- Every arrival at `j` is active. -/
theorem closureArrivals_subset (j : D) : T.closureArrivals ℓ A j ⊆ A :=
  fun _ h ↦ ((mem_closureArrivals_iff (T := T) (ℓ := ℓ) (A := A)).mp h).1

/-- The closure corner set of a corner `j`: the corner `j` inserted into the set of its arrivals,
the active corners whose successor is `j`. If `j` is not active, it has no arrivals and this set
is `{j}`.

On a finite map with `σ`-stable active corners, the closure corner set of an active corner `j`
consists of the corners whose arcs have an end at `j`, and it is the slice of the rotation at the
single corner `j`, while a vertex of `T` with active corners collects the slices of all corners in
its `σ`-orbit. -/
def closureCornerSet (j : D) : Set D := insert j (T.closureArrivals ℓ A j)

/-- A corner is in the closure corner set of `j` exactly when it is `j` or it is active with
successor `j`. -/
@[simp]
theorem mem_closureCornerSet_iff {i j : D} :
    i ∈ T.closureCornerSet ℓ A j ↔
      i = j ∨ (i ∈ A ∧ T.closureSucc ℓ A i = some j) := by
  rw [closureCornerSet, mem_insert_iff, mem_closureArrivals_iff]

/-- The corner `j` is in its own closure corner set. -/
theorem self_mem_closureCornerSet (j : D) : j ∈ T.closureCornerSet ℓ A j :=
  (mem_closureCornerSet_iff (T := T) (ℓ := ℓ) (A := A)).mpr (Or.inl rfl)

/-- An active corner whose successor is `j` is in the closure corner set of `j`. -/
theorem mem_closureCornerSet_of_closureSucc {i j : D} (hi : i ∈ A)
    (h : T.closureSucc ℓ A i = some j) : i ∈ T.closureCornerSet ℓ A j :=
  (mem_closureCornerSet_iff (T := T) (ℓ := ℓ) (A := A)).mpr (Or.inr ⟨hi, h⟩)

/-- If the first return under `φ⁻¹` of a corner of the closure corner set of `j` is not `j`, then
this first return is an active corner whose successor is `j`. -/
theorem inducedMap_mem_closureArrivals_of_ne {j : D} {x : T.closureCornerSet ℓ A j}
    (hy : inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x.val ≠ j) :
    inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x.val ∈
      T.closureArrivals ℓ A j := by
  have hyS : inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x.val ∈
      T.closureCornerSet ℓ A j :=
    mapsTo_inducedMap T.facePerm.symm _ x.property
  rcases (mem_closureCornerSet_iff (T := T) (ℓ := ℓ) (A := A)).mp hyS with h | h
  · exact absurd h hy
  · exact (mem_closureArrivals_iff (T := T) (ℓ := ℓ) (A := A)).mpr h

/-- The value at `x` of the first-return map of `φ⁻¹` to the closure corner set of `j`, read as a
dart of the closure: `(j, true)` if this value is `j`, and `(y, false)` if it is another corner
`y`. -/
noncomputable def closureTarget (j : D) (hj : j ∈ A) (x : T.closureCornerSet ℓ A j) :
    A × Bool := by
  classical
  exact
    let y := inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x.val
    if hy : y = j then (⟨j, hj⟩, true)
    else
      (⟨y, T.closureArrivals_subset ℓ A j
        (inducedMap_mem_closureArrivals_of_ne T ℓ A hy)⟩, false)

/-- When the first-return map of `φ⁻¹` sends `x` to `j`, the closure target is the departing end
`(j, true)`. -/
@[simp]
theorem closureTarget_of_eq {j : D} (hj : j ∈ A) (x : T.closureCornerSet ℓ A j)
    (hy : inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x.val = j) :
    closureTarget T ℓ A j hj x = (⟨j, hj⟩, true) := by
  simp [closureTarget, hy]

/-- When the first-return map of `φ⁻¹` sends `x` to another corner `y`, the closure target is
the arriving end `(y, false)`. -/
@[simp]
theorem closureTarget_of_ne {j : D} (hj : j ∈ A) (x : T.closureCornerSet ℓ A j)
    (hy : inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x.val ≠ j) :
    closureTarget T ℓ A j hj x =
      (⟨inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x.val,
        T.closureArrivals_subset ℓ A j
          (inducedMap_mem_closureArrivals_of_ne T ℓ A hy)⟩, false) := by
  simp [closureTarget, hy]

/-- The first-return map of `φ⁻¹` to the closure corner set of `j` sends `x` to the first component
of the closure target of `x`, that is to `j` for the target `(j, true)` and to `y` for a target
`(y, false)`. -/
theorem inducedMap_eq_closureTarget_fst {j : D} (hj : j ∈ A) (x : T.closureCornerSet ℓ A j) :
    inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x.val =
      (closureTarget T ℓ A j hj x).1.val := by
  by_cases hy : inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x.val = j
  · rw [closureTarget_of_eq T ℓ A hj x hy]
    simpa using hy
  · rw [closureTarget_of_ne T ℓ A hj x hy]

/-- If the face of `j` is finite, different positions of the closure corner set of `j` have
different closure targets. -/
theorem closureTarget_injective {j : D} (hj : j ∈ A) (hjφ : j ∈ periodicPts T.facePerm) :
    Injective (closureTarget T ℓ A j hj) := by
  -- All corners of the closure corner set are in the face of `j`, so they are periodic.
  have hS : T.closureCornerSet ℓ A j ⊆ periodicPts T.facePerm.symm := by
    intro x hx
    have hjx : T.facePerm.SameCycle j x := by
      obtain rfl | ⟨-, hx⟩ := (mem_closureCornerSet_iff (T := T) (ℓ := ℓ) (A := A)).1 hx
      · exact .refl _ _
      · exact T.faceOf_eq_faceOf_iff.1 (faceOf_eq_of_closureSucc_eq_some hx)
    rwa [← minimalPeriod_pos_iff_mem_periodicPts, Perm.minimalPeriod_symm, ← hjx.minimalPeriod_eq,
      minimalPeriod_pos_iff_mem_periodicPts]
  exact fun x y h ↦ Subtype.ext <|
    (bijOn_inducedMap_of_subset_periodicPts hS).injOn x.property y.property <| by
      rw [inducedMap_eq_closureTarget_fst T ℓ A hj, h, ← inducedMap_eq_closureTarget_fst]

/-! ### The corner of a dart -/

/-- The corner at which a dart of the closure sits: a departing end `(d, true)` sits at the active
corner `d`, an arriving end `(d, false)` sits at the successor of `d`, and an arriving end with no
successor sits at an extra vertex. -/
noncomputable def closureCorner (r : A × Bool) : Option D :=
  if r.2 then some r.1.val else T.closureSucc ℓ A r.1.val

/-- A departing end `(d, true)` sits at the active corner `d`. -/
@[simp]
theorem closureCorner_true (d : A) : T.closureCorner ℓ A (d, true) = some d.val := by
  simp [closureCorner]

/-- An arriving end `(d, false)` sits at the successor of `d`, or at an extra vertex when `d` has
no successor. -/
@[simp]
theorem closureCorner_false (d : A) :
    T.closureCorner ℓ A (d, false) = T.closureSucc ℓ A d.val := by
  simp [closureCorner]

/-- The closure target of any position of the closure corner set of `j` sits at the corner `j`. -/
@[simp]
theorem closureCorner_closureTarget {j : D} (hj : j ∈ A)
    (x : T.closureCornerSet ℓ A j) :
    T.closureCorner ℓ A (closureTarget T ℓ A j hj x) = some j := by
  by_cases hy : inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x.val = j
  · rw [closureTarget_of_eq T ℓ A hj x hy, closureCorner_true]
  · rw [closureTarget_of_ne T ℓ A hj x hy, closureCorner_false]
    exact ((mem_closureArrivals_iff (T := T) (ℓ := ℓ) (A := A)).mp
      (inducedMap_mem_closureArrivals_of_ne T ℓ A hy)).2

/-! ### The closure rotation -/

/-- The rotation of the closed map on the darts `(d, true)` and `(d, false)` of its arcs: `true`
is the end at the active corner `d`, and `false` the end at its successor, or at an extra vertex
when `d` has no successor.

At a departing end `(d, true)` it uses the closure corner set of `σ d`, at the position `σ d`, if
`σ d` is active, and otherwise fixes `(d, true)` (a junk value that does not occur when `A` is
`σ`-stable); at an arriving end `(d, false)` with successor `j` it uses the closure corner set of
`j`; and at an arriving end without successor it is the first return of `φ⁻¹` to the active
corners without successor, which on a finite map turns around the extra vertex of its face. -/
noncomputable def closureRotation (p : A × Bool) : A × Bool := by
  classical
  exact match p with
  | (d, true) =>
      if hσ : T.σ d.val ∈ A then
        closureTarget T ℓ A (T.σ d.val) hσ
          ⟨T.σ d.val, self_mem_closureCornerSet T ℓ A (T.σ d.val)⟩
      else (d, true)
  | (d, false) =>
      match hsucc : T.closureSucc ℓ A d.val with
      | some j =>
          closureTarget T ℓ A j (mem_of_closureSucc_eq_some hsucc)
            ⟨d.val, mem_closureCornerSet_of_closureSucc T ℓ A d.property hsucc⟩
      | none =>
          (⟨inducedMap T.facePerm.symm {x | x ∈ A ∧ T.closureSucc ℓ A x = none} d.val,
            (mapsTo_inducedMap T.facePerm.symm
              {x | x ∈ A ∧ T.closureSucc ℓ A x = none} ⟨d.property, hsucc⟩).1⟩, false)

/-- If the next corner `σ d` is not active, the departing end `(d, true)` is fixed by the closure
rotation. -/
@[simp]
theorem closureRotation_true_of_notMem {d : A} (hσ : T.σ d.val ∉ A) :
    T.closureRotation ℓ A (d, true) = (d, true) := by
  simp [closureRotation, hσ]

/-- If the next corner `σ d` is active, the departing end `(d, true)` rotates by the closure
target of the closure corner set of `σ d` at its own position. -/
@[simp]
theorem closureRotation_true_of_mem {d : A} (hσ : T.σ d.val ∈ A) :
    T.closureRotation ℓ A (d, true) =
      closureTarget T ℓ A (T.σ d.val) hσ
        ⟨T.σ d.val, self_mem_closureCornerSet T ℓ A (T.σ d.val)⟩ := by
  simp [closureRotation, hσ]

/-- An arriving end `(i, false)` with successor `j` rotates by the closure target of the closure
corner set of `j` at the position of `i`. -/
@[simp]
theorem closureRotation_false_of_closureSucc_eq_some {i : A} {j : D}
    (hsucc : T.closureSucc ℓ A i.val = some j) :
    T.closureRotation ℓ A (i, false) =
      closureTarget T ℓ A j (mem_of_closureSucc_eq_some hsucc)
        ⟨i.val, mem_closureCornerSet_of_closureSucc T ℓ A i.property hsucc⟩ := by
  simp only [closureRotation]
  split
  · rename_i j' heq
    have hj : j' = j := Option.some.inj (heq.symm.trans hsucc)
    subst hj
    simp
  · rename_i heq
    rw [heq] at hsucc
    cases hsucc

/-- An arriving end `(i, false)` of a corner without successor rotates to the first return of
`φ⁻¹` to the active corners without successor. -/
@[simp]
theorem closureRotation_false_of_closureSucc_eq_none {i : A}
    (hnone : T.closureSucc ℓ A i.val = none) :
    T.closureRotation ℓ A (i, false) =
      (⟨inducedMap T.facePerm.symm {x | x ∈ A ∧ T.closureSucc ℓ A x = none} i.val,
        (mapsTo_inducedMap T.facePerm.symm
          {x | x ∈ A ∧ T.closureSucc ℓ A x = none} ⟨i.property, hnone⟩).1⟩, false) := by
  simp only [closureRotation]
  split
  · rename_i j' heq
    rw [heq] at hnone
    cases hnone
  · rfl

/-- The rotation sends the arriving end of a corner without successor to the arriving end of a
corner without successor of the same face. -/
theorem exists_closureRotation_false_eq_of_closureSucc_eq_none {i : A}
    (hi : T.closureSucc ℓ A i.val = none) :
    ∃ i' : A, T.closureRotation ℓ A (i, false) = (i', false) ∧
      T.closureSucc ℓ A i'.val = none ∧ T.faceOf i'.val = T.faceOf i.val := by
  have hmem := mapsTo_inducedMap T.facePerm.symm {x | x ∈ A ∧ T.closureSucc ℓ A x = none}
    ⟨i.property, hi⟩
  exact ⟨⟨_, hmem.1⟩, closureRotation_false_of_closureSucc_eq_none T ℓ A hi, hmem.2,
    apply_inducedMap_of_comp_eq T.faceOf_facePerm_symm _ _⟩

/-- A departing end whose next corner `σ d` is active sits at the active corner `σ d` after the
rotation. -/
theorem closureCorner_closureRotation_true_of_mem {d : A} (hσ : T.σ d.val ∈ A) :
    T.closureCorner ℓ A (T.closureRotation ℓ A (d, true)) = some (T.σ d.val) := by
  rw [closureRotation_true_of_mem T ℓ A hσ]
  exact closureCorner_closureTarget T ℓ A hσ _

/-- The image of an arriving end `(i, false)` under the rotation sits at the successor of `i`, or at
an extra vertex when `i` has no successor. So the rotation preserves the value of `closureCorner` at
an arriving end. -/
@[simp]
theorem closureCorner_closureRotation_false (i : A) :
    T.closureCorner ℓ A (T.closureRotation ℓ A (i, false)) = T.closureSucc ℓ A i.val := by
  cases h : T.closureSucc ℓ A i.val with
  | none =>
      rw [closureRotation_false_of_closureSucc_eq_none T ℓ A h, closureCorner_false]
      exact (mapsTo_inducedMap T.facePerm.symm {x | x ∈ A ∧ T.closureSucc ℓ A x = none}
        ⟨i.property, h⟩).2
  | some j =>
      rw [closureRotation_false_of_closureSucc_eq_some T ℓ A h, closureCorner_closureTarget]

/-- If the rotation of `T` maps the active corners to active corners and the closure rotation is
surjective, then a corner `d` is active exactly when `σ d` is active. -/
theorem σ_mem_iff_of_surjective_closureRotation (hA : ∀ d ∈ A, T.σ d ∈ A)
    (h : Surjective (T.closureRotation ℓ A)) {d : D} : T.σ d ∈ A ↔ d ∈ A := by
  refine ⟨fun hj ↦ ?_, hA d⟩
  by_contra hd
  -- Only arriving ends can rotate to a dart at the corner `σ d`.
  have key (p : A × Bool) (hp : T.closureCorner ℓ A p = some (T.σ d)) :
      ∃ i : T.closureCornerSet ℓ A (T.σ d), i.val ≠ T.σ d ∧ closureTarget T ℓ A _ hj i = p := by
    obtain ⟨⟨i, _ | _⟩, rfl⟩ := h p
    · rw [closureCorner_closureRotation_false] at hp
      exact ⟨⟨i, mem_closureCornerSet_of_closureSucc T ℓ A i.property hp⟩,
        fun hi ↦ closureSucc_ne_some_self (hi ▸ hp),
        (closureRotation_false_of_closureSucc_eq_some T ℓ A hp).symm⟩
    · rw [closureCorner_closureRotation_true_of_mem T ℓ A (hA i i.property),
        Option.some.injEq, T.σ.apply_eq_iff_eq] at hp
      exact absurd i.property (hp ▸ hd)
  -- The departing end is such a dart, so the face of `σ d` is finite.
  have hφ : T.σ d ∈ periodicPts T.facePerm := by
    obtain ⟨i, hi, hip⟩ := key (⟨_, hj⟩, true) (closureCorner_true T ℓ A _)
    have hsucc :=
      ((mem_closureCornerSet_iff (T := T) (ℓ := ℓ) (A := A)).1 i.property).resolve_left hi
    obtain ⟨n, hn, hni, -⟩ := closureSucc_eq_some_iff.1 hsucc.2
    have hret := inducedMap_eq_closureTarget_fst T ℓ A hj i
    rw [hip, inducedMap_def] at hret
    set m := (positiveReturnTime T.facePerm.symm (T.closureCornerSet ℓ A (T.σ d)) i.val).toNat
    have hmi : T.facePerm^[m] (T.σ d) = i :=
      (congrArg T.facePerm^[m] hret).symm.trans
        (RightInverse.iterate T.facePerm.apply_symm_apply m i.val)
    refine mk_mem_periodicPts (n := n + m) (by omega) ?_
    rw [IsPeriodicPt, IsFixedPt, iterate_add_apply, hmi, hni]
  -- Hence the closure target of the corner `σ d` itself comes from no other position.
  obtain ⟨i, hi, hip⟩ := key _ (closureCorner_closureTarget T ℓ A hj
    ⟨T.σ d, self_mem_closureCornerSet T ℓ A _⟩)
  exact hi (congrArg Subtype.val (closureTarget_injective T ℓ A hj hφ hip))

section Values

variable {T ℓ A}

/-- If a permutation `φ` leads from a point `y` of `S` to `x = φⁿ y`, `n > 0`, without visiting `S`
strictly in between, then the first return of `φ⁻¹` from `x` to `S` is `y`. -/
private theorem inducedMap_symm_eq_of_iterate_eq {X : Type*} {φ : Perm X} {S : Set X} {x y : X}
    {n : ℕ} (hn : 0 < n) (hyx : φ^[n] y = x) (hy : y ∈ S)
    (hno : ∀ k, 0 < k → k < n → φ^[k] y ∉ S) : inducedMap φ.symm S x = y := by
  have hback {i : ℕ} (hi : i ≤ n) : φ.symm^[i] x = φ^[n - i] y := by
    rw [← hyx, φ.leftInverse_symm.iterate_iterate_of_le hi]
  have hxy : φ.symm^[n] x = y := by simpa using hback le_rfl
  rw [← hxy]
  refine inducedMap_eq_iterate_of_first_return hn (hxy ▸ hy) fun i hi hin ↦ ?_
  rw [hback hin.le]
  exact hno _ (by omega) (by omega)

/-- Let `y` be an active corner with successor `j`, and let `x = φⁿ y`, `n > 0`, be `j` or another
active corner with successor `j`. If there is no such corner strictly between `y` and `x`, then the
closure target of `x` is the arriving end `(y, false)`. -/
theorem closureTarget_of_closureSucc_eq_some {j : D} (hj : j ∈ A) {x : T.closureCornerSet ℓ A j}
    {y : A} {n : ℕ} (hn : 0 < n) (hyx : T.facePerm^[n] y = x) (hy : T.closureSucc ℓ A y = some j)
    (hno : ∀ k, 0 < k → k < n → T.facePerm^[k] y ∉ T.closureCornerSet ℓ A j) :
    T.closureTarget ℓ A j hj x = (y, false) := by
  have hret : inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x = y :=
    inducedMap_symm_eq_of_iterate_eq hn hyx
      (T.mem_closureCornerSet_of_closureSucc ℓ A y.property hy) hno
  have hne : (y : D) ≠ j := fun h ↦ closureSucc_ne_some_self (hy.trans (by rw [h]))
  rw [closureTarget_of_ne T ℓ A _ _ (hret.trans_ne hne)]
  exact Prod.ext (Subtype.ext hret) rfl

/-- Let `y` and `x = φⁿ y`, `n > 0`, be active corners with the same label `m`. If no active corner
strictly between them has the label `m - 1` or the successor of `x` (or no successor, if `x` has
none), then the closure rotation sends the arriving end `(x, false)` to `(y, false)`. -/
theorem closureRotation_false_of_iterate_facePerm_eq {x y : A} {n : ℕ} (hn : 0 < n)
    (hyx : T.facePerm^[n] y = x) (hxy : ℓ x = ℓ y)
    (hno : ∀ k, 0 < k → k < n → T.facePerm^[k] y ∈ A → ℓ (T.facePerm^[k] y) ≠ ℓ x - 1 ∧
      T.closureSucc ℓ A (T.facePerm^[k] y) ≠ T.closureSucc ℓ A x) :
    T.closureRotation ℓ A (x, false) = (y, false) := by
  have hs : T.closureSucc ℓ A y = T.closureSucc ℓ A x := by
    rw [← hyx, closureSucc_iterate_facePerm (hyx ▸ hxy) fun k hk hkn hkA ↦ ?_]
    exact hxy ▸ (hno k hk hkn hkA).1
  cases hx : T.closureSucc ℓ A x with
  | some j =>
    rw [closureRotation_false_of_closureSucc_eq_some T ℓ A hx]
    refine closureTarget_of_closureSucc_eq_some _ hn hyx (hs.trans hx) fun k hk hkn hkS ↦ ?_
    obtain hkj | ⟨hkA, hkj⟩ := (T.mem_closureCornerSet_iff ℓ A).1 hkS
    · refine (hno k hk hkn (hkj ▸ mem_of_closureSucc_eq_some hx)).1 ?_
      rw [hkj, label_eq_of_closureSucc_eq_some hx]
    · exact (hno k hk hkn hkA).2 (hkj.trans hx.symm)
  | none =>
    have hret : inducedMap T.facePerm.symm {d | d ∈ A ∧ T.closureSucc ℓ A d = none} x = y :=
      inducedMap_symm_eq_of_iterate_eq hn hyx ⟨y.property, hs.trans hx⟩
        fun k hk hkn ⟨hkA, hknone⟩ ↦ (hno k hk hkn hkA).2 (hknone.trans hx.symm)
    rw [closureRotation_false_of_closureSucc_eq_none T ℓ A hx]
    exact Prod.ext (Subtype.ext hret) rfl

namespace IsUnitDrop

/-- Under the unit-drop condition, let `x = φⁿ y`, `n > 0`, be `j`, or an active corner with
successor `j`, in a finite face, and let `y` be an active corner whose label is at most `ℓ j`. If no
active corner strictly between `y` and `x` has the label `ℓ j + 1`, then the closure target of `x`
is the departing end `(j, true)`: going back along the face from `x`, no corner with successor `j`
comes before `j`. -/
theorem closureTarget_of_iterate_facePerm_eq (hT : T.IsUnitDrop ℓ A) {j : D} (hj : j ∈ A)
    {x : T.closureCornerSet ℓ A j} (hxφ : (x : D) ≠ j → (x : D) ∈ periodicPts T.facePerm)
    {y : D} {n : ℕ} (hn : 0 < n) (hyx : T.facePerm^[n] y = x) (hyA : y ∈ A) (hyj : ℓ y ≤ ℓ j)
    (hno : ∀ k, 0 < k → k < n → T.facePerm^[k] y ∈ A → ℓ (T.facePerm^[k] y) ≠ ℓ j + 1) :
    T.closureTarget ℓ A j hj x = (⟨j, hj⟩, true) := by
  refine closureTarget_of_eq T ℓ A hj x (by_contra fun hne ↦ ?_)
  obtain ⟨hzA, hz⟩ := (T.mem_closureArrivals_iff ℓ A).1
    (inducedMap_mem_closureArrivals_of_ne T ℓ A hne)
  -- The corner `x` returns to the corner set: this holds by periodicity if `x ≠ j`, and `j` is its
  -- own first return if it does not return.
  have hret : positiveReturnTime T.facePerm.symm (T.closureCornerSet ℓ A j) x ≠ ⊤ := fun htop ↦ by
    obtain ⟨n, hn, hper⟩ := hxφ fun hxj ↦
      hne ((inducedMap_eq_self_of_positiveReturnTime_eq_top htop).trans hxj)
    exact positiveReturnTime_ne_top_of_mem_periodicPts
      ⟨n, hn, hper.to_leftInverse (T.facePerm.leftInverse_symm.iterate n)⟩ x.property htop
  obtain ⟨m, hm, hxz, -, hfirst⟩ :=
    nextVisit_eq_some_iff.1 (nextVisit_eq_some_inducedMap hret)
  set z := inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x
  have hzx : T.facePerm^[m] z = x := by rw [← hxz, iterate_apply_iterate_symm_apply]
  have hback {i : ℕ} (hi : i ≤ m) : T.facePerm.symm^[i] x = T.facePerm^[m - i] z := by
    rw [← hzx, T.facePerm.leftInverse_symm.iterate_iterate_of_le hi]
  have hℓj := label_eq_of_closureSucc_eq_some hz
  obtain hmn | hnm := lt_or_ge m n
  · -- The corner `z` comes strictly between `y` and `x`, and its label is `ℓ j + 1`.
    have hyz : T.facePerm^[n - m] y = z := by
      rw [← hxz, ← hyx, T.facePerm.leftInverse_symm.iterate_iterate_of_le hmn.le]
    exact hno (n - m) (by omega) (by omega) (hyz ▸ hzA) (by rw [hyz]; omega)
  · -- The corner `z` meets `y`, with a label smaller than `ℓ z`, not later than `x`.
    have hzy : T.facePerm^[m - n] z = y := by
      rw [← hback hnm, ← hyx, T.facePerm.leftInverse_symm.iterate]
    -- By the unit-drop condition, `j` is the first active corner after `z` with a smaller label.
    obtain ⟨t, ht, htj, -, hlt⟩ :=
      nextVisit_eq_some_iff.1 ((hT.closureSucc_eq_nextVisit_lt hzA).symm.trans hz)
    obtain hmn | hmn := (m - n).eq_zero_or_pos
    · rw [hmn, iterate_zero_apply] at hzy
      rw [← hzy] at hyj
      omega
    have htm : t ≤ m - n := by
      by_contra! h
      exact hlt (m - n) hmn h (hzy.symm ▸ ⟨hyA, by omega⟩)
    -- So `j` comes before the first return `z`.
    refine hfirst (m - t) (by omega) (by omega) ?_
    rw [hback (m.sub_le t), Nat.sub_sub_self (by omega), htj]
    exact T.self_mem_closureCornerSet ℓ A j

/-- Under the unit-drop condition, let `x` be `j`, or an active corner with successor `j` in a
finite face. If the corner `φ⁻¹ x` is active and its label is at most `ℓ j`, then the closure target
of `x` is the departing end `(j, true)`: going back along the face from `x`, no corner with
successor `j` comes before `j`. -/
theorem closureTarget_of_label_le (hT : T.IsUnitDrop ℓ A) {j : D} (hj : j ∈ A)
    {x : T.closureCornerSet ℓ A j} (hxφ : (x : D) ≠ j → (x : D) ∈ periodicPts T.facePerm)
    (hx : T.facePerm.symm x ∈ A)
    (hℓ : ℓ (T.facePerm.symm x) ≤ ℓ j) : T.closureTarget ℓ A j hj x = (⟨j, hj⟩, true) :=
  hT.closureTarget_of_iterate_facePerm_eq hj hxφ one_pos (T.facePerm.apply_symm_apply _) hx hℓ
    fun _ _ _ ↦ by omega

/-- Under the unit-drop condition, let `y` and `x = φⁿ y`, `n > 0`, be active corners with the same
label. If the labels of the active corners strictly between them are greater than this label, then
the closure rotation sends the arriving end `(x, false)` to `(y, false)`. -/
theorem closureRotation_false_of_iterate_facePerm_eq (hT : T.IsUnitDrop ℓ A) {x y : A} {n : ℕ}
    (hn : 0 < n) (hyx : T.facePerm^[n] y = x) (hxy : ℓ x = ℓ y)
    (hℓ : ∀ k, 0 < k → k < n → T.facePerm^[k] y ∈ A → ℓ x < ℓ (T.facePerm^[k] y)) :
    T.closureRotation ℓ A (x, false) = (y, false) := by
  refine CombinatorialMap.closureRotation_false_of_iterate_facePerm_eq hn hyx hxy
    fun k hk hkn hkA ↦ ?_
  have hlt := hℓ k hk hkn hkA
  refine ⟨by omega, fun hs ↦ ?_⟩
  cases hx : T.closureSucc ℓ A x with
  | some j =>
    have := label_eq_of_closureSucc_eq_some hx
    have := label_eq_of_closureSucc_eq_some (hs.trans hx)
    omega
  | none =>
    -- The label of `x` is smaller than that of this corner, so this corner has a successor.
    have hkx : T.facePerm^[n - k] (T.facePerm^[k] y) = x := by
      rw [← iterate_add_apply, Nat.sub_add_cancel hkn.le, hyx]
    exact nextVisit_eq_none_iff.1
      ((hT.closureSucc_eq_nextVisit_lt hkA).symm.trans (hs.trans hx)) (n - k) (by omega)
      (hkx.symm ▸ ⟨x.property, hlt⟩)

end IsUnitDrop

end Values

/-! ### The closed map -/

/-- **The closure** of a labelled map along its active corners: one edge per active corner, from
the corner to its successor, or to an extra vertex when it has none. The proof that the closure
rotation is a permutation is passed as the argument `h`. -/
noncomputable def closureMap (h : Bijective (T.closureRotation ℓ A)) :
    CombinatorialMap (A × Bool) where
  σ := Equiv.ofBijective _ h
  α := Equiv.prodCongr (Equiv.refl A) Equiv.boolNot
  α_involutive p := by
    obtain ⟨x, b⟩ := p
    cases b <;> simp [Equiv.prodCongr, Equiv.boolNot]
  α_free p hp := by
    obtain ⟨x, b⟩ := p
    cases b <;> simp [Equiv.prodCongr, Equiv.boolNot] at hp

/-- The rotation of the closed map is `closureRotation`. -/
@[simp]
theorem closureMap_σ_apply (h : Bijective (T.closureRotation ℓ A)) (p) :
    (T.closureMap ℓ A h).σ p = T.closureRotation ℓ A p :=
  Equiv.ofBijective_apply _ h p

/-- The edge involution of the closed map exchanges the two ends of each arc. -/
@[simp]
theorem closureMap_α_apply (h : Bijective (T.closureRotation ℓ A)) (p) :
    (T.closureMap ℓ A h).α p = (p.1, !p.2) := by
  obtain ⟨x, b⟩ := p
  cases b <;> simp [closureMap, Equiv.prodCongr, Equiv.boolNot]

/-- The face permutation of the closed map exchanges the two ends of an arc, then rotates. -/
theorem facePerm_closureMap_apply (h : Bijective (T.closureRotation ℓ A)) (d : A) (b : Bool) :
    (T.closureMap ℓ A h).facePerm (d, b) = T.closureRotation ℓ A (d, !b) := by
  rw [facePerm_apply, closureMap_α_apply, closureMap_σ_apply]

variable {T ℓ A} in
/-- Every face of the closed map of finitely many active corners contains an arriving end. -/
theorem exists_faceOf_closureMap_false_eq [Finite A] (h : Bijective (T.closureRotation ℓ A))
    (f : (T.closureMap ℓ A h).Face) : ∃ d, (T.closureMap ℓ A h).faceOf (d, false) = f := by
  obtain ⟨⟨d, _ | _⟩, rfl⟩ := faceOf_surjective _ f
  · exact ⟨d, rfl⟩
  · -- Along the boundary, departing ends follow the successors, so their labels go down.
    have hwf : WellFounded fun a b : A ↦ ℓ a < ℓ b := Finite.wellFounded_of_trans_of_irrefl _
    induction d using hwf.induction with
    | _ d ih =>
      rw [← faceOf_facePerm, facePerm_closureMap_apply, Bool.not_true]
      have hc := T.closureCorner_closureRotation_false ℓ A d
      generalize T.closureRotation ℓ A (d, false) = x at hc ⊢
      obtain ⟨e, _ | _⟩ := x
      · exact ⟨e, rfl⟩
      · rw [closureCorner_true] at hc
        exact ih e (by simp [label_eq_of_closureSucc_eq_some hc.symm])

/-- The closed map has one edge for each active corner. If `A` is infinite, both sides are `0`. -/
@[simp]
theorem edgeCount_closureMap (h : Bijective (T.closureRotation ℓ A)) :
    (T.closureMap ℓ A h).edgeCount = Nat.card A := by
  have h2 := (T.closureMap ℓ A h).two_mul_edgeCount
  have hcard : Nat.card (A × Bool) = 2 * Nat.card A := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  omega

/-! ### Bijectivity of the closure rotation -/

/-- On a finite map with `σ`-stable active corners, an arriving end never has the same image as a
departing end under the closure rotation. -/
private theorem closureRotation_true_ne_false [Finite D]
    (hA : ∀ d ∈ A, T.σ d ∈ A) {d e : A}
    (h : T.closureRotation ℓ A (d, true) = T.closureRotation ℓ A (e, false)) : False := by
  have hσ : T.σ d.val ∈ A := hA d.val d.property
  have hd := closureCorner_closureRotation_true_of_mem T ℓ A hσ
  have he := closureCorner_closureRotation_false T ℓ A e
  have hse : T.closureSucc ℓ A e.val = some (T.σ d.val) := by rw [← he, ← h, hd]
  rw [closureRotation_true_of_mem T ℓ A hσ,
    closureRotation_false_of_closureSucc_eq_some T ℓ A hse] at h
  have hpos : T.σ d.val = e.val := Subtype.mk.inj (closureTarget_injective T ℓ A hσ
    (T.facePerm.injective.mem_periodicPts _) h)
  exact T.closureSucc_ne_some_self (by rw [hse, hpos])

/-- Two arriving ends with equal images under the closure rotation are equal. -/
private theorem closureRotation_false_false_injective [Finite D]
    {d e : A} (h : T.closureRotation ℓ A (d, false) =
      T.closureRotation ℓ A (e, false)) : d = e := by
  have hsucc : T.closureSucc ℓ A d.val = T.closureSucc ℓ A e.val := by
    rw [← closureCorner_closureRotation_false T ℓ A d,
      ← closureCorner_closureRotation_false T ℓ A e, h]
  cases hs : T.closureSucc ℓ A d.val with
  | none =>
      have hse : T.closureSucc ℓ A e.val = none := by rw [← hsucc]; exact hs
      have hout := congrArg (fun r : A × Bool => r.1.val) h
      rw [closureRotation_false_of_closureSucc_eq_none T ℓ A hs,
        closureRotation_false_of_closureSucc_eq_none T ℓ A hse] at hout
      exact Subtype.ext <| (Perm.bijOn_inducedMap_of_finite T.facePerm.symm
        {x | x ∈ A ∧ T.closureSucc ℓ A x = none}).injOn
        ⟨d.property, hs⟩ ⟨e.property, hse⟩ hout
  | some j =>
      have hse : T.closureSucc ℓ A e.val = some j := by rw [← hsucc]; exact hs
      rw [closureRotation_false_of_closureSucc_eq_some T ℓ A hs,
        closureRotation_false_of_closureSucc_eq_some T ℓ A hse] at h
      exact Subtype.ext <| Subtype.mk.inj <|
        closureTarget_injective T ℓ A (mem_of_closureSucc_eq_some hs)
          (T.facePerm.injective.mem_periodicPts _) h

/-- Two departing ends with equal images under the closure rotation are equal. -/
private theorem closureRotation_true_true_injective
    (hA : ∀ d ∈ A, T.σ d ∈ A) {d e : A}
    (h : T.closureRotation ℓ A (d, true) = T.closureRotation ℓ A (e, true)) : d = e := by
  have hd := closureCorner_closureRotation_true_of_mem T ℓ A (hA d.val d.property)
  have he := closureCorner_closureRotation_true_of_mem T ℓ A (hA e.val e.property)
  have hused := congrArg (T.closureCorner ℓ A) h
  rw [hd, he] at hused
  exact Subtype.ext (T.σ.injective (Option.some.inj hused))

/-- **The closure rotation is injective** on a finite map when the active corners are closed under
the rotation. -/
private theorem closureRotation_injective [Finite D]
    (hA : ∀ d ∈ A, T.σ d ∈ A) : Injective (T.closureRotation ℓ A) := by
  rintro ⟨d, b⟩ ⟨e, c⟩ hpq
  cases b <;> cases c
  · exact Prod.ext (Subtype.ext (congrArg Subtype.val
      (closureRotation_false_false_injective T ℓ A hpq))) rfl
  · exact (closureRotation_true_ne_false T ℓ A hA hpq.symm).elim
  · exact (closureRotation_true_ne_false T ℓ A hA hpq).elim
  · exact Prod.ext (Subtype.ext (congrArg Subtype.val
      (closureRotation_true_true_injective T ℓ A hA hpq))) rfl

/-- **The closure rotation is bijective** on a finite map when the active corners are closed under
the rotation. -/
theorem bijective_closureRotation [Finite D] (hA : ∀ d ∈ A, T.σ d ∈ A) :
    Bijective (T.closureRotation ℓ A) :=
  Finite.injective_iff_bijective.mp (closureRotation_injective T ℓ A hA)

/-- **The closure rotation is bijective** on a finite map with all corners active. -/
theorem bijective_closureRotation_tree [Finite D] (T : CombinatorialMap D) (ℓ : D → ℤ) :
    Bijective (T.closureRotation ℓ univ) :=
  bijective_closureRotation T ℓ univ fun _ _ ↦ mem_univ _

end CombinatorialMap

end TauCeti
