/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Successor
import TauCeti.Dynamics.Ergodic.InducedMap.PeriodicPts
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
* `TauCeti.CombinatorialMap.closureCorner_closureTarget`,
  `TauCeti.CombinatorialMap.closureCorner_closureRotation_true_of_mem`,
  `TauCeti.CombinatorialMap.closureCorner_closureRotation_false`: the corners at which a closure
  target and the images of the closure rotation sit.
* `TauCeti.CombinatorialMap.bijective_closureRotation`,
  `TauCeti.CombinatorialMap.bijective_closureRotation_tree`: the closure rotation is a permutation
  for a finite map with a `σ`-stable set of active corners, and for a finite map with all corners
  active.
* `TauCeti.CombinatorialMap.closureMap_σ_apply`,
  `TauCeti.CombinatorialMap.closureMap_α_apply`,
  `TauCeti.CombinatorialMap.edgeCount_closureMap`: the rotation, edge involution and number of
  edges of the closed map.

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

/-- The closure target of `x` determines the corner of its dart: when it is a departing end
`(j, true)` this corner is `j`, and when it is an arriving end `(y, false)` the successor of `y` is
`j`. -/
private theorem closureTarget_eq_or_closureSucc_eq {j : D} (hj : j ∈ A)
    (x : T.closureCornerSet ℓ A j) :
    (closureTarget T ℓ A j hj x).2 = true ∧
        (closureTarget T ℓ A j hj x).1.val = j ∨
      (closureTarget T ℓ A j hj x).2 = false ∧
        T.closureSucc ℓ A (closureTarget T ℓ A j hj x).1.val = some j := by
  by_cases hy : inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x.val = j
  · rw [closureTarget_of_eq T ℓ A hj x hy]
    exact Or.inl ⟨rfl, rfl⟩
  · rw [closureTarget_of_ne T ℓ A hj x hy]
    exact Or.inr ⟨rfl,
      ((mem_closureArrivals_iff (T := T) (ℓ := ℓ) (A := A)).mp
        (inducedMap_mem_closureArrivals_of_ne T ℓ A hy)).2⟩

/-- The closure target of any position of the closure corner set of `j` sits at the corner `j`. -/
@[simp]
theorem closureCorner_closureTarget {j : D} (hj : j ∈ A)
    (x : T.closureCornerSet ℓ A j) :
    T.closureCorner ℓ A (closureTarget T ℓ A j hj x) = some j := by
  rcases closureTarget_eq_or_closureSucc_eq T ℓ A hj x with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    simp [closureCorner, h, h']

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

/-- The closed map has one edge for each active corner. If `A` is infinite, both sides are `0`. -/
@[simp]
theorem edgeCount_closureMap (h : Bijective (T.closureRotation ℓ A)) :
    (T.closureMap ℓ A h).edgeCount = Nat.card A := by
  have h2 := (T.closureMap ℓ A h).two_mul_edgeCount
  have hcard : Nat.card (A × Bool) = 2 * Nat.card A := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  omega

/-! ### Bijectivity of the closure rotation -/

/-- The rotation at a departing end sits at the corner `σ d`, and the first-return map of `φ⁻¹` to
the closure corner set of `σ d` sends `σ d` to the first component of the image dart. -/
private theorem closureRotation_true_data {d : A} (hσ : T.σ d.val ∈ A) :
    T.closureCorner ℓ A (T.closureRotation ℓ A (d, true)) = some (T.σ d.val) ∧
      inducedMap T.facePerm.symm (T.closureCornerSet ℓ A (T.σ d.val)) (T.σ d.val) =
        (T.closureRotation ℓ A (d, true)).1.val := by
  rw [closureRotation_true_of_mem T ℓ A hσ]
  exact ⟨closureCorner_closureTarget T ℓ A hσ _,
    inducedMap_eq_closureTarget_fst T ℓ A hσ
      ⟨T.σ d.val, self_mem_closureCornerSet T ℓ A (T.σ d.val)⟩⟩

/-- The rotation at an arriving end with successor `j` sits at `j`, and the first-return map of
`φ⁻¹` to the closure corner set of `j` sends `i` to the first component of the image dart. -/
private theorem closureRotation_false_some_data {i : A} {j : D}
    (hsucc : T.closureSucc ℓ A i.val = some j) :
    T.closureCorner ℓ A (T.closureRotation ℓ A (i, false)) = some j ∧
      inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) i.val =
        (T.closureRotation ℓ A (i, false)).1.val := by
  rw [closureRotation_false_of_closureSucc_eq_some T ℓ A hsucc]
  exact ⟨closureCorner_closureTarget T ℓ A (mem_of_closureSucc_eq_some hsucc) _,
    inducedMap_eq_closureTarget_fst T ℓ A (mem_of_closureSucc_eq_some hsucc)
      ⟨i.val, mem_closureCornerSet_of_closureSucc T ℓ A i.property hsucc⟩⟩

/-- If two images under the closure rotation sit at corners `j` and `j'` with first-return
preimages `x` and `y`, then they agree only if `j = j'` and `x = y`. -/
private theorem closureRotation_data_inj [Finite D]
    {p q : A × Bool} {j j' x y : D}
    (hp : T.closureCorner ℓ A (T.closureRotation ℓ A p) = some j ∧
      inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x =
        (T.closureRotation ℓ A p).1.val)
    (hq : T.closureCorner ℓ A (T.closureRotation ℓ A q) = some j' ∧
      inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j') y =
        (T.closureRotation ℓ A q).1.val)
    (hx : x ∈ T.closureCornerSet ℓ A j) (hy : y ∈ T.closureCornerSet ℓ A j')
    (h : T.closureRotation ℓ A p = T.closureRotation ℓ A q) :
    j = j' ∧ x = y := by
  have hused := congrArg (T.closureCorner ℓ A) h
  rw [hp.1, hq.1] at hused
  have hjj : j = j' := Option.some.inj hused
  subst hjj
  have hout := congrArg (fun r : A × Bool => r.1.val) h
  have hval : inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) x =
      inducedMap T.facePerm.symm (T.closureCornerSet ℓ A j) y := by
    rw [hp.2, hout, ← hq.2]
  exact ⟨rfl, (Perm.bijOn_inducedMap_of_finite T.facePerm.symm _).injOn hx hy hval⟩

/-- On a finite map with `σ`-stable active corners, an arriving end never has the same image as a
departing end under the closure rotation. -/
private theorem closureRotation_true_ne_false [Finite D]
    (hA : ∀ d ∈ A, T.σ d ∈ A) {d e : A}
    (h : T.closureRotation ℓ A (d, true) = T.closureRotation ℓ A (e, false)) : False := by
  have hdt := closureRotation_true_data T ℓ A (hA d.val d.property)
  have hused := congrArg (T.closureCorner ℓ A) h
  rw [hdt.1, closureCorner_closureRotation_false] at hused
  have hse : T.closureSucc ℓ A e.val = some (T.σ d.val) := hused.symm
  have hee := closureRotation_false_some_data T ℓ A hse
  obtain ⟨hj, hpos⟩ := closureRotation_data_inj T ℓ A hdt hee
    (self_mem_closureCornerSet T ℓ A (T.σ d.val))
    (mem_closureCornerSet_of_closureSucc T ℓ A e.property hse) h
  exact T.closureSucc_ne_some_self (by rw [hse, ← hj, ← hpos])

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
      have hd := closureRotation_false_some_data T ℓ A hs
      have he := closureRotation_false_some_data T ℓ A hse
      obtain ⟨-, hpos⟩ := closureRotation_data_inj T ℓ A hd he
        (mem_closureCornerSet_of_closureSucc T ℓ A d.property hs)
        (mem_closureCornerSet_of_closureSucc T ℓ A e.property hse) h
      exact Subtype.ext hpos

/-- Two departing ends with equal images under the closure rotation are equal. -/
private theorem closureRotation_true_true_injective
    (hA : ∀ d ∈ A, T.σ d ∈ A) {d e : A}
    (h : T.closureRotation ℓ A (d, true) = T.closureRotation ℓ A (e, true)) : d = e := by
  have hd := (closureRotation_true_data T ℓ A (hA d.val d.property)).1
  have he := (closureRotation_true_data T ℓ A (hA e.val e.property)).1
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
