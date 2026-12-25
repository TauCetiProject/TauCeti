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
`d` and a set `A` of *active* darts. The closure of `T` along `A` has
one edge per active corner `d`, from the corner `d` to its successor `T.closureSucc ℓ A d`, or to
an extra vertex `v*` when there is no successor. Its darts are `A × Bool`: `(d, true)` is the end
of the arc at `d`, and `(d, false)` is the end at its successor or at `v*`. The edge involution
exchanges these two ends.

For an active corner `j`, its closure vertex slice `closureVertexSet ℓ A j` contributes the
arriving ends `(i, false)` of the corners `i` with successor `j`, by increasing contour distance
from `i` to `j`, then the departing end `(j, true)`. The rotation `closureRotation` concatenates
these slices along the `σ`-orbits of the vertices. Around `v*`, it lists the ends `(i, false)` of
the corners without successor in decreasing contour order. When the bits are read as ends of arcs,
these are the cyclic orders of the planar closure of Cori–Vauquelin–Schaeffer and
Bouttier–Di Francesco–Guitter.

For every finite map and every `σ`-stable set of active corners, the closure rotation is a
permutation of `A × Bool`, so the closed map `TauCeti.CombinatorialMap.closureMap` exists. The
case with all corners active is `bijective_closureRotation_tree`.

## Main definitions

* `TauCeti.CombinatorialMap.closureArrivals`: the active corners whose successor is a given
  corner.
* `TauCeti.CombinatorialMap.closureVertexSet`, `TauCeti.CombinatorialMap.closureTarget`: the
  positions around a closure vertex, and the first-return step read as a dart of the closure.
* `TauCeti.CombinatorialMap.closureRotation`, `TauCeti.CombinatorialMap.closureMap`: the rotation
  and the combinatorial map of the closure; the edge involution exchanges the two ends of an arc.

## Main statements

* `TauCeti.CombinatorialMap.closureRotation_true_of_not_mem`,
  `TauCeti.CombinatorialMap.closureRotation_true_of_mem`,
  `TauCeti.CombinatorialMap.closureRotation_false_of_closureSucc_eq_some`,
  `TauCeti.CombinatorialMap.closureRotation_false_of_closureSucc_eq_none`: the values of the
  closure rotation in the four cases.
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
* J. Janson and S. Ö. Stefánsson, *Scaling limits of random planar maps with a unique large face*,
  Ann. Probab. 43 (2015), (2.2); p. 7 of arXiv:1212.5072v2.
* C. Marzouk, *Scaling limits of random bipartite planar maps with a prescribed degree sequence*,
  Random Structures Algorithms 53 (2018), §2.3; p. 7 of arXiv:1612.08618v2.
-/

open Equiv Function Set

public section

namespace TauCeti

namespace CombinatorialMap

variable {D : Type*} (T : CombinatorialMap D) (ℓ : D → ℤ) (A : Set D)

/-! ### The closure vertex of a corner -/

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

/-- The positions around the closure vertex of a corner `j`: `j` itself and the active corners
whose successor is `j`. -/
def closureVertexSet (j : D) : Set D := insert j (T.closureArrivals ℓ A j)

/-- A corner is a position around the closure vertex of `j` exactly when it is `j` or it is
active with successor `j`. -/
@[simp]
theorem mem_closureVertexSet_iff {i j : D} :
    i ∈ T.closureVertexSet ℓ A j ↔
      i = j ∨ (i ∈ A ∧ T.closureSucc ℓ A i = some j) := by
  rw [closureVertexSet, mem_insert_iff, mem_closureArrivals_iff]

/-- The corner `j` is a position around its own closure vertex. -/
theorem self_mem_closureVertexSet (j : D) : j ∈ T.closureVertexSet ℓ A j :=
  (mem_closureVertexSet_iff (T := T) (ℓ := ℓ) (A := A)).mpr (Or.inl rfl)

/-- An active corner whose successor is `j` is a position around the closure vertex of `j`. -/
theorem mem_closureVertexSet_of_closureSucc {i j : D} (hi : i ∈ A)
    (h : T.closureSucc ℓ A i = some j) : i ∈ T.closureVertexSet ℓ A j :=
  (mem_closureVertexSet_iff (T := T) (ℓ := ℓ) (A := A)).mpr (Or.inr ⟨hi, h⟩)

/-- A position of the closure vertex of `j` whose first return under `φ⁻¹` is not `j` is an
active corner whose successor is `j`. -/
theorem inducedMap_mem_closureArrivals_of_ne {j : D} {x : T.closureVertexSet ℓ A j}
    (hy : inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val ≠ j) :
    inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val ∈
      T.closureArrivals ℓ A j := by
  have hyS : inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val ∈
      T.closureVertexSet ℓ A j :=
    mapsTo_inducedMap T.facePerm.symm _ x.property
  rcases (mem_closureVertexSet_iff (T := T) (ℓ := ℓ) (A := A)).mp hyS with h | h
  · exact absurd h hy
  · exact (mem_closureArrivals_iff (T := T) (ℓ := ℓ) (A := A)).mpr h

/-- A position of the closure vertex of `j` whose first return under `φ⁻¹` is not `j` is an
active corner. -/
theorem inducedMap_mem_of_ne {j : D} {x : T.closureVertexSet ℓ A j}
    (hy : inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val ≠ j) :
    inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val ∈ A :=
  ((mem_closureArrivals_iff (T := T) (ℓ := ℓ) (A := A)).mp
    (inducedMap_mem_closureArrivals_of_ne (T := T) (ℓ := ℓ) (A := A) hy)).1

/-- A position of the closure vertex of `j` whose first return under `φ⁻¹` is not `j` has
successor `j`. -/
theorem closureSucc_inducedMap_of_ne {j : D} {x : T.closureVertexSet ℓ A j}
    (hy : inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val ≠ j) :
    T.closureSucc ℓ A (inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val) =
      some j :=
  ((mem_closureArrivals_iff (T := T) (ℓ := ℓ) (A := A)).mp
    (inducedMap_mem_closureArrivals_of_ne (T := T) (ℓ := ℓ) (A := A) hy)).2

/-- The first-return map of `φ⁻¹` to the closure vertex of `j`, read as a dart of the closure:
`(j, true)` if it returns to `j`, and `(y, false)` if it returns to another corner `y`. -/
noncomputable def closureTarget (j : D) (hj : j ∈ A) (x : T.closureVertexSet ℓ A j) :
    A × Bool := by
  classical
  exact
    let y := inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val
    if hy : y = j then (⟨j, hj⟩, true)
    else (⟨y, inducedMap_mem_of_ne (T := T) (ℓ := ℓ) (A := A) hy⟩, false)

/-- When the first-return map of `φ⁻¹` fixes `j`, the closure target is the departing end
`(j, true)`. -/
@[simp]
theorem closureTarget_of_eq {j : D} (hj : j ∈ A) (x : T.closureVertexSet ℓ A j)
    (hy : inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val = j) :
    closureTarget T ℓ A j hj x = (⟨j, hj⟩, true) := by
  simp [closureTarget, hy]

/-- When the first-return map of `φ⁻¹` sends `x` to another corner `y`, the closure target is
the arriving end `(y, false)`. -/
@[simp]
theorem closureTarget_of_ne {j : D} (hj : j ∈ A) (x : T.closureVertexSet ℓ A j)
    (hy : inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val ≠ j) :
    closureTarget T ℓ A j hj x =
      (⟨inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val,
        inducedMap_mem_of_ne (T := T) (ℓ := ℓ) (A := A) hy⟩, false) := by
  simp [closureTarget, hy]

/-- The first-return map of `φ⁻¹` to the closure vertex of `j` sends `x` to the corner of the
closure target of `x`. -/
theorem closureTarget_inducedMap_eq {j : D} (hj : j ∈ A) (x : T.closureVertexSet ℓ A j) :
    inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val =
      (closureTarget T ℓ A j hj x).1.val := by
  by_cases hy : inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val = j
  · rw [closureTarget_of_eq T ℓ A hj x hy]
    simpa using hy
  · rw [closureTarget_of_ne T ℓ A hj x hy]

/-- The closure target of `x` determines the closure vertex of `j` used: when it is a departing
end `(j, true)` it uses `j` itself, and when it is an arriving end `(y, false)` its successor is
`j`. -/
theorem closureTarget_used {j : D} (hj : j ∈ A) (x : T.closureVertexSet ℓ A j) :
    (closureTarget T ℓ A j hj x).2 = true ∧
        (closureTarget T ℓ A j hj x).1.val = j ∨
      (closureTarget T ℓ A j hj x).2 = false ∧
        T.closureSucc ℓ A (closureTarget T ℓ A j hj x).1.val = some j := by
  by_cases hy : inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) x.val = j
  · rw [closureTarget_of_eq T ℓ A hj x hy]
    exact Or.inl ⟨rfl, rfl⟩
  · rw [closureTarget_of_ne T ℓ A hj x hy]
    exact Or.inr ⟨rfl, closureSucc_inducedMap_of_ne (T := T) (ℓ := ℓ) (A := A) hy⟩

/-! ### The closure rotation -/

/-- The rotation of the closed map on the darts `(d, true)` and `(d, false)` of its arcs: `true`
is the end at the active corner `d`, and `false` the end at its successor or at the extra vertex.

At a departing end `(d, true)` it uses the closure vertex of `σ d`, at the position `σ d`; at an
arriving end `(d, false)` with successor `j` it uses the closure vertex of `j`; and at an arriving
end without successor it is the first return of `φ⁻¹` to the active corners without successor. -/
noncomputable def closureRotation (p : A × Bool) : A × Bool := by
  classical
  exact match p with
  | (d, true) =>
      if hσ : T.σ d.val ∈ A then
        closureTarget T ℓ A (T.σ d.val) hσ
          ⟨T.σ d.val, self_mem_closureVertexSet T ℓ A (T.σ d.val)⟩
      else (d, true)
  | (d, false) =>
      match hsucc : T.closureSucc ℓ A d.val with
      | some j =>
          closureTarget T ℓ A j (mem_of_closureSucc_eq_some hsucc)
            ⟨d.val, mem_closureVertexSet_of_closureSucc T ℓ A d.property hsucc⟩
      | none =>
          (⟨inducedMap T.facePerm.symm {x | x ∈ A ∧ T.closureSucc ℓ A x = none} d.val,
            (mapsTo_inducedMap T.facePerm.symm
              {x | x ∈ A ∧ T.closureSucc ℓ A x = none} ⟨d.property, hsucc⟩).1⟩, false)

/-- If the next corner `σ d` is not active, the departing end `(d, true)` is fixed by the closure
rotation. -/
@[simp]
theorem closureRotation_true_of_not_mem {d : A} (hσ : T.σ d.val ∉ A) :
    T.closureRotation ℓ A (d, true) = (d, true) := by
  simp [closureRotation, hσ]

/-- If the next corner `σ d` is active, the departing end `(d, true)` rotates by the closure
target of the closure vertex of `σ d` at its own position. -/
@[simp]
theorem closureRotation_true_of_mem {d : A} (hσ : T.σ d.val ∈ A) :
    T.closureRotation ℓ A (d, true) =
      closureTarget T ℓ A (T.σ d.val) hσ
        ⟨T.σ d.val, self_mem_closureVertexSet T ℓ A (T.σ d.val)⟩ := by
  simp [closureRotation, hσ]

/-- An arriving end `(i, false)` with successor `j` rotates by the closure target of the closure
vertex of `j` at the position of `i`. -/
@[simp]
theorem closureRotation_false_of_closureSucc_eq_some {i : A} {j : D}
    (hsucc : T.closureSucc ℓ A i.val = some j) :
    T.closureRotation ℓ A (i, false) =
      closureTarget T ℓ A j (mem_of_closureSucc_eq_some hsucc)
        ⟨i.val, mem_closureVertexSet_of_closureSucc T ℓ A i.property hsucc⟩ := by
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

/-! ### The closed map -/

/-- **The closure** of a labelled map along its active corners: one edge per active corner, from
the corner to its successor or to the extra vertex. The proof that the closure rotation is a
permutation is passed as the argument `h`. -/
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
theorem edgeCount_closureMap (h : Bijective (T.closureRotation ℓ A)) :
    (T.closureMap ℓ A h).edgeCount = Nat.card A := by
  have h2 := (T.closureMap ℓ A h).two_mul_edgeCount
  have hcard : Nat.card (A × Bool) = 2 * Nat.card A := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  omega

/-! ### Bijectivity of the closure rotation -/

/-- The corner of the closure vertex used by a dart of the closure, read from the dart: the dart
itself when it is a departing end, and the successor of its corner when it is an arriving end. -/
private noncomputable def closureUsed (r : A × Bool) : Option D :=
  if r.2 then some r.1.val else T.closureSucc ℓ A r.1.val

/-- The corner of the closure vertex used by a closure target is `j`. -/
private theorem closureUsed_closureTarget {j : D} (hj : j ∈ A) (x : T.closureVertexSet ℓ A j) :
    closureUsed T ℓ A (closureTarget T ℓ A j hj x) = some j := by
  rcases closureTarget_used (T := T) (ℓ := ℓ) (A := A) hj x with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
    simp [closureUsed, h, h']

/-- The rotation at a departing end uses the closure vertex of the next corner `σ d`, and the
first-return map of `φ⁻¹` to this vertex sends `σ d` to the corner of the image dart. -/
private theorem closureRotation_true_data {d : A} (hσ : T.σ d.val ∈ A) :
    closureUsed T ℓ A (T.closureRotation ℓ A (d, true)) = some (T.σ d.val) ∧
      inducedMap T.facePerm.symm (T.closureVertexSet ℓ A (T.σ d.val)) (T.σ d.val) =
        (T.closureRotation ℓ A (d, true)).1.val := by
  rw [closureRotation_true_of_mem T ℓ A hσ]
  exact ⟨closureUsed_closureTarget T ℓ A hσ _,
    closureTarget_inducedMap_eq T ℓ A hσ
      ⟨T.σ d.val, self_mem_closureVertexSet T ℓ A (T.σ d.val)⟩⟩

/-- The rotation at an arriving end with successor `j` uses the closure vertex of `j`, and the
first-return map of `φ⁻¹` to this vertex sends the corner of the dart to the corner of the image
dart. -/
private theorem closureRotation_false_some_data {i : A} {j : D}
    (hsucc : T.closureSucc ℓ A i.val = some j) :
    closureUsed T ℓ A (T.closureRotation ℓ A (i, false)) = some j ∧
      inducedMap T.facePerm.symm (T.closureVertexSet ℓ A j) i.val =
        (T.closureRotation ℓ A (i, false)).1.val := by
  rw [closureRotation_false_of_closureSucc_eq_some T ℓ A hsucc]
  exact ⟨closureUsed_closureTarget T ℓ A (mem_of_closureSucc_eq_some hsucc) _,
    closureTarget_inducedMap_eq T ℓ A (mem_of_closureSucc_eq_some hsucc)
      ⟨i.val, mem_closureVertexSet_of_closureSucc T ℓ A i.property hsucc⟩⟩

/-- The rotation at an arriving end without successor does not use a closure vertex. -/
private theorem closureUsed_false_none {i : A}
    (hnone : T.closureSucc ℓ A i.val = none) :
    closureUsed T ℓ A (T.closureRotation ℓ A (i, false)) = none := by
  rw [closureRotation_false_of_closureSucc_eq_none T ℓ A hnone]
  have hZ : inducedMap T.facePerm.symm {x | x ∈ A ∧ T.closureSucc ℓ A x = none} i.val ∈
      {x | x ∈ A ∧ T.closureSucc ℓ A x = none} :=
    mapsTo_inducedMap T.facePerm.symm {x | x ∈ A ∧ T.closureSucc ℓ A x = none}
      ⟨i.property, hnone⟩
  simp [closureUsed, hZ.2]

/-- An arriving end with a successor never has the same image as a departing end under the
closure rotation. -/
private theorem closureRotation_true_ne_false [Finite D]
    (hA : ∀ d ∈ A, T.σ d ∈ A) {d e : A}
    (h : T.closureRotation ℓ A (d, true) = T.closureRotation ℓ A (e, false)) : False := by
  have hdt := closureRotation_true_data T ℓ A (hA d.val d.property)
  cases hse : T.closureSucc ℓ A e.val with
  | none =>
      have hend := closureUsed_false_none T ℓ A hse
      have hused := congrArg (closureUsed T ℓ A) h
      rw [hdt.1, hend] at hused
      cases hused
  | some je =>
      have hee := closureRotation_false_some_data T ℓ A hse
      have hused := congrArg (closureUsed T ℓ A) h
      rw [hdt.1, hee.1] at hused
      have hj : T.σ d.val = je := Option.some.inj hused
      have hout := congrArg (fun r : A × Bool => r.1.val) h
      have hval : inducedMap T.facePerm.symm (T.closureVertexSet ℓ A (T.σ d.val))
            (T.σ d.val) =
          inducedMap T.facePerm.symm (T.closureVertexSet ℓ A (T.σ d.val)) e.val := by
        calc inducedMap T.facePerm.symm (T.closureVertexSet ℓ A (T.σ d.val)) (T.σ d.val)
            = (T.closureRotation ℓ A (d, true)).1.val := hdt.2
          _ = (T.closureRotation ℓ A (e, false)).1.val := hout
          _ = inducedMap T.facePerm.symm (T.closureVertexSet ℓ A je) e.val := hee.2.symm
          _ = inducedMap T.facePerm.symm (T.closureVertexSet ℓ A (T.σ d.val)) e.val := by
                rw [← hj]
      have hmd : T.σ d.val ∈ T.closureVertexSet ℓ A (T.σ d.val) :=
        self_mem_closureVertexSet T ℓ A (T.σ d.val)
      have hme : e.val ∈ T.closureVertexSet ℓ A (T.σ d.val) := by
        rw [mem_closureVertexSet_iff]
        refine Or.inr ⟨e.property, ?_⟩
        rw [hse, ← hj]
      have hper : ∀ z : D, z ∈ periodicPts T.facePerm.symm :=
        fun z ↦ T.facePerm.symm.injective.mem_periodicPts z
      have hpos : T.σ d.val = e.val :=
        injOn_inducedMap_inter_periodicPts (X := D) (T := (T.facePerm.symm : D → D))
          (A := T.closureVertexSet ℓ A (T.σ d.val))
          ⟨hmd, hper _⟩ ⟨hme, hper _⟩ hval
      exact T.closureSucc_ne_some_self (by rw [hse, ← hj, ← hpos])

/-- Two arriving ends with equal images under the closure rotation are equal. -/
private theorem closureRotation_false_false_injective [Finite D]
    {d e : A} (h : T.closureRotation ℓ A (d, false) =
      T.closureRotation ℓ A (e, false)) : d = e := by
  cases hsd : T.closureSucc ℓ A d.val with
  | none =>
      cases hse : T.closureSucc ℓ A e.val with
      | none =>
          have hout := congrArg (fun r : A × Bool => r.1.val) h
          rw [closureRotation_false_of_closureSucc_eq_none T ℓ A hsd,
            closureRotation_false_of_closureSucc_eq_none T ℓ A hse] at hout
          have hper : ∀ z : D, z ∈ periodicPts T.facePerm.symm :=
            fun z ↦ T.facePerm.symm.injective.mem_periodicPts z
          exact Subtype.ext <| injOn_inducedMap_inter_periodicPts
            (X := D) (T := (T.facePerm.symm : D → D))
            (A := {x | x ∈ A ∧ T.closureSucc ℓ A x = none})
            ⟨⟨d.property, hsd⟩, hper _⟩ ⟨⟨e.property, hse⟩, hper _⟩ hout
      | some je =>
          have hd := closureUsed_false_none T ℓ A hsd
          have he := (closureRotation_false_some_data T ℓ A hse).1
          have hused := congrArg (closureUsed T ℓ A) h
          rw [hd, he] at hused
          cases hused
  | some jd =>
      cases hse : T.closureSucc ℓ A e.val with
      | none =>
          have hd := (closureRotation_false_some_data T ℓ A hsd).1
          have he := closureUsed_false_none T ℓ A hse
          have hused := congrArg (closureUsed T ℓ A) h
          rw [hd, he] at hused
          cases hused
      | some je =>
          have hd := closureRotation_false_some_data T ℓ A hsd
          have he := closureRotation_false_some_data T ℓ A hse
          have hused := congrArg (closureUsed T ℓ A) h
          rw [hd.1, he.1] at hused
          have hj : jd = je := Option.some.inj hused
          subst hj
          have hout := congrArg (fun r : A × Bool => r.1.val) h
          have hval : inducedMap T.facePerm.symm (T.closureVertexSet ℓ A jd) d.val =
              inducedMap T.facePerm.symm (T.closureVertexSet ℓ A jd) e.val := by
            calc inducedMap T.facePerm.symm (T.closureVertexSet ℓ A jd) d.val
                = (T.closureRotation ℓ A (d, false)).1.val := hd.2
              _ = (T.closureRotation ℓ A (e, false)).1.val := hout
              _ = inducedMap T.facePerm.symm (T.closureVertexSet ℓ A jd) e.val := he.2.symm
          have hper : ∀ z : D, z ∈ periodicPts T.facePerm.symm :=
            fun z ↦ T.facePerm.symm.injective.mem_periodicPts z
          exact Subtype.ext <| injOn_inducedMap_inter_periodicPts
            (X := D) (T := (T.facePerm.symm : D → D)) (A := T.closureVertexSet ℓ A jd)
            ⟨mem_closureVertexSet_of_closureSucc T ℓ A d.property hsd, hper _⟩
            ⟨mem_closureVertexSet_of_closureSucc T ℓ A e.property hse, hper _⟩ hval

/-- Two departing ends with equal images under the closure rotation are equal. -/
private theorem closureRotation_true_true_injective
    (hA : ∀ d ∈ A, T.σ d ∈ A) {d e : A}
    (h : T.closureRotation ℓ A (d, true) = T.closureRotation ℓ A (e, true)) : d = e := by
  have hd := (closureRotation_true_data T ℓ A (hA d.val d.property)).1
  have he := (closureRotation_true_data T ℓ A (hA e.val e.property)).1
  have hused := congrArg (closureUsed T ℓ A) h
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
