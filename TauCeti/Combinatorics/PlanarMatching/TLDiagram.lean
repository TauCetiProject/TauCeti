/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.Basic
public import TauCeti.Logic.Equiv.Fin.Basic

/-!
# Temperley–Lieb diagrams

A **Temperley–Lieb diagram** `n → m` is drawn in a rectangle with `n` boundary points along the
bottom and `m` along the top, read from bottom to top. It consists of a planar matching of its
`n + m` boundary points together with a number of closed circles. The boundary points are numbered
counterclockwise around the rectangle: `0, …, n - 1` along the bottom from left to right, then
`n, …, n + m - 1` along the top from right to left. With this numbering the matching is a
`TauCeti.PlanarMatching (n + m)`, and the operations that move boundary points around the
rectangle become relabellings along the cyclic order of `Fin (n + m)`:

* **rotation** moves every boundary point one step counterclockwise, `a ↦ a + 1` modulo `n + m`;
* **corner-dragging** moves a bottom corner point to the top. Dragging the bottom-right point to
  the top-right corner changes no label at all, while dragging the bottom-left point to the top-left
  corner shifts every label down by one;
* **vertical reflection** turns a diagram `n → m` upside down into a diagram `m → n`; it reverses
  the cyclic order, `a ↦ n + m - 1 - a`, and is `TauCeti.PlanarMatching.reflect`;
* **horizontal reflection** mirrors a diagram `n → m` left to right; it is the reversal of the
  cyclic order `a ↦ n - 1 - a` modulo `n + m`, which fixes the bottom and the top as sets.

All of them keep the circles. They are the diagram-level shadows of the pivotal structure
(rotation), Frobenius reciprocity for the self-duality of one strand (corner-dragging), and the
two reflection involutions of the Temperley–Lieb category; composition of diagrams, which glues
along a middle boundary and counts the circles closed there, is not defined here.

Stacking diagrams is described more easily with both rows of the boundary read from left to right.
The matching of a diagram `n → m`, read in this way, is the perfect matching
`TauCeti.TLDiagram.rowMatching` of `Fin n ⊕ Fin m`, the bottom row followed by the top row.

## Main definitions

* `TauCeti.TLDiagram n m`: Temperley–Lieb diagrams `n → m`.
* `TauCeti.TLDiagram.cast`: transport of diagrams along equalities of the numbers of points.
* `TauCeti.TLDiagram.rotate n m`: rotation, a permutation of `TLDiagram n m`.
* `TauCeti.TLDiagram.dragRight n m`, `TauCeti.TLDiagram.dragLeft n m`: dragging the bottom-right
  or bottom-left corner point to the top, `TLDiagram (n + 1) m ≃ TLDiagram n (m + 1)`.
* `TauCeti.TLDiagram.dragRightN k`, `TauCeti.TLDiagram.dragLeftN k`: dragging the last or the
  first `k` bottom points to the top, one after the other,
  `TLDiagram (a + k) m → TLDiagram a (m + k)`.
* `TauCeti.TLDiagram.verticalReflect n m`: vertical reflection, `TLDiagram n m ≃ TLDiagram m n`.
* `TauCeti.TLDiagram.reflect n m`: horizontal reflection, a permutation of `TLDiagram n m`.
* `TauCeti.TLDiagram.id n`, `TauCeti.TLDiagram.cup`, `TauCeti.TLDiagram.cap`: the identity
  diagram on `n` strands, the cup `0 → 2` and the cap `2 → 0`.
* `TauCeti.TLDiagram.rowMatching`: the matching of a diagram as a perfect matching of
  `Fin n ⊕ Fin m`, both rows read from left to right.

## Main results

* `TauCeti.TLDiagram.rotate_pow`: rotating `n + m` times is the identity.
* `TauCeti.TLDiagram.dragLeft_rotate`: one rotation followed by dragging the bottom-left corner
  up is dragging the bottom-right corner up.
* `TauCeti.TLDiagram.matching_dragLeftN`: dragging `k` points past the bottom-left corner rotates
  the labels back by `k` steps.
* `TauCeti.TLDiagram.reflect_reflect`, `TauCeti.TLDiagram.verticalReflect_verticalReflect`: both
  reflections are involutions, and `TauCeti.TLDiagram.reflect_verticalReflect` says they commute.
* `TauCeti.TLDiagram.reflect_rotate`, `TauCeti.TLDiagram.verticalReflect_rotate`: each reflection
  conjugates the rotation to its inverse.
* `TauCeti.TLDiagram.verticalReflect_id`, `TauCeti.TLDiagram.reflect_id`,
  `TauCeti.TLDiagram.reflect_cup`, `TauCeti.TLDiagram.reflect_cap`: both reflections fix the
  identity diagrams, and horizontal reflection fixes the cup and the cap.
* `TauCeti.TLDiagram.reflect_dragRight`: horizontal reflection exchanges the two corner drags;
  `TauCeti.TLDiagram.verticalReflect_dragRight` and `TauCeti.TLDiagram.verticalReflect_dragLeft`:
  vertical reflection turns dragging a bottom corner up into dragging a top corner down, and
  `TauCeti.TLDiagram.verticalReflect_dragRight_symm` and
  `TauCeti.TLDiagram.verticalReflect_dragLeft_symm` are the converse statements.
* `TauCeti.TLDiagram.dragRight_id_one`, `TauCeti.TLDiagram.dragLeft_id_one`,
  `TauCeti.TLDiagram.dragRight_symm_id_one`: dragging a corner of the identity on one strand
  gives the cup or the cap.
* `TauCeti.TLDiagram.verticalReflect_rowMatching_val`,
  `TauCeti.TLDiagram.reflect_rowMatching_val`: read row by row, vertical reflection exchanges the
  bottom and the top row, and horizontal reflection reverses each of them.

## References

* J. Chen, *The Temperley–Lieb categories and skein modules*, arXiv:1502.06845.
-/

public section

open Equiv

namespace TauCeti

/-- A **Temperley–Lieb diagram** `n → m`: a planar matching of the `n + m` boundary points of a
rectangle with `n` points on the bottom and `m` on the top, together with a number of closed
circles. The boundary points are numbered counterclockwise: `0, …, n - 1` along the bottom from
left to right, then `n, …, n + m - 1` along the top from right to left. -/
@[ext]
structure TLDiagram (n m : ℕ) where
  /-- The planar matching of the boundary points, numbered counterclockwise around the
  rectangle. -/
  matching : PlanarMatching (n + m)
  /-- The number of closed circles of the diagram. -/
  circles : ℕ
  deriving DecidableEq

namespace TLDiagram

variable {n m n' m' : ℕ}

/-- There is a diagram `n → m` exactly when the total number `n + m` of boundary points is
even. -/
theorem nonempty_iff : Nonempty (TLDiagram n m) ↔ Even (n + m) :=
  ⟨fun ⟨x⟩ => PlanarMatching.nonempty_iff.mp ⟨x.matching⟩,
    fun h => ⟨⟨(PlanarMatching.nonempty_iff.mpr h).some, 0⟩⟩⟩

/-- Relabelling the matching of a diagram along an equivalence of planar matchings, keeping the
circles. Every operation of this file is of this form. -/
private def congrMatching (e : PlanarMatching (n + m) ≃ PlanarMatching (n' + m')) :
    TLDiagram n m ≃ TLDiagram n' m' where
  toFun x := ⟨e x.matching, x.circles⟩
  invFun x := ⟨e.symm x.matching, x.circles⟩
  left_inv x := by simp
  right_inv x := by simp

@[simp]
private theorem matching_congrMatching (e : PlanarMatching (n + m) ≃ PlanarMatching (n' + m'))
    (x : TLDiagram n m) : (congrMatching e x).matching = e x.matching := (rfl)

@[simp]
private theorem circles_congrMatching (e : PlanarMatching (n + m) ≃ PlanarMatching (n' + m'))
    (x : TLDiagram n m) : (congrMatching e x).circles = x.circles := (rfl)

@[simp]
private theorem congrMatching_symm (e : PlanarMatching (n + m) ≃ PlanarMatching (n' + m')) :
    (congrMatching e).symm = congrMatching e.symm := (rfl)

/-! ### Changing the number of points -/

/-- Transport of diagrams along equalities `n = n'` and `m = m'` of the numbers of bottom and top
points, keeping every label and the circles. -/
def cast (hn : n = n') (hm : m = m') : TLDiagram n m ≃ TLDiagram n' m' :=
  congrMatching (PlanarMatching.cast (by rw [hn, hm]))

@[simp]
theorem matching_cast (hn : n = n') (hm : m = m') (x : TLDiagram n m) :
    (cast hn hm x).matching = PlanarMatching.cast (by rw [hn, hm]) x.matching := (rfl)

@[simp]
theorem circles_cast (hn : n = n') (hm : m = m') (x : TLDiagram n m) :
    (cast hn hm x).circles = x.circles := (rfl)

/-- Transport along `n = n` and `m = m` is the identity. -/
@[simp]
theorem cast_refl (hn : n = n) (hm : m = m) : cast hn hm = Equiv.refl (TLDiagram n m) :=
  Equiv.ext fun x => TLDiagram.ext (by simp) (by simp)

/-- Transporting back along `n = n'` and `m = m'` is transporting along `n' = n` and `m' = m`. -/
@[simp]
theorem cast_symm (hn : n = n') (hm : m = m') : (cast hn hm).symm = cast hn.symm hm.symm :=
  Equiv.ext fun x => TLDiagram.ext (by simp [cast]) (by simp [cast])

/-- Transports compose. -/
@[simp]
theorem cast_cast {n'' m'' : ℕ} (hn : n = n') (hm : m = m') (hn' : n' = n'') (hm' : m' = m'')
    (x : TLDiagram n m) : cast hn' hm' (cast hn hm x) = cast (hn.trans hn') (hm.trans hm') x :=
  TLDiagram.ext (by simp) (by simp)

/-! ### Rotation -/

/-- **Rotation** of a diagram `n → m`: every boundary point moves one step counterclockwise
around the rectangle, `a ↦ a + 1` modulo `n + m`. The bottom-right point moves to the top-right
corner and the top-left point to the bottom-left corner. -/
def rotate (n m : ℕ) : Perm (TLDiagram n m) :=
  congrMatching (PlanarMatching.rotate (n + m))

@[simp]
theorem matching_rotate (x : TLDiagram n m) :
    (rotate n m x).matching = PlanarMatching.rotate (n + m) x.matching := (rfl)

@[simp]
theorem circles_rotate (x : TLDiagram n m) : (rotate n m x).circles = x.circles := (rfl)

@[simp]
theorem matching_rotate_symm (x : TLDiagram n m) :
    ((rotate n m).symm x).matching = (PlanarMatching.rotate (n + m)).symm x.matching := (rfl)

@[simp]
theorem circles_rotate_symm (x : TLDiagram n m) : ((rotate n m).symm x).circles = x.circles :=
  (rfl)

@[simp]
theorem matching_rotate_pow (j : ℕ) (x : TLDiagram n m) :
    ((rotate n m ^ j) x).matching = (PlanarMatching.rotate (n + m) ^ j) x.matching := by
  induction j with
  | zero => rfl
  | succ j ih => simp [pow_succ', ih]

@[simp]
theorem circles_rotate_pow (j : ℕ) (x : TLDiagram n m) :
    ((rotate n m ^ j) x).circles = x.circles := by
  induction j with
  | zero => rfl
  | succ j ih => simp [pow_succ', ih]

/-- Rotating a diagram `n → m` once for each of its `n + m` boundary points is the identity. -/
@[simp]
theorem rotate_pow (n m : ℕ) : rotate n m ^ (n + m) = 1 :=
  Equiv.ext fun x => TLDiagram.ext (by simp) (by simp)

/-! ### Corner-dragging -/

/-- **Dragging the bottom-right corner up**: the last bottom point of a diagram `n + 1 → m`
becomes the first (rightmost) top point of a diagram `n → m + 1`. In the counterclockwise
numbering no label changes. -/
def dragRight (n m : ℕ) : TLDiagram (n + 1) m ≃ TLDiagram n (m + 1) :=
  congrMatching (PlanarMatching.cast (Nat.add_right_comm n 1 m))

@[simp]
theorem matching_dragRight (x : TLDiagram (n + 1) m) :
    (dragRight n m x).matching = PlanarMatching.cast (Nat.add_right_comm n 1 m) x.matching :=
  (rfl)

@[simp]
theorem circles_dragRight (x : TLDiagram (n + 1) m) : (dragRight n m x).circles = x.circles :=
  (rfl)

@[simp]
theorem matching_dragRight_symm (x : TLDiagram n (m + 1)) :
    ((dragRight n m).symm x).matching =
      PlanarMatching.cast (Nat.add_right_comm n 1 m).symm x.matching := by
  simp [dragRight]

@[simp]
theorem circles_dragRight_symm (x : TLDiagram n (m + 1)) :
    ((dragRight n m).symm x).circles = x.circles := (rfl)

/-- **Dragging the bottom-left corner up**: the first bottom point of a diagram `n + 1 → m`
becomes the last (leftmost) top point of a diagram `n → m + 1`. In the counterclockwise numbering
every label decreases by one modulo `n + m + 1`. -/
def dragLeft (n m : ℕ) : TLDiagram (n + 1) m ≃ TLDiagram n (m + 1) :=
  congrMatching ((PlanarMatching.rotate (n + 1 + m)).symm.trans
    (PlanarMatching.cast (Nat.add_right_comm n 1 m)))

@[simp]
theorem matching_dragLeft (x : TLDiagram (n + 1) m) :
    (dragLeft n m x).matching = PlanarMatching.cast (Nat.add_right_comm n 1 m)
      ((PlanarMatching.rotate (n + 1 + m)).symm x.matching) := (rfl)

@[simp]
theorem circles_dragLeft (x : TLDiagram (n + 1) m) : (dragLeft n m x).circles = x.circles :=
  (rfl)

@[simp]
theorem matching_dragLeft_symm (x : TLDiagram n (m + 1)) :
    ((dragLeft n m).symm x).matching = PlanarMatching.rotate (n + 1 + m)
      (PlanarMatching.cast (Nat.add_right_comm n 1 m).symm x.matching) := by
  simp [dragLeft]

@[simp]
theorem circles_dragLeft_symm (x : TLDiagram n (m + 1)) :
    ((dragLeft n m).symm x).circles = x.circles := (rfl)

/-- **Rotation through the corners**: rotating a diagram `n + 1 → m` once and then dragging its
bottom-left corner up is the same as dragging its bottom-right corner up. -/
@[simp]
theorem dragLeft_rotate (x : TLDiagram (n + 1) m) :
    dragLeft n m (rotate (n + 1) m x) = dragRight n m x := by
  ext <;> simp

/-! ### Dragging several corner points -/

/-- Dragging the last `k` bottom points of a diagram `a + k → m` up past its bottom-right corner,
one after the other: no label changes. -/
def dragRightN {a m : ℕ} (k : ℕ) (x : TLDiagram (a + k) m) : TLDiagram a (m + k) :=
  ⟨PlanarMatching.cast (by omega) x.matching, x.circles⟩

@[simp]
theorem matching_dragRightN {a m : ℕ} (k : ℕ) (x : TLDiagram (a + k) m) :
    (dragRightN k x).matching = PlanarMatching.cast (by omega) x.matching :=
  (rfl)

@[simp]
theorem circles_dragRightN {a m : ℕ} (k : ℕ) (x : TLDiagram (a + k) m) :
    (dragRightN k x).circles = x.circles :=
  (rfl)

/-- Dragging no point past the bottom-right corner does nothing. -/
@[simp]
theorem dragRightN_zero {a m : ℕ} (x : TLDiagram (a + 0) m) : dragRightN 0 x = x := by
  ext : 1
  · exact PlanarMatching.ext fun i => by simp
  · rfl

/-- Dragging `k + 1` points past the bottom-right corner drags the last of them first, then the
other `k`. -/
theorem dragRightN_succ {a k m : ℕ} (x : TLDiagram (a + (k + 1)) m) :
    dragRightN (k + 1) x =
      dragRight a (m + k) (dragRightN k (cast (by omega : a + (k + 1) = a + 1 + k) rfl x)) := by
  ext : 1 <;> simp

/-- Dragging the first `k` bottom points of a diagram `a + k → m` up past its bottom-left corner,
one after the other. -/
def dragLeftN : (k : ℕ) → {a m : ℕ} → TLDiagram (a + k) m → TLDiagram a (m + k)
  | 0, _, _, x => x
  | k + 1, a, m, x => cast rfl (by omega) (dragLeftN k (dragLeft (a + k) m x))

/-- Dragging no point past the bottom-left corner does nothing. -/
@[simp]
theorem dragLeftN_zero {a m : ℕ} (x : TLDiagram (a + 0) m) : dragLeftN 0 x = x := by
  rw [dragLeftN]

/-- Dragging `k + 1` points past the bottom-left corner drags the first of them first, then the
other `k`. -/
theorem dragLeftN_succ {a k m : ℕ} (x : TLDiagram (a + (k + 1)) m) :
    dragLeftN (k + 1) x = cast rfl (by omega) (dragLeftN k (dragLeft (a + k) m x)) := by
  rw [dragLeftN]

@[simp]
theorem circles_dragLeftN (k : ℕ) {a m : ℕ} (x : TLDiagram (a + k) m) :
    (dragLeftN k x).circles = x.circles := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih => simp [dragLeftN_succ, ih]

/-- Dragging `k` points past the bottom-left corner rotates the labels back by `k` steps. -/
@[simp]
theorem matching_dragLeftN (k : ℕ) {a m : ℕ} (x : TLDiagram (a + k) m) :
    (dragLeftN k x).matching = PlanarMatching.cast (by omega)
      ((PlanarMatching.rotate (a + k + m) ^ k).symm x.matching) := by
  induction k generalizing m with
  | zero => exact (PlanarMatching.ext fun i => by simp [Equiv.Perm.one_def]).symm
  | succ k ih =>
    simp only [dragLeftN_succ, matching_cast, ih, matching_dragLeft,
      PlanarMatching.cast_rotate_symm]
    have h := PlanarMatching.rotate_pow_symm_rotate_pow_symm (k := a + k + (m + 1)) k 1
    rw [pow_one] at h
    -- The two rotations act on the same number `a + k + m + 1` of points, written differently.
    rw [show PlanarMatching.rotate (a + k + m + 1) = PlanarMatching.rotate (a + k + (m + 1)) from
      rfl, h, ← PlanarMatching.cast_rotate_pow_symm, PlanarMatching.cast_cast,
      PlanarMatching.cast_cast]
    -- Both sides transport the same matching, of `a + k + 1 + m` points on the left and of
    -- `a + (k + 1) + m` points on the right; these numbers agree by definition of addition.
    rfl

/-! ### Reflections -/

/-- **Vertical reflection** of a diagram `n → m`: the diagram turned upside down, a diagram
`m → n`. It reverses the counterclockwise numbering, `a ↦ n + m - 1 - a`, so its matching is the
reflection `TauCeti.PlanarMatching.reflect` of the original one. -/
def verticalReflect (n m : ℕ) : TLDiagram n m ≃ TLDiagram m n :=
  congrMatching ((PlanarMatching.reflect (n + m)).trans (PlanarMatching.cast (Nat.add_comm n m)))

@[simp]
theorem matching_verticalReflect (x : TLDiagram n m) :
    (verticalReflect n m x).matching =
      PlanarMatching.cast (Nat.add_comm n m) (PlanarMatching.reflect (n + m) x.matching) := (rfl)

/-- Vertical reflection sends a partner to its reflected boundary label. -/
theorem coe_verticalReflect_matching_val_apply (D : TLDiagram n m) (i : Fin (m + n)) :
    ((verticalReflect n m D).matching.val.val i : ℕ) =
      n + m - 1 - (D.matching.val.val ⟨n + m - 1 - i, by omega⟩ : ℕ) := by
  simp [matching_verticalReflect, PlanarMatching.coe_cast_apply,
    PlanarMatching.coe_reflect_apply, PerfectMatching.congr_val, Fin.rev, Nat.sub_sub, Nat.add_comm]

@[simp]
theorem circles_verticalReflect (x : TLDiagram n m) :
    (verticalReflect n m x).circles = x.circles := (rfl)

/-- Vertical reflection is an involution. -/
@[simp]
theorem verticalReflect_verticalReflect (x : TLDiagram n m) :
    verticalReflect m n (verticalReflect n m x) = x := by
  ext : 1
  · simp [← PlanarMatching.cast_reflect]
  · simp

/-- Vertical reflection is its own inverse. -/
@[simp]
theorem verticalReflect_symm (n m : ℕ) : (verticalReflect n m).symm = verticalReflect m n :=
  Equiv.ext fun x => (Equiv.symm_apply_eq _).mpr (verticalReflect_verticalReflect x).symm

/-- Vertical reflection commutes with transporting a diagram along equalities of boundary sizes,
exchanging the two equalities. -/
@[simp]
theorem verticalReflect_cast (hn : n = n') (hm : m = m') (x : TLDiagram n m) :
    verticalReflect n' m' (cast hn hm x) = cast hm hn (verticalReflect n m x) := by
  subst hn hm
  simp

/-- **Horizontal reflection** of a diagram `n → m`: the diagram mirrored left to right. It
reverses the counterclockwise numbering by `a ↦ n - 1 - a` modulo `n + m`, which maps the bottom
points `0, …, n - 1` and the top points `n, …, n + m - 1` to themselves; so its matching is the
reflection `TauCeti.PlanarMatching.reflect` of the original one, rotated `n` times. -/
def reflect (n m : ℕ) : Perm (TLDiagram n m) :=
  congrMatching ((PlanarMatching.reflect (n + m)).trans (PlanarMatching.rotate (n + m) ^ n))

@[simp]
theorem matching_reflect (x : TLDiagram n m) :
    (reflect n m x).matching =
      (PlanarMatching.rotate (n + m) ^ n) (PlanarMatching.reflect (n + m) x.matching) := (rfl)

@[simp]
theorem circles_reflect (x : TLDiagram n m) : (reflect n m x).circles = x.circles := (rfl)

/-- Horizontal reflection is an involution. -/
@[simp]
theorem reflect_reflect (x : TLDiagram n m) : reflect n m (reflect n m x) = x := by
  ext : 1
  · simp [PlanarMatching.reflect_rotate_pow]
  · simp

/-- Horizontal reflection is its own inverse. -/
@[simp]
theorem reflect_symm (n m : ℕ) : (reflect n m).symm = reflect n m :=
  Equiv.ext fun x => (Equiv.symm_apply_eq _).mpr (reflect_reflect x).symm

/-- Horizontal reflection commutes with transporting a diagram along equalities of boundary
sizes. -/
@[simp]
theorem reflect_cast (hn : n = n') (hm : m = m') (x : TLDiagram n m) :
    reflect n' m' (cast hn hm x) = cast hn hm (reflect n m x) := by
  subst hn hm
  simp

/-- The two reflections commute: mirroring a diagram left to right and turning it upside down
can be done in either order. -/
theorem reflect_verticalReflect (x : TLDiagram n m) :
    reflect m n (verticalReflect n m x) = verticalReflect n m (reflect n m x) := by
  ext : 1
  · -- Both matchings are the original one rotated, by `m` steps and by `-n` steps respectively,
    -- and these agree because rotating `n + m` times is the identity.
    have h : (PlanarMatching.rotate (n + m) ^ m) =
        (PlanarMatching.rotate (n + m) ^ n)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← pow_add, add_comm, PlanarMatching.rotate_pow_self]
    simp [← PlanarMatching.cast_reflect, ← PlanarMatching.cast_rotate_pow,
      PlanarMatching.reflect_rotate_pow, h]
  · simp

/-- Horizontal reflection conjugates the rotation to its inverse. -/
theorem reflect_rotate (x : TLDiagram n m) :
    reflect n m (rotate n m x) = (rotate n m).symm (reflect n m x) := by
  ext : 1
  · simp only [matching_reflect, matching_rotate, matching_rotate_symm,
      PlanarMatching.reflect_rotate]
    rw [← Perm.inv_def, ← Perm.mul_apply, ← Perm.mul_apply,
      ((Commute.refl _).pow_left n).inv_right.eq]
    simp only [Perm.mul_apply, Perm.inv_def]
  · simp

/-- Vertical reflection conjugates the rotation to its inverse. -/
theorem verticalReflect_rotate (x : TLDiagram n m) :
    verticalReflect n m (rotate n m x) = (rotate m n).symm (verticalReflect n m x) := by
  ext : 1
  · simp [PlanarMatching.reflect_rotate, PlanarMatching.cast_rotate_symm]
  · simp

/-- Horizontal reflection exchanges the two corner drags: mirroring a diagram after dragging its
bottom-right corner up is dragging the bottom-left corner of the mirrored diagram up. -/
theorem reflect_dragRight (x : TLDiagram (n + 1) m) :
    reflect n (m + 1) (dragRight n m x) = dragLeft n m (reflect (n + 1) m x) := by
  ext : 1
  · simp only [matching_reflect, matching_dragRight, matching_dragLeft]
    rw [pow_succ', Perm.mul_apply, Equiv.symm_apply_apply, PlanarMatching.cast_rotate_pow,
      PlanarMatching.cast_reflect]
    -- The two sides differ only in writing the number of points as `n + (m + 1)` or `n + m + 1`.
    rfl
  · simp

/-- Vertical reflection turns dragging the bottom-right corner up into dragging the top-right
corner down. -/
theorem verticalReflect_dragRight (x : TLDiagram (n + 1) m) :
    verticalReflect n (m + 1) (dragRight n m x) =
      (dragRight m n).symm (verticalReflect (n + 1) m x) := by
  ext : 1
  · simp [← PlanarMatching.cast_reflect]
  · simp

/-- Vertical reflection turns dragging the bottom-left corner up into dragging the top-left
corner down. -/
theorem verticalReflect_dragLeft (x : TLDiagram (n + 1) m) :
    verticalReflect n (m + 1) (dragLeft n m x) =
      (dragLeft m n).symm (verticalReflect (n + 1) m x) := by
  ext : 1
  · simp [← PlanarMatching.cast_reflect, PlanarMatching.reflect_rotate_symm,
      PlanarMatching.cast_rotate]
  · simp

/-- Vertical reflection turns dragging the top-right corner down into dragging the bottom-right
corner up. -/
theorem verticalReflect_dragRight_symm (x : TLDiagram n (m + 1)) :
    verticalReflect (n + 1) m ((dragRight n m).symm x) =
      dragRight m n (verticalReflect n (m + 1) x) := by
  apply (verticalReflect m (n + 1)).injective
  rw [verticalReflect_verticalReflect, verticalReflect_dragRight, verticalReflect_verticalReflect]

/-- Vertical reflection turns dragging the top-left corner down into dragging the bottom-left
corner up. -/
theorem verticalReflect_dragLeft_symm (x : TLDiagram n (m + 1)) :
    verticalReflect (n + 1) m ((dragLeft n m).symm x) =
      dragLeft m n (verticalReflect n (m + 1) x) := by
  apply (verticalReflect m (n + 1)).injective
  rw [verticalReflect_verticalReflect, verticalReflect_dragLeft, verticalReflect_verticalReflect]

/-! ### The identity, the cup and the cap -/

/-- The **identity diagram** on `n` strands: each bottom point is joined to the top point straight
above it, with no circles. In the counterclockwise numbering the bottom point `i` is joined to the
top point `2n - 1 - i`, so the matching is the fully nested `TauCeti.PlanarMatching.nested`. -/
def id (n : ℕ) : TLDiagram n n :=
  ⟨PlanarMatching.nested n, 0⟩

/-- The matching of the identity diagram is the fully nested one. -/
@[simp]
theorem matching_id (n : ℕ) : (id n).matching = PlanarMatching.nested n := (rfl)

theorem id_matching_val (n : ℕ) : (id n).matching.val.val = Fin.revPerm :=
  PlanarMatching.nested_val n

@[simp]
theorem circles_id (n : ℕ) : (id n).circles = 0 := (rfl)

/-- The circle-free diagram of the fully nested matching is the identity diagram. -/
theorem mk_nested_zero (n : ℕ) : (⟨PlanarMatching.nested n, 0⟩ : TLDiagram n n) = id n := (rfl)

/-- The identity diagram is symmetric under vertical reflection. -/
@[simp]
theorem verticalReflect_id (n : ℕ) : verticalReflect n n (id n) = id n := by
  ext : 1
  · ext a
    simp
  · simp

/-- The identity diagram is symmetric under horizontal reflection. -/
@[simp]
theorem reflect_id (n : ℕ) : reflect n n (id n) = id n := by
  ext : 1
  · rw [matching_reflect, matching_id, PlanarMatching.reflect_nested,
      PlanarMatching.rotate_pow_nested]
  · simp

/-- The **cup** `0 → 2`, joining the two top points, with no circles. -/
def cup : TLDiagram 0 2 :=
  ⟨⟨⟨swap 0 1, by decide⟩, by decide⟩, 0⟩

@[simp]
theorem cup_matching_val : cup.matching.val.val = swap 0 1 := (rfl)

/-- The matching of the cup is the fully nested matching of two points. -/
theorem cup_matching : cup.matching = PlanarMatching.nested 1 :=
  (PlanarMatching.subsingleton_of_le_two le_rfl).elim _ _

@[simp]
theorem circles_cup : cup.circles = 0 := (rfl)

/-- The **cap** `2 → 0`, joining the two bottom points, with no circles. -/
def cap : TLDiagram 2 0 :=
  ⟨⟨⟨swap 0 1, by decide⟩, by decide⟩, 0⟩

@[simp]
theorem cap_matching_val : cap.matching.val.val = swap 0 1 := (rfl)

/-- The matching of the cap is the fully nested matching of two points. -/
theorem cap_matching : cap.matching = PlanarMatching.nested 1 :=
  (PlanarMatching.subsingleton_of_le_two le_rfl).elim _ _

@[simp]
theorem circles_cap : cap.circles = 0 := (rfl)

/-- Turning the cup upside down gives the cap. -/
@[simp]
theorem verticalReflect_cup : verticalReflect 0 2 cup = cap := by
  ext : 1
  · refine Subtype.ext (Subtype.ext ?_)
    simp only [matching_verticalReflect, PlanarMatching.coe_cast_apply,
      PlanarMatching.coe_reflect_apply, PerfectMatching.congr_trans, PerfectMatching.congr_val,
      cup_matching_val, cap_matching_val]
    decide
  · simp

/-- Turning the cap upside down gives the cup. -/
@[simp]
theorem verticalReflect_cap : verticalReflect 2 0 cap = cup := by
  ext : 1
  · refine Subtype.ext (Subtype.ext ?_)
    simp only [matching_verticalReflect, PlanarMatching.coe_cast_apply,
      PlanarMatching.coe_reflect_apply, PerfectMatching.congr_trans, PerfectMatching.congr_val,
      cup_matching_val, cap_matching_val]
    decide
  · simp

/-- The cup is symmetric under horizontal reflection. -/
@[simp]
theorem reflect_cup : reflect 0 2 cup = cup :=
  TLDiagram.ext ((PlanarMatching.subsingleton_of_le_two le_rfl).elim _ _) (circles_reflect _)

/-- The cap is symmetric under horizontal reflection. -/
@[simp]
theorem reflect_cap : reflect 2 0 cap = cap :=
  TLDiagram.ext ((PlanarMatching.subsingleton_of_le_two le_rfl).elim _ _) (circles_reflect _)

/-- Dragging the bottom-right corner of the identity on one strand up gives the cup. -/
theorem dragRight_id_one : dragRight 0 1 (id 1) = cup := by
  ext : 1
  · refine Subtype.ext (Subtype.ext ?_)
    simp only [matching_dragRight, PlanarMatching.coe_cast_apply, PerfectMatching.congr_val,
      cup_matching_val, id_matching_val]
    decide
  · simp

/-- Dragging the bottom-left corner of the identity on one strand up gives the cup. -/
theorem dragLeft_id_one : dragLeft 0 1 (id 1) = cup := by
  ext : 1
  · refine Subtype.ext (Subtype.ext ?_)
    simp only [matching_dragLeft, PlanarMatching.coe_cast_apply,
      PlanarMatching.coe_rotate_symm_apply, PerfectMatching.congr_trans, PerfectMatching.congr_val,
      cup_matching_val, id_matching_val]
    decide
  · simp

/-- Dragging the top-right corner of the identity on one strand down gives the cap. -/
theorem dragRight_symm_id_one : (dragRight 1 0).symm (id 1) = cap := by
  ext : 1
  · refine Subtype.ext (Subtype.ext ?_)
    simp only [matching_dragRight_symm, PlanarMatching.coe_cast_apply, PerfectMatching.congr_val,
      cap_matching_val, id_matching_val]
    decide
  · simp

/-! ### Reading the boundary row by row -/

/-- **The matching of a diagram, read row by row**: a perfect matching of `Fin n ⊕ Fin m` in which
`Sum.inl i` is the bottom point in position `i` and `Sum.inr j` is the top point in position `j`,
both counted from the left. The circles are forgotten. The counterclockwise numbering of the
boundary runs along the top from right to left, so the two readings correspond under
`TauCeti.finSumFinRevEquiv`. -/
def rowMatching (x : TLDiagram n m) : PerfectMatching (Fin n ⊕ Fin m) :=
  PerfectMatching.congr (finSumFinRevEquiv n m (n + m) rfl).symm x.matching.val

/-- The matching read row by row is the matching of the counterclockwise numbering, transported to
the two rows. -/
theorem rowMatching_def (x : TLDiagram n m) :
    x.rowMatching =
      PerfectMatching.congr (finSumFinRevEquiv n m (n + m) rfl).symm x.matching.val := (rfl)

/-- Read row by row, a diagram joins two boundary points exactly when it joins their positions in
the counterclockwise numbering. -/
@[simp]
theorem finSumFinRevEquiv_rowMatching_val (x : TLDiagram n m) (y : Fin n ⊕ Fin m) :
    finSumFinRevEquiv n m (n + m) rfl (x.rowMatching.val y) =
      x.matching.val.val (finSumFinRevEquiv n m (n + m) rfl y) := by
  rw [rowMatching, PerfectMatching.congr_val_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- Two diagrams join the same points, read row by row, exactly when they have the same matching. -/
@[simp]
theorem rowMatching_eq_rowMatching_iff {x y : TLDiagram n m} :
    x.rowMatching = y.rowMatching ↔ x.matching = y.matching := by
  rw [rowMatching, rowMatching, Equiv.apply_eq_iff_eq, ← Subtype.ext_iff]

/-- Read row by row, the identity diagram joins each bottom point to the top point in the same
position, straight above it. -/
@[simp]
theorem id_rowMatching_val (n : ℕ) (x : Fin n ⊕ Fin n) : (id n).rowMatching.val x = x.swap := by
  apply (finSumFinRevEquiv n n (n + n) rfl).injective
  rw [finSumFinRevEquiv_rowMatching_val, id_matching_val, Fin.revPerm_apply, finSumFinRevEquiv_swap]

/-- `TauCeti.TLDiagram.finSumFinRevEquiv_rowMatching_val` with the number `n + m` of boundary points
written as `k`. -/
private theorem finSumFinRevEquiv_rowMatching_val_of_eq {k : ℕ} (h : n + m = k) (x : TLDiagram n m)
    (y : Fin n ⊕ Fin m) :
    finSumFinRevEquiv n m k h (x.rowMatching.val y) =
      (PlanarMatching.cast h x.matching).val.val (finSumFinRevEquiv n m k h y) := by
  subst h
  simp

/-- Read row by row, vertical reflection exchanges the two rows: the bottom point in position `i`
becomes the top point in position `i`, and the other way round. -/
@[simp]
theorem verticalReflect_rowMatching_val (x : TLDiagram n m) (y : Fin m ⊕ Fin n) :
    (verticalReflect n m x).rowMatching.val y = (x.rowMatching.val y.swap).swap := by
  obtain ⟨y, rfl⟩ := Sum.swap_rightInverse.surjective y
  apply (finSumFinRevEquiv m n (m + n) rfl).injective
  simp only [finSumFinRevEquiv_rowMatching_val_of_eq, finSumFinRevEquiv_swap,
    matching_verticalReflect, PlanarMatching.cast_reflect, PlanarMatching.cast_cast,
    PlanarMatching.reflect_apply_val_apply, Sum.swap_swap]

/-- Read row by row, horizontal reflection reverses each of the two rows. -/
@[simp]
theorem reflect_rowMatching_val (x : TLDiagram n m) (y : Fin n ⊕ Fin m) :
    (reflect n m x).rowMatching.val y =
      (x.rowMatching.val (y.map Fin.rev Fin.rev)).map Fin.rev Fin.rev := by
  obtain ⟨y, rfl⟩ := (Fin.rev_surjective.sumMap Fin.rev_surjective) y
  have hy : (y.map Fin.rev Fin.rev).map Fin.rev Fin.rev = y := by rcases y with i | j <;> simp
  apply (finSumFinRevEquiv n m (n + m) rfl).injective
  simp only [finSumFinRevEquiv_rowMatching_val, finSumFinRevEquiv_map_rev, hy, matching_reflect,
    PlanarMatching.coe_rotate_pow_apply, PerfectMatching.congr_val_apply_apply,
    PlanarMatching.reflect_apply_val_apply]

end TLDiagram

/-- Horizontal reflection exchanges the two distinct diagrams `3 → 1` built from a cap and a
strand: it sends the cap on the two left points, `{0, 1}, {2, 3}`, to the cap on the two right
points, `{0, 3}, {1, 2}`. So it does not fix every diagram built from cups, caps and strands. -/
example (x y : TLDiagram 3 1) (hx : x.matching.val.val = swap 0 1 * swap 2 3)
    (hy : y.matching.val.val = swap 0 3 * swap 1 2) (hc : x.circles = y.circles) :
    TLDiagram.reflect 3 1 x = y ∧ x ≠ y := by
  refine ⟨TLDiagram.ext (PlanarMatching.ext fun a => ?_) hc, fun h => ?_⟩
  · simp only [TLDiagram.matching_reflect, PlanarMatching.coe_rotate_pow_apply,
      PlanarMatching.coe_reflect_apply, PerfectMatching.congr_trans, PerfectMatching.congr_val,
      hx, hy]
    revert a
    decide
  · have := congrArg (fun z : TLDiagram 3 1 => z.matching.val.val 0) h
    simp only [hx, hy] at this
    exact absurd this (by decide)

/-- The rotation of the identity diagram on two strands, `{0, 3}, {1, 2}`, is the diagram
`{1, 0}, {2, 3}`: a cap on the bottom points followed by a cup on the top points. -/
example : (TLDiagram.rotate 2 2 (TLDiagram.id 2)).matching.val.val = swap 0 1 * swap 2 3 := by
  simp only [TLDiagram.matching_rotate, PlanarMatching.coe_rotate_apply, PerfectMatching.congr_val,
    TLDiagram.id_matching_val]
  decide

end TauCeti
