/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.PlanePartition.Basic
public import TauCeti.Combinatorics.Young.Rect.PlanePartition

/-!
# Plane partitions in a box

A plane partition lies in the `a × b × c` box when it has at most `a` rows, at most `b` columns
and entries at most `c`. This file compares the plane partitions `TauCeti.PlanePartition` with this
property, which are arrays on all of `ℕ × ℕ`, with the box model `TauCeti.BoxPlanePartition a b c`,
the antitone maps `Fin a × Fin b → Fin (c + 1)`. Restriction to the first `a` rows and `b` columns
and extension by zero are inverse to each other, because a plane partition in the box vanishes
outside these rows and columns, and they preserve the size. The sides of the box may be zero.

In particular the plane partitions in a box form a finite type.

## Main definitions

* `TauCeti.PlanePartition.IsInBox a b c`: the plane partitions in the `a × b × c` box.
* `TauCeti.BoxPlanePartition.zeroExtend`: the extension by zero of an antitone map
  `Fin a × Fin b → Fin (c + 1)` to a plane partition.
* `TauCeti.PlanePartition.boxEquiv a b c`: the equivalence, by restriction and extension by zero, of
  the plane partitions in the `a × b × c` box with `TauCeti.BoxPlanePartition a b c`.

## Main results

* `TauCeti.PlanePartition.isInBox_iff`: a plane partition lies in the box if and only if its nonzero
  entries lie in the first `a` rows and `b` columns and are at most `c`.
* `TauCeti.PlanePartition.sum_boxEquiv`, `TauCeti.BoxPlanePartition.size_zeroExtend`: restriction to
  the box and extension by zero preserve the size.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Section 7.21, p. 372.
* D. M. Bressoud, *Proofs and Confirmations*, Chapter 3.
* C. Defant (AxiomProver), the repository `AxiomMath/EnumerativeCombinatorics`, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`, Apache-2.0. In
  `EnumerativeCombinatorics/PlanePartition/MacMahonBox.lean` the box is a condition on the solid
  diagram; `TauCeti.PlanePartition.IsInBox` is the right-hand side of its
  `PlanePartition.diagram_subset_box_iff`, and `TauCeti.PlanePartition.isInBox_iff` follows its
  `PlanePartition.diagram_subset_box_iff_forall_pos`.
-/

public section

namespace TauCeti

variable {a b c : ℕ}

namespace PlanePartition

variable {π : PlanePartition}

/-- A plane partition **lies in the `a × b × c` box** when it has at most `a` rows, at most `b`
columns and largest part at most `c`. -/
def IsInBox (a b c : ℕ) (π : PlanePartition) : Prop :=
  π.numRows ≤ a ∧ π.numCols ≤ b ∧ π.maxPart ≤ c

theorem isInBox_def : π.IsInBox a b c ↔ π.numRows ≤ a ∧ π.numCols ≤ b ∧ π.maxPart ≤ c :=
  (Iff.rfl)

/-- A plane partition lies in the `a × b × c` box if and only if each nonzero entry lies in the
first `a` rows and in the first `b` columns and is at most `c`. -/
theorem isInBox_iff :
    π.IsInBox a b c ↔ ∀ i j, π (i, j) ≠ 0 → i < a ∧ j < b ∧ π (i, j) ≤ c := by
  rw [isInBox_def, numRows_le_iff, numCols_le_iff, maxPart_le_iff]
  grind

/-- A plane partition in a box lies in every larger box. -/
theorem IsInBox.mono {a' b' c' : ℕ} (h : π.IsInBox a b c) (ha : a ≤ a') (hb : b ≤ b')
    (hc : c ≤ c') : π.IsInBox a' b' c' :=
  ⟨h.1.trans ha, h.2.1.trans hb, h.2.2.trans hc⟩

@[simp]
theorem isInBox_zero (a b c : ℕ) : (0 : PlanePartition).IsInBox a b c := by simp [isInBox_def]

/-- A box with a side equal to zero contains only the empty plane partition. -/
theorem isInBox_iff_eq_zero (h : a = 0 ∨ b = 0 ∨ c = 0) : π.IsInBox a b c ↔ π = 0 := by
  refine ⟨fun hπ => ?_, fun hπ => hπ ▸ isInBox_zero a b c⟩
  obtain ⟨ha, hb, hc⟩ := hπ
  rcases h with rfl | rfl | rfl
  exacts [numRows_eq_zero.1 (Nat.le_zero.1 ha), numCols_eq_zero.1 (Nat.le_zero.1 hb),
    maxPart_eq_zero.1 (Nat.le_zero.1 hc)]

/-- The transpose exchanges the first two sides of the box. -/
@[simp]
theorem isInBox_transpose : π.transpose.IsInBox a b c ↔ π.IsInBox b a c := by
  simp [isInBox_def, and_left_comm]

/-- The size of a plane partition in the box is the sum of its entries in the first `a` rows and
`b` columns. -/
theorem IsInBox.size_eq_sum (h : π.IsInBox a b c) :
    π.size = ∑ p : Fin a × Fin b, π (p.1, p.2) := by
  have hzero : ∀ x ∉ (YoungDiagram.rect a b).cells, π x = 0 := fun x hx => by
    have := isInBox_iff.1 h x.1 x.2
    grind [YoungDiagram.mem_cells, YoungDiagram.mem_rect]
  rw [PlanePartition.size_eq_sum hzero, YoungDiagram.sum_cells_rect]

end PlanePartition

namespace BoxPlanePartition

/-- The **extension by zero** of an antitone map `π : Fin a × Fin b → Fin (c + 1)`: the plane
partition with the values of `π` in the first `a` rows and `b` columns, and zero elsewhere. -/
noncomputable def zeroExtend (π : BoxPlanePartition a b c) : PlanePartition where
  entries := Finsupp.indicator (YoungDiagram.rect a b).cells fun x hx =>
    have h := YoungDiagram.mem_rect.1 ((YoungDiagram.mem_cells x).1 hx)
    π.val (⟨x.1, h.1⟩, ⟨x.2, h.2⟩)
  antitone_entries x y hxy := by
    simp only [Finsupp.indicator_apply, YoungDiagram.mem_cells, YoungDiagram.mem_rect]
    by_cases hy : y.1 < a ∧ y.2 < b
    · have hx : x.1 < a ∧ x.2 < b := ⟨hxy.1.trans_lt hy.1, hxy.2.trans_lt hy.2⟩
      rw [dite_eq_left hx, dite_eq_left hy]
      exact Fin.le_def.1 (π.property ⟨hxy.1, hxy.2⟩)
    · rw [dite_eq_right hy]
      exact Nat.zero_le _

theorem zeroExtend_apply (π : BoxPlanePartition a b c) (x : ℕ × ℕ) :
    π.zeroExtend x =
      if h : x.1 < a ∧ x.2 < b then (π.val (⟨x.1, h.1⟩, ⟨x.2, h.2⟩) : ℕ) else 0 :=
  (congrFun (PlanePartition.coe_mk _ _) x).trans <| by
    simp only [Finsupp.indicator_apply, YoungDiagram.mem_cells, YoungDiagram.mem_rect]

/-- The extension by zero has the values of the given map in the first `a` rows and `b`
columns. -/
@[simp]
theorem zeroExtend_apply_val (π : BoxPlanePartition a b c) (i : Fin a) (j : Fin b) :
    π.zeroExtend (i, j) = π.val (i, j) :=
  (zeroExtend_apply π _).trans (dite_eq_left ⟨i.isLt, j.isLt⟩)

/-- A map is determined by its extension by zero. -/
@[simp]
theorem zeroExtend_inj {π ρ : BoxPlanePartition a b c} : π.zeroExtend = ρ.zeroExtend ↔ π = ρ := by
  refine ⟨fun h => Subtype.ext (funext fun p => Fin.ext ?_), congrArg _⟩
  rw [← zeroExtend_apply_val π p.1 p.2, h, zeroExtend_apply_val]

/-- The extension by zero lies in the box. -/
@[simp]
theorem isInBox_zeroExtend (π : BoxPlanePartition a b c) : π.zeroExtend.IsInBox a b c := by
  refine PlanePartition.isInBox_iff.2 fun i j h => ?_
  rw [zeroExtend_apply] at h ⊢
  split_ifs at h ⊢ with hij
  · exact ⟨hij.1, hij.2, Nat.le_of_lt_succ (Fin.isLt _)⟩
  · exact absurd rfl h

/-- **The extension by zero preserves the size.** -/
@[simp]
theorem size_zeroExtend (π : BoxPlanePartition a b c) :
    π.zeroExtend.size = ∑ p, (π.val p : ℕ) := by
  simp [π.isInBox_zeroExtend.size_eq_sum]

end BoxPlanePartition

namespace PlanePartition

/-- **The box model.** The plane partitions in the `a × b × c` box are the antitone maps
`Fin a × Fin b → Fin (c + 1)`: restriction to the first `a` rows and `b` columns is inverse to
extension by zero. -/
noncomputable def boxEquiv (a b c : ℕ) :
    {π : PlanePartition // π.IsInBox a b c} ≃ BoxPlanePartition a b c where
  toFun π := ⟨fun p => ⟨π.val (p.1, p.2),
      Nat.lt_succ_of_le ((π.val.apply_le_maxPart _).trans π.property.2.2)⟩,
    fun _ _ h => Fin.le_def.2 (π.val.antitone ⟨h.1, h.2⟩)⟩
  invFun π := ⟨π.zeroExtend, π.isInBox_zeroExtend⟩
  left_inv π := by
    refine Subtype.ext (ext fun i j => ?_)
    have := isInBox_iff.1 π.property i j
    rw [BoxPlanePartition.zeroExtend_apply]
    grind
  right_inv π := Subtype.ext (funext fun p => Fin.ext (π.zeroExtend_apply_val p.1 p.2))

/-- The box model of a plane partition is its restriction. -/
@[simp]
theorem val_boxEquiv_apply (π : {π : PlanePartition // π.IsInBox a b c}) (p : Fin a × Fin b) :
    ((boxEquiv a b c π).val p : ℕ) = π.val (p.1, p.2) := (rfl)

/-- The plane partition with a given box model is the extension by zero. -/
@[simp]
theorem val_boxEquiv_symm_apply (π : BoxPlanePartition a b c) :
    ((boxEquiv a b c).symm π).val = π.zeroExtend := (rfl)

/-- **The box model preserves the size.** -/
theorem sum_boxEquiv (π : {π : PlanePartition // π.IsInBox a b c}) :
    ∑ p, ((boxEquiv a b c π).val p : ℕ) = π.val.size := by
  simp only [val_boxEquiv_apply, π.property.size_eq_sum]

/-- There are finitely many plane partitions in a box; they are enumerated through the box
model. -/
noncomputable instance (a b c : ℕ) : Fintype {π : PlanePartition // π.IsInBox a b c} :=
  Fintype.ofEquiv _ (boxEquiv a b c).symm

end PlanePartition

end TauCeti
