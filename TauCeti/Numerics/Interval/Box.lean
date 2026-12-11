/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Interval.Basic
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Boxes of intervals

A family `X` of nonempty closed intervals in a partially ordered type `α` determines the box
`TauCeti.box X`, the set of vectors whose coordinates lie in the corresponding intervals. In a
linearly ordered field, and more generally in a partially ordered division semiring with
`IsOrderedRing` and `MulPosReflectLT`, the vector of midpoints lies in the box. Over any index
type, a box is compact in a topological space in which closed intervals are compact, and convex in
an ordered module, such as a linearly ordered field over itself. Over a finite index type and a
densely linearly ordered topological space with the order topology and without least or greatest
element, such as `ℝ` or `ℚ`, the interior of a box is the product of the open intervals between the
endpoints.

## Main definitions

* `TauCeti.box`: the Cartesian product of a family of nonempty intervals.

## Main results

* `TauCeti.mem_box`: membership in a box is coordinatewise membership.
* `TauCeti.fst_mem_box`, `TauCeti.mid_mem_box`: the vector of lower endpoints lies in the box, and
  so does the vector of midpoints in a partially ordered division semiring with `IsOrderedRing` and
  `MulPosReflectLT`, such as a linearly ordered field.
* `TauCeti.box_mono`: containment of the component intervals gives containment of the boxes.
* `TauCeti.isCompact_box`: in a topological space in which closed intervals are compact, a box is
  compact.
* `TauCeti.convex_box`: in an ordered module, a box is convex.
* `TauCeti.interior_box`: over a finite index type, in a densely linearly ordered space with the
  order topology and no least or greatest element, the interior of a box is the product of the
  open intervals between the endpoints.
-/

public section

noncomputable section

namespace TauCeti

section PartialOrder

variable {ι α : Type*} [PartialOrder α]

/-- The Cartesian product of a family of nonempty intervals. -/
def box (X : ι → NonemptyInterval α) : Set (ι → α) :=
  Set.univ.pi fun i ↦ (X i : Set α)

/-- A box is the product of its component intervals. -/
theorem box_def (X : ι → NonemptyInterval α) :
    box X = Set.univ.pi fun i ↦ (X i : Set α) := by
  rw [box]

@[simp]
theorem mem_box {X : ι → NonemptyInterval α} {x : ι → α} :
    x ∈ box X ↔ ∀ i, x i ∈ X i := by
  simp [box]

/-- The lower endpoints form a point of the box. -/
theorem fst_mem_box (X : ι → NonemptyInterval α) :
    (fun i ↦ (X i).fst) ∈ box X :=
  mem_box.mpr fun i ↦ NonemptyInterval.mem_def.mpr ⟨le_rfl, (X i).fst_le_snd⟩

/-- Containment of the component intervals gives containment of the boxes. -/
theorem box_mono {X Y : ι → NonemptyInterval α}
    (hXY : ∀ i, X i ≤ Y i) : box X ⊆ box Y :=
  fun _ hx ↦ mem_box.mpr fun i ↦ NonemptyInterval.coe_subset_coe.mpr (hXY i) (mem_box.mp hx i)

end PartialOrder

/-- In a partially ordered division semiring with `IsOrderedRing` and `MulPosReflectLT`, such as a
linearly ordered field, the midpoint of a box lies in the box. -/
theorem mid_mem_box {ι α : Type*} [DivisionSemiring α] [PartialOrder α] [IsOrderedRing α]
    [MulPosReflectLT α] (X : ι → NonemptyInterval α) :
    (fun i ↦ ((X i).fst + (X i).snd) / 2) ∈ box X :=
  mem_box.mpr fun i ↦ NonemptyInterval.mem_def.mpr
    ⟨(le_div_iff₀ two_pos).2 (by rw [mul_two]; exact add_le_add_right (X i).fst_le_snd _),
      (div_le_iff₀ two_pos).2 (by rw [mul_two]; exact add_le_add_left (X i).fst_le_snd _)⟩

/-- In a partially ordered topological space in which closed intervals are compact, such as `ℝ`, a
box is compact. -/
theorem isCompact_box {ι α : Type*} [PartialOrder α] [TopologicalSpace α] [CompactIccSpace α]
    (X : ι → NonemptyInterval α) : IsCompact (box X) := by
  rw [box_def]
  exact isCompact_univ_pi fun i ↦ by rw [NonemptyInterval.coe_def]; exact isCompact_Icc

/-- A box is convex in a partially ordered module `α` over a partially ordered semiring `𝕜`, with
ordered addition and `PosSMulMono 𝕜 α`, such as a linearly ordered field over itself. -/
theorem convex_box {ι 𝕜 α : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid α]
    [PartialOrder α] [IsOrderedAddMonoid α] [Module 𝕜 α] [PosSMulMono 𝕜 α]
    (X : ι → NonemptyInterval α) : Convex 𝕜 (box X) := by
  rw [box_def]
  exact convex_pi fun i _ ↦ by rw [NonemptyInterval.coe_def]; exact convex_Icc _ _

/-- Over a finite index type, in a densely linearly ordered space with the order topology and no
least or greatest element, the interior of a box is the product of the open intervals between the
endpoints. -/
@[simp]
theorem interior_box {ι α : Type*} [Finite ι] [TopologicalSpace α] [LinearOrder α]
    [OrderTopology α] [DenselyOrdered α] [NoMinOrder α] [NoMaxOrder α]
    (X : ι → NonemptyInterval α) :
    interior (box X) = Set.univ.pi fun i ↦ Set.Ioo (X i).fst (X i).snd := by
  simp only [box_def, interior_pi_set Set.finite_univ, NonemptyInterval.coe_def, interior_Icc]

end TauCeti
