/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Interval.Basic
public import Mathlib.Topology.Algebra.Ring.Real

/-!
# Boxes of real intervals

A family `X` of nonempty compact real intervals determines the box `TauCeti.box X`, the set of
real vectors whose coordinates lie in the corresponding intervals. Over a finite index type, the
interior of a box is the product of the open intervals between the endpoints.

## Main definitions

* `TauCeti.box`: the Cartesian product of a family of nonempty real intervals.

## Main results

* `TauCeti.mem_box`: membership in a box is coordinatewise membership.
* `TauCeti.box_mono`: containment of the component intervals gives containment of the boxes.
* `TauCeti.interior_box`: over a finite index type, the interior of a box is the product of the
  open intervals between the endpoints.
-/

public section

noncomputable section

namespace TauCeti

/-- The Cartesian product of a family of nonempty real intervals. -/
def box {ι : Type*} (X : ι → NonemptyInterval ℝ) : Set (ι → ℝ) :=
  Set.univ.pi fun i ↦ (X i : Set ℝ)

/-- A box is the product of its component intervals. -/
theorem box_def {ι : Type*} (X : ι → NonemptyInterval ℝ) :
    box X = Set.univ.pi fun i ↦ (X i : Set ℝ) := by
  rw [box]

@[simp]
theorem mem_box {ι : Type*} {X : ι → NonemptyInterval ℝ} {x : ι → ℝ} :
    x ∈ box X ↔ ∀ i, x i ∈ X i := by
  simp [box]

/-- The lower endpoints form a point of the box. -/
theorem fst_mem_box {ι : Type*} (X : ι → NonemptyInterval ℝ) :
    (fun i ↦ (X i).fst) ∈ box X :=
  mem_box.mpr fun i ↦ NonemptyInterval.mem_def.mpr ⟨le_rfl, (X i).fst_le_snd⟩

/-- The midpoint of a box lies in the box. -/
theorem mid_mem_box {ι : Type*} (X : ι → NonemptyInterval ℝ) :
    (fun i ↦ ((X i).fst + (X i).snd) / 2) ∈ box X :=
  mem_box.mpr fun i ↦ NonemptyInterval.mem_def.mpr
    ⟨by linarith [(X i).fst_le_snd], by linarith [(X i).fst_le_snd]⟩

/-- Containment of the component intervals gives containment of the boxes. -/
theorem box_mono {ι : Type*} {X Y : ι → NonemptyInterval ℝ}
    (hXY : ∀ i, X i ≤ Y i) : box X ⊆ box Y :=
  fun _ hx ↦ mem_box.mpr fun i ↦ NonemptyInterval.coe_subset_coe.mpr (hXY i) (mem_box.mp hx i)

/-- Over a finite index type, the interior of a box is the product of the open intervals between
the endpoints. -/
@[simp]
theorem interior_box {ι : Type*} [Finite ι] (X : ι → NonemptyInterval ℝ) :
    interior (box X) = Set.univ.pi fun i ↦ Set.Ioo (X i).fst (X i).snd := by
  simp only [box_def, interior_pi_set Set.finite_univ, NonemptyInterval.coe_def, interior_Icc]

end TauCeti
