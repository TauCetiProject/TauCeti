/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.Basic
public import TauCeti.RingTheory.IntegralOrder.Star.Order

/-!
# Change of order for symplectic lattices

A symplectic lattice stable under a full star-order in a rational algebra is also a symplectic
lattice for every full star-suborder. The adjointness identity extends from the order to the
whole rational algebra because the order spans it over the rationals.
An integer symplectic lattice can also be viewed as a lattice for `StarOrder.int`, with
the same underlying lattice, pairing, dual, and dual index.
-/

public section

namespace TauCeti.SymplecticOLattice

variable {B V : Type*} [Ring B] [StarRing B] [Algebra ℚ B]
  [AddCommGroup V] [Module ℚ V] [Module B V]
  {O O' : StarOrder B} (L : SymplecticOLattice O V)

/-- The order-adjoint identity on the rationalized pairing holds for the whole algebra. -/
theorem adjoint_algebra (b : B) (x y : V) : L.pairing (b • x) y = L.pairing x (star b • y) := by
  have hb : b ∈ Submodule.span ℚ (O : Set B) := by
    exact O.isOrder.span_eq_top ▸ Submodule.mem_top
  induction hb using Submodule.span_induction with
  | mem a ha => exact L.adjoint ⟨a, ha⟩ x y
  | zero => simp
  | add a c _ _ ha hc => simp [add_smul, ha, hc]
  | smul r a _ ha => simp [smul_assoc, ha]

/-- Restrict a symplectic lattice to a smaller full star-order, keeping the lattice and pairing. -/
def ofSubOrder (h : O' ≤ O) : SymplecticOLattice O' V where
  toSubmodule :=
    { L.toSubmodule.toAddSubgroup with
      smul_mem' := fun a _ hx => L.toSubmodule.smul_mem (⟨a, h a.property⟩ : O) hx }
  isFullLattice := L.isFullLattice
  pairing := L.pairing
  isAlt := L.isAlt
  nondegenerate := L.nondegenerate
  integral := L.integral
  adjoint a x y := L.adjoint ⟨a, h a.property⟩ x y

@[simp]
theorem mem_ofSubOrder (h : O' ≤ O) (x : V) :
    x ∈ (L.ofSubOrder h).toSubmodule ↔ x ∈ L.toSubmodule := Iff.rfl

@[simp]
theorem pairing_ofSubOrder (h : O' ≤ O) : (L.ofSubOrder h).pairing = L.pairing := (rfl)

@[simp]
theorem lattice_ofSubOrder (h : O' ≤ O) : (L.ofSubOrder h).lattice = L.lattice := by
  ext x
  rw [mem_lattice, mem_ofSubOrder, mem_lattice]

/-- The dual lattices before and after restriction of the order have the same elements. -/
@[simp]
theorem mem_dual_ofSubOrder (h : O' ≤ O) (x : V) :
    x ∈ (L.ofSubOrder h).dual ↔ x ∈ L.dual := by
  simp [mem_dual]

/-- The dual index is independent of restriction to a full star-suborder. -/
@[simp]
theorem dualIndex_ofSubOrder (h : O' ≤ O) : (L.ofSubOrder h).dualIndex = L.dualIndex :=
  L.dualIndex_congr _ (L.lattice_ofSubOrder h) (L.pairing_ofSubOrder h)

section Int

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- Regard a symplectic integer lattice as a lattice for the scalar star-order in the rationals. -/
def ofInt (L : SymplecticOLattice ℤ W) : SymplecticOLattice StarOrder.int W where
  toSubmodule :=
    { L.toSubmodule.toAddSubgroup with
      smul_mem' := by
        intro a x hx
        obtain ⟨m, hm⟩ := StarOrder.mem_int.mp a.property
        -- The scalar-order action is the restriction of rational scalar multiplication.
        change (a : ℚ) • x ∈ L.toSubmodule
        rw [← hm, Int.cast_smul_eq_zsmul]
        exact L.toSubmodule.smul_mem m hx }
  isFullLattice := L.isFullLattice
  pairing := L.pairing
  isAlt := L.isAlt
  nondegenerate := L.nondegenerate
  integral := L.integral
  adjoint := by
    intro a x y
    -- The star of an element of the scalar order has the same underlying rational number.
    change L.pairing ((a : ℚ) • x) y = L.pairing x (star (a : ℚ) • y)
    simp [star_trivial]

@[simp]
theorem mem_ofInt (L : SymplecticOLattice ℤ W) (x : W) :
    x ∈ L.ofInt.toSubmodule ↔ x ∈ L.toSubmodule := Iff.rfl

@[simp]
theorem pairing_ofInt (L : SymplecticOLattice ℤ W) : L.ofInt.pairing = L.pairing := (rfl)

@[simp]
theorem lattice_ofInt (L : SymplecticOLattice ℤ W) : L.ofInt.lattice = L.lattice := by
  ext x
  simp

@[simp]
theorem mem_dual_ofInt (L : SymplecticOLattice ℤ W) (x : W) :
    x ∈ L.ofInt.dual ↔ x ∈ L.dual := by
  simp [mem_dual]

/-- The scalar-order adapter preserves the dual index. -/
@[simp]
theorem dualIndex_ofInt (L : SymplecticOLattice ℤ W) : L.ofInt.dualIndex = L.dualIndex :=
  L.dualIndex_congr _ L.lattice_ofInt L.pairing_ofInt

end Int

end TauCeti.SymplecticOLattice
