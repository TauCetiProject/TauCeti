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

Let `L` be a symplectic lattice over a ring `O` with involution, in a rational vector space `V`. If
another ring `O'` with involution acts on `V` through elements of `O`, compatibly with the
involutions, then `L` is also a symplectic `O'`-lattice, with the same underlying lattice, pairing,
dual, and dual index: this is `TauCeti.SymplecticOLattice.changeOrder`.

In particular, a symplectic lattice stable under a full star-order in a rational algebra is also a
symplectic lattice for every full star-suborder, and an integer symplectic lattice can be viewed as
a lattice for `StarOrder.int`. The adjointness identity extends from a full star-order to the whole
rational algebra because the order spans it over the rationals.

## Main definitions

* `TauCeti.SymplecticOLattice.changeOrder`: change of the ring acting on a symplectic lattice.
* `TauCeti.SymplecticOLattice.ofSubOrder`: restriction to a full star-suborder.
* `TauCeti.SymplecticOLattice.ofInt`: an integer symplectic lattice as a lattice for
  `StarOrder.int`.
-/

public section

namespace TauCeti.SymplecticOLattice

section ChangeOrder

variable {O O' V : Type*} [Ring O] [StarRing O] [Ring O'] [StarRing O']
  [AddCommGroup V] [Module ℚ V] [Module O V] [Module O' V] (L : SymplecticOLattice O V)
  (f : O' → O) (hf : ∀ (a : O') (x : V), f a • x = a • x)
  (hstar : ∀ (a : O') (x : V), star (f a) • x = star a • x)

/-- **Change of order for a symplectic lattice**: if every `a : O'` acts on `V` as `f a : O`, and
`star a` acts as `star (f a)`, then a symplectic `O`-lattice is a symplectic `O'`-lattice with the
same vectors and pairing. -/
def changeOrder : SymplecticOLattice O' V where
  toSubmodule :=
    { L.toSubmodule.toAddSubgroup with
      smul_mem' := fun a x hx ↦ by
        rw [← hf]
        exact L.toSubmodule.smul_mem _ hx }
  isFullLattice := L.isFullLattice
  pairing := L.pairing
  isAlt := L.isAlt
  nondegenerate := L.nondegenerate
  integral := L.integral
  adjoint a x y := by rw [← hf, L.adjoint, hstar]

@[simp]
theorem mem_changeOrder {x : V} :
    x ∈ (L.changeOrder f hf hstar).toSubmodule ↔ x ∈ L.toSubmodule := Iff.rfl

@[simp]
theorem pairing_changeOrder : (L.changeOrder f hf hstar).pairing = L.pairing := (rfl)

@[simp]
theorem lattice_changeOrder : (L.changeOrder f hf hstar).lattice = L.lattice := by
  ext x
  simp

/-- The dual lattices before and after a change of order have the same elements. -/
@[simp]
theorem mem_dual_changeOrder {x : V} : x ∈ (L.changeOrder f hf hstar).dual ↔ x ∈ L.dual := by
  simp [mem_dual]

/-- The dual index is independent of a change of order. -/
@[simp]
theorem dualIndex_changeOrder : (L.changeOrder f hf hstar).dualIndex = L.dualIndex :=
  L.dualIndex_congr _ (L.lattice_changeOrder f hf hstar) (L.pairing_changeOrder f hf hstar)

end ChangeOrder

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
def ofSubOrder (h : O' ≤ O) : SymplecticOLattice O' V :=
  -- both orders act by restriction of the action of `B`
  L.changeOrder (fun a ↦ ⟨a, h a.property⟩) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp]
theorem mem_ofSubOrder (h : O' ≤ O) (x : V) :
    x ∈ (L.ofSubOrder h).toSubmodule ↔ x ∈ L.toSubmodule := by
  simp [ofSubOrder]

@[simp]
theorem pairing_ofSubOrder (h : O' ≤ O) : (L.ofSubOrder h).pairing = L.pairing := by
  simp [ofSubOrder]

@[simp]
theorem lattice_ofSubOrder (h : O' ≤ O) : (L.ofSubOrder h).lattice = L.lattice := by
  simp [ofSubOrder]

/-- The dual lattices before and after restriction of the order have the same elements. -/
@[simp]
theorem mem_dual_ofSubOrder (h : O' ≤ O) (x : V) :
    x ∈ (L.ofSubOrder h).dual ↔ x ∈ L.dual := by
  simp [ofSubOrder]

/-- The dual index is independent of restriction to a full star-suborder. -/
@[simp]
theorem dualIndex_ofSubOrder (h : O' ≤ O) : (L.ofSubOrder h).dualIndex = L.dualIndex := by
  simp [ofSubOrder]

section Int

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- Regard a symplectic integer lattice as a lattice for the scalar star-order in the rationals. -/
def ofInt (L : SymplecticOLattice ℤ W) : SymplecticOLattice StarOrder.int W :=
  have hsmul (a : StarOrder.int) (x : W) : (a : ℚ).num • x = a • x := by
    obtain ⟨m, hm⟩ := StarOrder.mem_int.mp a.property
    -- The scalar-order action is the restriction of rational scalar multiplication.
    change (a : ℚ).num • x = (a : ℚ) • x
    rw [← hm, Rat.num_intCast, Int.cast_smul_eq_zsmul]
  L.changeOrder (fun a ↦ (a : ℚ).num) hsmul fun a x ↦ by
    have ha : star a = a := Subtype.ext (star_trivial (a : ℚ))
    rw [star_trivial, ha, hsmul]

@[simp]
theorem mem_ofInt (L : SymplecticOLattice ℤ W) (x : W) :
    x ∈ L.ofInt.toSubmodule ↔ x ∈ L.toSubmodule := by
  simp [ofInt]

@[simp]
theorem pairing_ofInt (L : SymplecticOLattice ℤ W) : L.ofInt.pairing = L.pairing := by
  simp [ofInt]

@[simp]
theorem lattice_ofInt (L : SymplecticOLattice ℤ W) : L.ofInt.lattice = L.lattice := by
  simp [ofInt]

@[simp]
theorem mem_dual_ofInt (L : SymplecticOLattice ℤ W) (x : W) :
    x ∈ L.ofInt.dual ↔ x ∈ L.dual := by
  simp [ofInt]

/-- The scalar-order adapter preserves the dual index. -/
@[simp]
theorem dualIndex_ofInt (L : SymplecticOLattice ℤ W) : L.ofInt.dualIndex = L.dualIndex := by
  simp [ofInt]

end Int

end TauCeti.SymplecticOLattice
