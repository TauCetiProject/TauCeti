/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SymplecticOLattice.StarOrder
public import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# Real symplectic spaces of integral symplectic lattices

Extending the ambient rational pairing to the reals gives a symplectic form. The real vector
space is canonically the real scalar extension of the underlying integer lattice. The comparison
of scalar extensions via `SymplecticOLattice.baseChangeEquiv` and its compatibility with the
pairing and order action hold over any commutative rational algebra.
-/

public section

noncomputable section

open scoped TensorProduct

namespace TauCeti.SymplecticOLattice

variable {O V : Type*} [Ring O] [StarRing O] [AddCommGroup V] [Module ℚ V] [Module O V]
  (L : SymplecticOLattice O V)

/-- The real scalar extension of the rational symplectic pairing. -/
def realForm : SymplecticForm (ℝ ⊗[ℚ] V) where
  toBilinForm := L.pairing.baseChange ℝ
  isAlt := L.isAlt.baseChange
  nondegenerate := L.nondegenerate.baseChange ℝ

@[simp]
theorem realForm_toBilinForm : L.realForm.toBilinForm = L.pairing.baseChange ℝ := (rfl)

/-- The real symplectic form depends only on the rational pairing. -/
theorem realForm_eq_of_pairing_eq {O' : Type*} [Ring O'] [StarRing O'] [Module O' V]
    (M : SymplecticOLattice O' V) (h : M.pairing = L.pairing) : M.realForm = L.realForm :=
  SymplecticForm.toBilinForm_injective (by simp [h])

section StarOrder

variable {B W : Type*} [Ring B] [StarRing B] [Algebra ℚ B] [AddCommGroup W]
  [Module ℚ W] [Module B W] {O₁ O₂ : StarOrder B}

/-- The real symplectic form is unchanged by restriction of the order. -/
@[simp]
theorem realForm_ofSubOrder (L : SymplecticOLattice O₁ W) (h : O₂ ≤ O₁) :
    (L.ofSubOrder h).realForm = L.realForm :=
  L.realForm_eq_of_pairing_eq _ (by simp)

end StarOrder

variable {W : Type*} [AddCommGroup W] [Module ℚ W]

/-- The scalar-order adapter preserves the real symplectic form. -/
@[simp]
theorem realForm_ofInt (L : SymplecticOLattice ℤ W) : L.ofInt.realForm = L.realForm :=
  L.realForm_eq_of_pairing_eq _ (by simp)

end TauCeti.SymplecticOLattice
