/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import TauCeti.Algebra.Homology.HomotopyCategory.ShiftSequence

/-!
# Homotopic morphisms of degree `n` induce the same map in homology

A morphism of cochain complexes `f : K ⟶ L⟦n⟧` induces, for `n + a = a'`, the map
`(homologyFunctor C _ 0).shiftMap f a a' : K.homology a ⟶ L.homology a'`. This file proves that this
map depends on `f` only up to chain homotopy, and that a square with two morphisms of degree `n`
which commutes up to homotopy gives a commutative square in homology.

## Main results

* `Homotopy.homologyFunctor_shiftMap_eq`: homotopic morphisms of degree `n` induce the same map.
* `CochainComplex.homologyMap_comp_homologyFunctor_shiftMap_of_homotopy`: a square with two
  morphisms of degree `n` which commutes up to homotopy commutes in homology.
-/

public section

open CategoryTheory HomologicalComplex

variable {C : Type*} [Category* C] [Preadditive C] [CategoryWithHomology C]

/-- Homotopic morphisms `K ⟶ L⟦n⟧` induce the same map `K.homology a ⟶ L.homology a'`. -/
theorem Homotopy.homologyFunctor_shiftMap_eq {K L : CochainComplex C ℤ} {n : ℤ} {f g : K ⟶ L⟦n⟧}
    (h : Homotopy f g) (a a' : ℤ) (ha' : n + a = a') :
    (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap f a a' ha' =
      (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap g a a' ha' := by
  rw [CochainComplex.homologyFunctor_shiftMap_eq, CochainComplex.homologyFunctor_shiftMap_eq,
    h.homologyMap_eq]

/-- **Morphisms of degree `n` which commute with cochain maps up to homotopy do so in homology**:
the form of `CochainComplex.homologyMap_comp_homologyFunctor_shiftMap_of_comm` for a square formed
by `f : K ⟶ L⟦n⟧` and `g : K' ⟶ L'⟦n⟧` which commutes up to homotopy. -/
theorem CochainComplex.homologyMap_comp_homologyFunctor_shiftMap_of_homotopy
    {K K' L L' : CochainComplex C ℤ} {n : ℤ} {α : K ⟶ K'} {β : L ⟶ L'} {f : K ⟶ L⟦n⟧}
    {g : K' ⟶ L'⟦n⟧} (h : Homotopy (α ≫ g) (f ≫ β⟦n⟧')) (a a' : ℤ) (ha' : n + a = a') :
    homologyMap α a ≫ (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap g a a' ha' =
      (homologyFunctor C (ComplexShape.up ℤ) 0).shiftMap f a a' ha' ≫ homologyMap β a' := by
  rw [← homologyFunctor_shift_map, ← homologyFunctor_shift_map, ← Functor.shiftMap_comp',
    h.homologyFunctor_shiftMap_eq, Functor.shiftMap_comp]
