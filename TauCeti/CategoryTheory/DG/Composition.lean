/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DG.HomotopyCategory

/-!
# Composition with closed morphisms of a DG category

A closed degree-zero morphism induces cochain maps of Hom complexes by precomposition and
postcomposition. The Leibniz rule ensures that these maps commute with the differential.
-/

public section

open CategoryTheory

namespace TauCeti

universe v u

variable {R : Type v} [CommRing R] {C : Type u} [DGCategory R C] {X Y Z : C}

/-- Postcomposition by a closed morphism as a cochain map of Hom complexes. -/
noncomputable def dgHomComplexPostcomp (X : C) (g : dgCycles R Y Z) :
    dgHomComplex R X Y ⟶ dgHomComplex R X Z where
  f d := ModuleCat.ofHom
    { toFun := fun f ↦ dgComp R f g.val (add_zero d)
      map_add' := fun f f' ↦ add_dgComp R f f' g.val _
      map_smul' := fun a f ↦ smul_dgComp R a f g.val _ }
  comm' i j h := by
    obtain rfl : j = i + 1 := h.symm
    exact ModuleCat.hom_ext (LinearMap.ext fun z ↦
      dgDifferential_dgComp_of_dgDifferential_eq_zero_right R z ((mem_dgCycles R).1 g.property))

/-- The degreewise formula for postcomposition. -/
@[simp]
theorem dgHomComplexPostcomp_f_apply (X : C) (g : dgCycles R Y Z) (d : ℤ)
    (z : DGHom R d X Y) :
    ((dgHomComplexPostcomp X g).f d).hom z = dgComp R z g.val (add_zero d) :=
  (rfl)

/-- Precomposition by a closed morphism as a cochain map of Hom complexes. -/
noncomputable def dgHomComplexPrecomp (f : dgCycles R X Y) (Z : C) :
    dgHomComplex R Y Z ⟶ dgHomComplex R X Z where
  f d := ModuleCat.ofHom
    { toFun := fun g ↦ dgComp R f.val g (zero_add d)
      map_add' := fun g g' ↦ dgComp_add R f.val g g' _
      map_smul' := fun a g ↦ dgComp_smul R a f.val g _ }
  comm' i j h := by
    obtain rfl : j = i + 1 := h.symm
    exact ModuleCat.hom_ext (LinearMap.ext fun z ↦
      dgDifferential_dgComp_of_dgDifferential_eq_zero_left R ((mem_dgCycles R).1 f.property) z)

/-- The degreewise formula for precomposition. -/
@[simp]
theorem dgHomComplexPrecomp_f_apply (f : dgCycles R X Y) (Z : C) (d : ℤ)
    (z : DGHom R d Y Z) :
    ((dgHomComplexPrecomp f Z).f d).hom z = dgComp R f.val z (zero_add d) :=
  (rfl)

end TauCeti
