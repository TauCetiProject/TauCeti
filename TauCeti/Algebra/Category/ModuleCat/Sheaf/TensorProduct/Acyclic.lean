/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat

/-!
# Tensor products of free sheaves of modules with acyclic complexes

Let `R` be a sheaf of commutative rings on a small site. The free sheaves of modules on the
objects of the site are flat, so tensoring with them preserves acyclic complexes
(`SheafOfModules.acyclic_tensorRight_of_ofObj_freeYonedaFunctor_obj`). These sheaves form a
separating family, as `TauCeti.derivedTensorInternalHomAdj` requires.

## References

* The Stacks Project, Cohomology on Sites, Section 21.17, Flat resolutions.
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti.SheafOfModules

universe u

namespace SheafOfModules

/-- Tensoring on the right with a free sheaf of modules on an object of the site preserves
acyclic complexes, since these sheaves are flat. -/
theorem acyclic_tensorRight_of_ofObj_freeYonedaFunctor_obj
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{u})
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (G : SheafOfModules.{u} (ringCatSheaf R))
    (hG : ObjectProperty.ofObj (SheafOfModules.freeYonedaFunctor (ringCatSheaf R)).obj G)
    (E : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (hE : E.Acyclic) :
    (((tensorRight G).mapHomologicalComplex _).obj E).Acyclic := by
  have : PreservesFiniteLimits (tensorLeft G) := by
    obtain ⟨U⟩ := hG
    exact SheafOfModules.preservesFiniteLimits_tensorLeft_freeYonedaFunctor_obj U
  exact hE.mapHomologicalComplex_tensorRight G

end SheafOfModules
