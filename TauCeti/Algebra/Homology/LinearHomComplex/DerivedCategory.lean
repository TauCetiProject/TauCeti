/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import TauCeti.Algebra.Homology.LinearHomComplex.Cohomology

/-!
# Degree-zero Hom-complex cohomology and derived morphisms

For a K-injective target, the zeroth cohomology of the Hom complex computes the
morphisms in the derived category.
-/

public noncomputable section

open CategoryTheory DerivedCategory CochainComplex CochainComplex.HomComplex

namespace TauCeti

/-- The derived morphism represented by a degree-zero Hom-complex cohomology class. -/
def linearHomComplexHomologyZeroEquivDerivedHom {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] (K L : CochainComplex C ℤ) [L.IsKInjective] :
    (linearHomComplex ℤ K L).homology 0 ≃
      (Qh.obj ((HomotopyCategory.quotient C _).obj K) ⟶
        Qh.obj ((HomotopyCategory.quotient C _).obj L)) :=
  (linearHomComplexHomologyLinearEquiv ℤ K L 0).toEquiv.trans <|
    (Iso.homCongr (Iso.refl _) ((HomotopyCategory.quotient C _).mapIso
      ((CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).app L))).trans <|
    Equiv.ofBijective _ (CochainComplex.IsKInjective.Qh_map_bijective _ L)

/-- A degree-zero class represented by a chain map maps to the localization of that map. -/
@[simp]
theorem linearHomComplexHomologyZeroEquivDerivedHom_mk {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {K L : CochainComplex C ℤ} [L.IsKInjective] (b : K ⟶ L) :
    linearHomComplexHomologyZeroEquivDerivedHom K L
      ((homologyLinearEquiv ℤ K L 0).symm (CohomologyClass.mk (Cocycle.ofHom b))) =
      Qh.map ((HomotopyCategory.quotient C _).map b) := by
  have hb : Cocycle.equivHomShift.symm (Cocycle.ofHom b) ≫
      (CategoryTheory.shiftFunctorZero (CochainComplex C ℤ) ℤ).hom.app L = b := by
    ext n
    simp [Cocycle.equivHomShift_symm_apply, Cochain.rightShift_v _ _ _ _ n n (add_zero n)
      n (add_zero n), CochainComplex.shiftFunctorZero_hom_app_f]
  simp only [linearHomComplexHomologyZeroEquivDerivedHom,
    linearHomComplexHomologyLinearEquiv_symm_mk, Equiv.trans_apply, LinearEquiv.coe_toEquiv,
    Iso.homCongr_apply, Iso.refl_inv, Category.id_comp, Functor.mapIso_hom, Iso.app_hom,
    Equiv.ofBijective_apply, ← Functor.map_comp, hb]

end TauCeti
