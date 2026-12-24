/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison.BaseChange
public import TauCeti.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Comparing the coefficient functors of a scalar extension

Let `S` be an `R`-algebra and `F` a functor to `R`-modules. The coefficient functors `F ⊗_R S` and
`F` with scalars extended to `S` have naturally isomorphic underlying abelian groups
(`CategoryTheory.Functor.moduleCoeffTensorLeftIsoExtendScalars`). Hence a comparison map of
`Ext` groups along a functor `φ` is bijective for the extended coefficients as soon as it is
bijective for the tensored coefficients. The primitive period comparison uses this to pass
between the two descriptions of rational period coefficients.

* `CategoryTheory.Functor.moduleCoeffTensorLeftIsoExtendScalars`: the natural isomorphism.
* `CategoryTheory.Functor.whiskerModuleCoeff`: a coefficient comparison after a functor of modules.
* `CategoryTheory.Functor.IsExtComparisonBijective.extendScalars_of_tensorLeft`: transfer of
  bijectivity.
-/

public section

universe u v v' t t'

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory

namespace CategoryTheory.Functor

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {C : Type v} [Category C] {D : Type v'} [Category D]

/-- Extension of scalars and tensoring over the base give the same coefficient groups. -/
noncomputable def moduleCoeffTensorLeftIsoExtendScalars (F : C ⥤ ModuleCat.{u} R) :
    moduleCoeff (F ⋙ tensorLeft (ModuleCat.of R S)) ≅
      moduleCoeff (F ⋙ ModuleCat.extendScalars (algebraMap R S)) :=
  NatIso.ofComponents
    (fun c ↦ ((forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}).mapIso
      (ModuleCat.extendScalarsAlgebraMapIso (S := S) (F.obj c))).symm)
    fun {c d} f ↦ by
      change (forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}).map
        (ModuleCat.ofHom ((F.map f).hom.baseChange S)) ≫
          (forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}).map
            (ModuleCat.extendScalarsAlgebraMapIso (S := S) (F.obj d)).inv =
        (forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}).map
            (ModuleCat.extendScalarsAlgebraMapIso (S := S) (F.obj c)).inv ≫
          (forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}).map
            ((ModuleCat.extendScalars (algebraMap R S)).map (F.map f))
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg ((forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}).map)
        (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (F.map f))

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{u})] [HasExt.{t'} (D ⥤ AddCommGrpCat.{u})]
  {φ : D ⥤ C} {N : C ⥤ AddCommGrpCat.{u}} {N' : D ⥤ AddCommGrpCat.{u}}
  {F : C ⥤ ModuleCat.{u} R} {F' : D ⥤ ModuleCat.{u} R} {α : N' ⟶ φ ⋙ N}

/-- Apply a functor of modules to a coefficient comparison, then forget to abelian groups. -/
abbrev whiskerModuleCoeff (Q : ModuleCat.{u} R ⥤ ModuleCat.{u} S) (β : φ ⋙ F ⟶ F') :
    φ ⋙ moduleCoeff (F ⋙ Q) ⟶ moduleCoeff (F' ⋙ Q) :=
  moduleCoeffMap ((Functor.associator φ F Q).inv ≫ Functor.whiskerRight β Q)

/-- The comparison obtained by tensoring can be expressed using extension of scalars. -/
theorem IsExtComparisonBijective.extendScalars_of_tensorLeft
    (S : Type u) [CommRing S] [Algebra R S] {β : φ ⋙ F ⟶ F'}
    (h : IsExtComparisonBijective.{t, t'} φ
      (whiskerModuleCoeff (MonoidalCategory.tensorLeft (ModuleCat.of R S)) β) α) :
    IsExtComparisonBijective.{t, t'} φ
      (whiskerModuleCoeff (ModuleCat.extendScalars (algebraMap R S)) β) α := by
  refine (isExtComparisonBijective_iff_of_coeff_iso
    (moduleCoeffTensorLeftIsoExtendScalars (S := S) F)
    (moduleCoeffTensorLeftIsoExtendScalars (S := S) F') ?_).mp h
  apply NatTrans.ext
  funext c
  change (forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}).map
      (ModuleCat.ofHom ((β.app c).hom.baseChange S)) ≫
        (forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}).map
          (ModuleCat.extendScalarsAlgebraMapIso (S := S) (F'.obj c)).inv =
    (forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}).map
        (ModuleCat.extendScalarsAlgebraMapIso (S := S) (F.obj (φ.obj c))).inv ≫
      (forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}).map
        ((ModuleCat.extendScalars (algebraMap R S)).map (β.app c))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg ((forget₂ (ModuleCat.{u} S) AddCommGrpCat.{u}).map)
    (ModuleCat.extendScalarsAlgebraMapIso_inv_naturality (β.app c))

end CategoryTheory.Functor
