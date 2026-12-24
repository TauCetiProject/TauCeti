/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Comparison
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Tensor.Push.BaseChange

/-!
# Comparing the coefficient functors of a scalar extension

Let `S` be an `R`-algebra and `F` a functor to `R`-modules. The coefficient functors `F ⊗_R S` and
`F` with scalars extended to `S` have naturally isomorphic underlying abelian groups
(`CategoryTheory.Functor.scalarExtensionForgetIso`). Hence a comparison map of
`Ext` groups along a functor `φ` is bijective for the extended coefficients as soon as it is
bijective for the tensored coefficients. The primitive period comparison uses this to pass
between the two descriptions of rational period coefficients.

* `CategoryTheory.Functor.whiskerModuleCoeff`: a coefficient comparison after a functor of modules.
* `CategoryTheory.Functor.IsExtComparisonBijective.extendScalars_of_tensorLeft`: transfer of
  bijectivity.

## Provenance

The transfer of bijectivity along a natural isomorphism of coefficient functors follows
`New.Variety.CoeffCompBijective.of_iso` in
`src/Lib/PadicComparison/Primitive/PeriodCoefficients.lean` of
`leanprover-community/riemann-hypothesis` at `bc0e48a9c6` (Apache 2.0, descended from
`lsernau/grh-lean`).
-/

public section

universe u v v' t t'

open CategoryTheory CategoryTheory.Functor CategoryTheory.MonoidalCategory
open scoped ChangeOfRings

namespace CategoryTheory.Functor

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
  {C : Type v} [Category C] {D : Type v'} [Category D]

variable [HasExt.{t} (C ⥤ AddCommGrpCat.{u})] [HasExt.{t'} (D ⥤ AddCommGrpCat.{u})]
  {φ : D ⥤ C} {N : C ⥤ AddCommGrpCat.{u}} {N' : D ⥤ AddCommGrpCat.{u}}
  {F : C ⥤ ModuleCat.{u} R} {F' : D ⥤ ModuleCat.{u} R} {α : N' ⟶ φ ⋙ N}

/-- Apply a functor of modules to a coefficient comparison, then forget to abelian groups. -/
abbrev whiskerModuleCoeff (Q : ModuleCat.{u} R ⥤ ModuleCat.{u} S) (β : φ ⋙ F ⟶ F') :
    φ ⋙ moduleCoeff (F ⋙ Q) ⟶ moduleCoeff (F' ⋙ Q) :=
  moduleCoeffMap ((Functor.associator φ F Q).inv ≫ Functor.whiskerRight β Q)

/-- If the `Ext` comparison for the coefficients tensored with `S` is bijective in every degree,
then so is the `Ext` comparison for the coefficients with scalars extended to `S`. -/
theorem IsExtComparisonBijective.extendScalars_of_tensorLeft
    (S : Type u) [CommRing S] [Algebra R S] {β : φ ⋙ F ⟶ F'}
    (h : IsExtComparisonBijective.{t, t'} φ
      (whiskerModuleCoeff (MonoidalCategory.tensorLeft (ModuleCat.of R S)) β) α) :
    IsExtComparisonBijective.{t, t'} φ
      (whiskerModuleCoeff (ModuleCat.extendScalars (algebraMap R S)) β) α := by
  -- `scalarExtensionForgetIso` identifies the extended coefficients with the tensored ones;
  -- both comparisons send `s ⊗ x` to `s ⊗ β x`.
  have key : whiskerModuleCoeff (ModuleCat.extendScalars (algebraMap R S)) β ≫
      (scalarExtensionForgetIso F' S).hom =
        φ.whiskerLeft (scalarExtensionForgetIso F S).hom ≫
          whiskerModuleCoeff (MonoidalCategory.tensorLeft (ModuleCat.of R S)) β := by
    ext c x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy =>
      exact ((_root_.map_add _ x y).trans (congrArg₂ (· + ·) hx hy)).trans
        (_root_.map_add _ x y).symm
    | tmul s y =>
      -- both sides unfold to `s ⊗ β y`: on the left after extending scalars along `β`, on the
      -- right after `scalarExtensionForgetIso` and tensoring `β` with `S`
      change (F'.scalarExtensionForgetIso S).hom.app c
          ((ModuleCat.extendScalars (algebraMap R S)).map (β.app c) (s ⊗ₜ[R, algebraMap R S] y)) =
        (MonoidalCategory.tensorLeft (ModuleCat.of R S)).map (β.app c)
          ((F.scalarExtensionForgetIso S).hom.app (φ.obj c) (s ⊗ₜ[R, algebraMap R S] y))
      erw [ModuleCat.ExtendScalars.map_tmul, scalarExtensionForgetIso_hom_app_tmul,
        scalarExtensionForgetIso_hom_app_tmul]
      rfl
  refine (isExtComparisonBijective_iff_of_coeff_iso (scalarExtensionForgetIso F S).symm
    (scalarExtensionForgetIso F' S).symm ?_).mp h
  simp only [Iso.symm_hom]
  erw [Iso.comp_inv_eq, Category.assoc, key, ← Functor.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    Functor.whiskerLeft_id', Category.id_comp]

end CategoryTheory.Functor
