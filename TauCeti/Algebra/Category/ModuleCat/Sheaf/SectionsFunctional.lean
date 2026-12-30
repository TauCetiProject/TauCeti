/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Presheaf.SectionsFunctional
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

/-!
# The functional on local sections given by a morphism to the structure sheaf

Let `R` be a sheaf of commutative rings on a site and `M` a sheaf of `R`-modules. A morphism
`φ : M ⟶ R` acts on the sections of `M` over an object `U` as a linear functional `M(U) → R(U)`.
This is `PresheafOfModulesOfCommRing.sectionsFunctional` for the underlying morphism of presheaves,
with values in the commutative ring `R(U)` rather than in the sections of
`TauCeti.SheafOfModules.ringCatSheaf R`.

## Main declarations

* `SheafOfModules.sectionsFunctional φ U`: the linear functional on `M(U)` given by `φ`. It commutes
  with restriction (`sectionsFunctional_map`) and with composition in `M`
  (`sectionsFunctional_comp`).

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians
(`Grassmannians.GeometricTechnique.SheafKoszul`), where the functional is defined on a scheme.
-/

public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe u v₁ u₁

noncomputable section

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  {R : Sheaf J CommRingCat.{u}} {M N : SheafOfModules.{u} (ringCatSheaf R)}

/-- The linear functional on the sections of `M` over `U` given by a morphism `φ` from `M` to the
structure sheaf: `PresheafOfModulesOfCommRing.sectionsFunctional` of the underlying morphism of
presheaves. Its values are elements of the commutative ring `R(U)`. -/
def sectionsFunctional (φ : M ⟶ unit (ringCatSheaf R)) (U : Cᵒᵖ) :
    Module.Dual (R.obj.obj U) (M.val.obj U) :=
  -- Presheaves of modules over `R.obj` and over `(ringCatSheaf R).obj` agree by definition.
  PresheafOfModulesOfCommRing.sectionsFunctional (R := R.obj) φ.val U

/-- The functional `sectionsFunctional φ U` is the functional of the underlying morphism of
presheaves. -/
theorem sectionsFunctional_def (φ : M ⟶ unit (ringCatSheaf R)) (U : Cᵒᵖ) :
    sectionsFunctional φ U =
      PresheafOfModulesOfCommRing.sectionsFunctional (R := R.obj) φ.val U :=
  (rfl)

/-- The functional `sectionsFunctional φ U` is the action of `φ` on sections over `U`. -/
@[simp]
theorem sectionsFunctional_apply (φ : M ⟶ unit (ringCatSheaf R)) (U : Cᵒᵖ) (m : M.val.obj U) :
    sectionsFunctional φ U m = φ.val.app U m :=
  PresheafOfModulesOfCommRing.sectionsFunctional_apply (R := R.obj) φ.val U m

/-- The functionals `sectionsFunctional φ U` commute with restriction. -/
theorem sectionsFunctional_map (φ : M ⟶ unit (ringCatSheaf R)) {U V : Cᵒᵖ} (f : U ⟶ V)
    (m : M.val.obj U) :
    sectionsFunctional φ V (M.val.map f m) = R.obj.map f (sectionsFunctional φ U m) :=
  PresheafOfModulesOfCommRing.sectionsFunctional_map (R := R.obj) φ.val f m

/-- The functional of a composite `g ≫ ψ` is the functional of `ψ` after `g`. -/
@[simp]
theorem sectionsFunctional_comp (g : M ⟶ N) (ψ : N ⟶ unit (ringCatSheaf R)) (U : Cᵒᵖ) :
    sectionsFunctional (g ≫ ψ) U =
      sectionsFunctional ψ U ∘ₗ
        (PresheafOfModules.Hom.app' (R := R.obj) g.val U).hom :=
  PresheafOfModulesOfCommRing.sectionsFunctional_comp (R := R.obj) g.val ψ.val U

end SheafOfModules
