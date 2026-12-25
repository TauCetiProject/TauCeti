/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.ExteriorPower.Quotient

/-!
# The first exterior power of a module on a scheme

For a module `E` on a scheme `X`, this file records the isomorphism `⋀¹ E ≅ E` in the category of
modules on `X` (`AlgebraicGeometry.Scheme.Modules.exteriorPowerOneIso`), as a component of
`SheafOfModules.exteriorPowerOneIso`. It is natural in `E` and compatible with pullback, and it
identifies the first exterior power of a morphism to a finite locally free sheaf with the morphism.
-/

public section

noncomputable section

universe u

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}}

/-- The identification `⋀¹ E ≅ E` for a module on a scheme. -/
def exteriorPowerOneIso (E : X.Modules) : (exteriorPower 1).obj E ≅ E :=
  (SheafOfModules.exteriorPowerOneIso X.sheaf).app E

/-- `⋀¹ E ≅ E` is the component at `E` of `SheafOfModules.exteriorPowerOneIso`. -/
theorem exteriorPowerOneIso_def (E : X.Modules) :
    E.exteriorPowerOneIso = (SheafOfModules.exteriorPowerOneIso X.sheaf).app E :=
  (rfl)

/-- `⋀¹ E ≅ E` is natural in `E`. -/
@[reassoc]
theorem exteriorPowerOneIso_hom_naturality {E F : X.Modules} (f : E ⟶ F) :
    (exteriorPower 1).map f ≫ F.exteriorPowerOneIso.hom = E.exteriorPowerOneIso.hom ≫ f :=
  (SheafOfModules.exteriorPowerOneIso X.sheaf).hom.naturality f

/-- `⋀¹ E ≅ E` is compatible with pullback. -/
@[reassoc]
theorem pullbackExteriorPowerIso_hom_comp_exteriorPowerOneIso_hom {Y : Scheme.{u}} (f : Y ⟶ X)
    (E : X.Modules) :
    (E.pullbackExteriorPowerIso f 1).hom ≫ ((pullback f).obj E).exteriorPowerOneIso.hom =
      (pullback f).map E.exteriorPowerOneIso.hom :=
  (congrArg (· ≫ _) (pullbackExteriorPowerIso_hom f 1 E)).trans
    (pullbackExteriorPowerComparison_app_comp_exteriorPowerOneIso f E)

private theorem comp_eqToHom_comp_eqToIso_trans_hom {C : Type*} [Category* C] {A B B' D : C}
    (f : A ⟶ B) (h : B' = B) (i : B ≅ D) :
    (f ≫ eqToHom h.symm) ≫ (eqToIso h ≪≫ i).hom = f ≫ i.hom := by
  subst h
  simp

/-- For a morphism `q : E ⟶ Q` to a finite locally free sheaf, `⋀¹ q` is `q`, through
`⋀¹ E ≅ E` and `⋀¹ Q ≅ Q`. -/
@[reassoc]
theorem Hom.exteriorPowerFiniteLocallyFree_one_comp {E : X.Modules} {Q : FiniteLocallyFreeSheaf X}
    (q : E ⟶ Q.obj) :
    q.exteriorPowerFiniteLocallyFree 1 ≫
        (eqToIso (FiniteLocallyFreeSheaf.exteriorPower_obj_obj 1 Q) ≪≫
          Q.obj.exteriorPowerOneIso).hom =
      E.exteriorPowerOneIso.hom ≫ q := by
  rw [Hom.exteriorPowerFiniteLocallyFree_def]
  exact (comp_eqToHom_comp_eqToIso_trans_hom _ _ _).trans (exteriorPowerOneIso_hom_naturality q)

end AlgebraicGeometry.Scheme.Modules
