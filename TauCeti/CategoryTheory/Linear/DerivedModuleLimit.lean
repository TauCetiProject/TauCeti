/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.ModuleLimit
public import TauCeti.CategoryTheory.Abelian.Injective.Ext
public import TauCeti.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import TauCeti.CategoryTheory.Abelian.GrothendieckCategory.FunctorCategory
public import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Limits.EssentiallySmall

/-!
# Higher limits of large diagrams of modules

For a diagram indexed by a category with small morphisms and possibly large
objects, lift the modules into the common universe. The resulting functor category
has enough injectives. Its higher limits are Ext from the constant rank-one object.
-/

public noncomputable section

open CategoryTheory Limits Opposite

universe u v

namespace CategoryTheory.ModuleDiagram

variable (C : Type u) [Category.{v} C] (R : Type v) [CommRing R]

/-- Large modules over the original ring form a Grothendieck category. -/
theorem isGrothendieckAbelian : IsGrothendieckAbelian.{max u v} (ModuleCat.{max u v} R) := by
  let e := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{max u v}
    (ULift.ringEquiv : ULift.{u} R ≃+* R)
  exact IsGrothendieckAbelian.of_equivalence e.symm

/-- The coefficient category admits limits of these diagrams. -/
theorem hasLimits : HasLimitsOfShape C (ModuleCat.{max u v} R) :=
  hasLimitsOfShape_of_essentiallySmall.{max u v} C _

/-- Large module-valued diagrams admit injective resolutions. -/
theorem enoughInjectives : EnoughInjectives (C ⥤ ModuleCat.{max u v} R) := by
  let := isGrothendieckAbelian.{u} R
  exact IsGrothendieckAbelian.enoughInjectives.{max u v}

/-- Ext of large module diagrams still takes values in the coefficient universe. -/
theorem hasExt : HasExt.{max u v} (C ⥤ ModuleCat.{max u v} R) := by
  let := enoughInjectives C R
  exact hasExt_of_enoughInjectives _

attribute [local instance] hasLimits enoughInjectives hasExt

/-- Additivity of the limit functor follows from the constant-limit adjunction. -/
instance limitAdditive {J D : Type*} [Category* J] [Category* D] [Preadditive D]
    [HasLimitsOfShape J D] : (lim (J := J) (C := D)).Additive :=
  constLimAdj.right_adjoint_additive

/-- The right derived functors of the limit with the size instances supplied. -/
abbrev higherLimit (n : ℕ) : (C ⥤ ModuleCat.{max u v} R) ⥤ ModuleCat.{max u v} R :=
  lim.rightDerived n

/-- Higher limits of modules as Ext, naturally in the diagram. -/
def higherLimitIsoExt (n : ℕ) :
    higherLimit C R n ≅ (Abelian.linearExtFunctor R (C ⥤ ModuleCat.{max u v} R) n).obj
      (op ((Functor.const C).obj (ModuleCat.of R (ULift.{u} R)))) :=
  NatIso.rightDerived (linearCoyonedaIsoModuleLimit C R).symm n ≪≫
    rightDerivedLinearCoyonedaIsoExt R ((Functor.const C).obj (ModuleCat.of R (ULift.{u} R))) n

end CategoryTheory.ModuleDiagram
