/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Smooth.Basic
public import TauCeti.Algebra.Subalgebra.Center.Basic

/-!
# Center-linearity of discrete modules

The center of an algebra acts on morphisms of discrete modules by central multiplication.
Use `attribute [local instance] TauCeti.instLinearCenterDiscreteModules` to enable this
structure without installing scalar restrictions on all modules via `ModuleCat.Algebra`.
-/

public section

namespace TauCeti

open CategoryTheory

universe v

attribute [local instance] ModuleCat.Algebra.instLinear

/-- The center-linear structure on discrete modules, using the canonical center algebra. -/
noncomputable local instance instLinearCenterDiscreteModules
    {R : Type*} [CommSemiring R] {A : Type*} [Ring A] [Algebra R A] [TopologicalSpace A] :
    Linear (Subalgebra.center R A) (discreteModules.{v} A).FullSubcategory :=
  Linear.fullSubcategory _

end TauCeti
