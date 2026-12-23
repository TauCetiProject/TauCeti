/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Basic
public import TauCeti.CategoryTheory.Monoidal.SumOfUnits

import Mathlib.LinearAlgebra.Dimension.Free

/-!
# Finite-dimensional vector spaces as sums of units

Every finite-dimensional vector space over a field is a finite direct sum of copies of the
tensor unit, by choosing a basis.
-/

public section

open CategoryTheory Limits MonoidalCategory TauCeti

universe u

namespace FGModuleCat

/-- Every finite-dimensional vector space is a finite direct sum of copies of the tensor unit. -/
theorem isSumOfUnits {K : Type u} [Field K] (X : FGModuleCat.{u} K) : IsSumOfUnits X := by
  let f : Fin (Module.finrank K X) → FGModuleCat.{u} K := fun _ ↦ 𝟙_ (FGModuleCat K)
  let F := forget₂ (FGModuleCat.{u} K) (ModuleCat.{u} K)
  exact .mk (F.preimageIso ((Module.finBasis K X).equivFun.toModuleIso ≪≫
    (ModuleCat.biproductIsoPi fun _ : Fin (Module.finrank K X) ↦ ModuleCat.of K K).symm ≪≫
    (F.mapBiproduct f).symm))

end FGModuleCat
