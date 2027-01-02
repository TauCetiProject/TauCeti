/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.CategoryTheory.Comma.Basic
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.BimodAdjunction
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.FiniteDimensional

/-!
# Tensoring finitely generated modules with a left-finite bimodule

For an `(E, D)`-bimodule `M` finitely generated over `E`, tensoring with `M` restricts to
finitely generated modules. Forgetting finiteness on the two components of a triple
`M ⊗[D] X → Y` gives a fully faithful functor of comma categories.
-/

public section

open CategoryTheory

universe u t v

namespace TauCeti.BalancedTensorProduct

attribute [local instance 100] leftModule

variable (E : Type t) (D : Type u) (M : Type v) [Ring E] [Ring D] [AddCommGroup M]
  [Module E M] [Module Dᵐᵒᵖ M] [SMulCommClass E Dᵐᵒᵖ M] [Module.Finite E M]

/-- Tensoring along a bimodule finitely generated on the left. -/
@[expose, instance_reducible]
noncomputable def fgBimodLeftFunctor : FGModuleCat.{v} D ⥤ FGModuleCat.{v} E :=
  (ModuleCat.isFG.{v} E).lift ((ModuleCat.isFG.{v} D).ι ⋙ bimodLeftFunctor E D M)
    fun X ↦ (ModuleCat.isFG_iff _).mpr (finite_left ℤ E D M X.obj)

@[simp]
theorem fgBimodLeftFunctor_map_tmul {X Y : FGModuleCat.{v} D} (f : X ⟶ Y) (m : M) (x : X) :
    ((fgBimodLeftFunctor E D M).map f).hom.hom (tmul ℤ D m x) =
      tmul ℤ D m (f.hom.hom x) :=
  bimodLeftFunctor_map_hom_tmul E D M f.hom m x

/-- Forget finite generation on both components of a triple. -/
@[expose]
noncomputable def fgCommaInclusion :
    Comma (fgBimodLeftFunctor E D M) (𝟭 _) ⥤ Comma (bimodLeftFunctor E D M) (𝟭 _) :=
  Comma.map (F₁ := (ModuleCat.isFG.{v} D).ι) (F₂ := (ModuleCat.isFG.{v} E).ι)
    (F := (ModuleCat.isFG.{v} E).ι) (𝟙 _) (𝟙 _)

instance : (fgCommaInclusion E D M).Full := by unfold fgCommaInclusion; infer_instance

instance : (fgCommaInclusion E D M).Faithful := by unfold fgCommaInclusion; infer_instance

end TauCeti.BalancedTensorProduct
