/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import TauCeti.Algebra.Category.ModuleCat.Tower.Basic
public import TauCeti.Algebra.Homology.ModuleCat.KFlat.DerivabilityStructure
public import TauCeti.Algebra.Homology.Monoidal.KFlat.LeftDerivedTensor.Basic

/-!
# Derived tensor cohomology of a tower of modules

Compatible maps from the base ring `V` to a tower of modules `Fₙ` induce a comparison
from `Hⁱ(K)` to the tower of `Hⁱ(K ⊗ᴸ[V] Fₙ)`. This packages the maps of Bhatt,
*On the direct summand conjecture and its derived variant*, Remark 4.3, as a natural
transformation so that their kernels and cokernels form towers.
-/

public section

open CategoryTheory DerivedCategory TauCeti

universe w u

variable {V : Type u} [CommRing V] [HasDerivedCategory.{w} (ModuleCat.{u} V)]
  {F : ModuleTower.{u} V}

namespace DerivedCategory

/-- The comparison from the constant tower on `Hⁱ(K)` to the tower of `Hⁱ(K ⊗ᴸ[V] Fₙ)`
induced by compatible maps `fₙ : V → Fₙ`. The source is identified using the right unitor
of the derived tensor product. -/
noncomputable def toDerivedTensorCohomologyTower (K : DerivedCategory (ModuleCat.{u} V))
    (i : ℤ) (f : (Functor.const ℕᵒᵖ).obj (ModuleCat.of V V) ⟶ F) :
    (Functor.const ℕᵒᵖ).obj ((homologyFunctor _ i).obj K) ⟶
      F ⋙ singleFunctor _ 0 ⋙ (derivedTensor _).obj K ⋙ homologyFunctor _ i :=
  (Functor.const ℕᵒᵖ).map ((homologyFunctor _ i).map ((derivedTensorRightUnitor _).inv.app K)) ≫
    (Functor.constComp ℕᵒᵖ (ModuleCat.of V V)
      (singleFunctor _ 0 ⋙ (derivedTensor _).obj K ⋙ homologyFunctor _ i)).inv ≫
    Functor.whiskerRight f _

/-- The comparison factors as the identification of the constant source by the right
unitor followed by the map induced by `f` on derived tensor cohomology. -/
theorem toDerivedTensorCohomologyTower_eq_comp_whiskerRight (K : DerivedCategory (ModuleCat.{u} V))
    (i : ℤ) (f : (Functor.const ℕᵒᵖ).obj (ModuleCat.of V V) ⟶ F) :
    K.toDerivedTensorCohomologyTower i f =
      ((Functor.const ℕᵒᵖ).map
          ((homologyFunctor _ i).map ((derivedTensorRightUnitor _).inv.app K)) ≫
        (Functor.constComp ℕᵒᵖ (ModuleCat.of V V)
          (singleFunctor _ 0 ⋙ (derivedTensor _).obj K ⋙ homologyFunctor _ i)).inv) ≫
      Functor.whiskerRight f _ := by
  rw [toDerivedTensorCohomologyTower, Category.assoc]

@[simp]
theorem toDerivedTensorCohomologyTower_app (K : DerivedCategory (ModuleCat.{u} V))
    (i : ℤ) (f : (Functor.const ℕᵒᵖ).obj (ModuleCat.of V V) ⟶ F) (n : ℕᵒᵖ) :
    (K.toDerivedTensorCohomologyTower i f).app n =
      (homologyFunctor _ i).map ((derivedTensorRightUnitor _).inv.app K) ≫
        (homologyFunctor _ i).map (((derivedTensor _).obj K).map
          ((singleFunctor _ 0).map (f.app n))) := by
  simp only [toDerivedTensorCohomologyTower, NatTrans.comp_app, Functor.const_map_app,
    Functor.constComp_inv_app, Functor.whiskerRight_app, Functor.comp_map]
  -- The source of the identity is written using the composite with the constant functor.
  erw [Category.id_comp]

end DerivedCategory
