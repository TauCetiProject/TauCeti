/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
public import TauCeti.Analysis.CStarAlgebra.Module.Category.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Induced

/-!
# Extension of scalars as a functor on Hilbert C⋆-modules

A unital `⋆`-homomorphism `f : B → C` of unital C⋆-algebras induces an additive functor
`E ↦ E ⊗_B C` from right Hilbert `B`-modules to right Hilbert `C`-modules, the interior tensor
product for the action of `B` on `C` by left multiplication through `f` (`StarAlgHom.leftAction`).

## Main declarations

* `TauCeti.HilbertModuleCat.extendScalars f`: the functor `E ↦ E ⊗_B C` on right Hilbert modules.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

universe v u₁ u₂

namespace TauCeti.HilbertModuleCat

variable {B : Type u₁} {C : Type u₂} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (f : B →⋆ₐ[ℂ] C)

/-- Extension of scalars `E ↦ E ⊗_B C` of right Hilbert C⋆-modules along a unital
`⋆`-homomorphism `f : B → C`: the interior tensor product for the action of `B` on `C` by left
multiplication through `f`. It is exposed so that the morphisms of its values are adjointable
operators between interior tensor products by definition. -/
@[expose]
def extendScalars : HilbertModuleCat.{v} Bᵐᵒᵖ ⥤ HilbertModuleCat.{max v u₂} Cᵐᵒᵖ where
  obj X := of Cᵐᵒᵖ (InteriorTensorProduct X f.leftAction)
  map T := ofHom (InteriorTensorProduct.rTensor f.leftAction T.hom)
  map_id _ := hom_ext InteriorTensorProduct.rTensor_one
  map_comp S T := hom_ext (InteriorTensorProduct.rTensor_comp T.hom S.hom)

@[simp]
theorem extendScalars_obj (X : HilbertModuleCat.{v} Bᵐᵒᵖ) :
    (extendScalars f).obj X = of Cᵐᵒᵖ (InteriorTensorProduct X f.leftAction) :=
  (rfl)

@[simp]
theorem extendScalars_map_hom {X Y : HilbertModuleCat.{v} Bᵐᵒᵖ} (T : X ⟶ Y) :
    ((extendScalars f).map T).hom = InteriorTensorProduct.rTensor f.leftAction T.hom :=
  (rfl)

instance : (extendScalars.{v} f).Additive where
  map_add {_ _ S T} := hom_ext (InteriorTensorProduct.rTensor_add S.hom T.hom)

end TauCeti.HilbertModuleCat
