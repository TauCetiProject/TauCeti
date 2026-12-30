/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Module.Adjointable.Self
public import TauCeti.Analysis.CStarAlgebra.Module.Category.Basic
public import TauCeti.Analysis.CStarAlgebra.Module.InteriorTensor.Induced
public import TauCeti.CategoryTheory.Dagger.Functor

/-!
# The interior tensor product and extension of scalars as functors on Hilbert C⋆-modules

Let `F` be a Hilbert C⋆-module over `A` on which a C⋆-algebra `B` acts by adjointable operators,
through `φ`. The interior tensor product `E ↦ E ⊗_B F` is a `ℂ`-linear functor from right Hilbert
`B`-modules to Hilbert `A`-modules, and it preserves adjoints.

In particular, a unital `⋆`-homomorphism `f : B → C` of unital C⋆-algebras induces such a functor
`E ↦ E ⊗_B C` from right Hilbert `B`-modules to right Hilbert `C`-modules, for the action of `B` on
`C` by left multiplication through `f` (`StarAlgHom.leftAction`).

## Main declarations

* `TauCeti.HilbertModuleCat.interiorTensor φ`: the functor `E ↦ E ⊗_B F` on right Hilbert modules.
* `TauCeti.HilbertModuleCat.extendScalars f`: the functor `E ↦ E ⊗_B C` on right Hilbert modules.

## References

* E. Christopher Lance, *Hilbert C⋆-Modules: A Toolkit for Operator Algebraists*, Chapter 4.
-/

public section

noncomputable section

open CategoryTheory MulOpposite

universe v w u₁ u₂

namespace TauCeti.HilbertModuleCat

section InteriorTensor

variable {A : Type u₂} {B : Type u₁} {F : Type w}
  [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [SMul A F] [CStarModule A F]
  (φ : B →⋆ₙₐ[ℂ] AdjointableMap A F F)

/-- The interior tensor product `E ↦ E ⊗_B F` with a Hilbert `A`-module `F` on which `B` acts by
adjointable operators through `φ`, as a functor of the right Hilbert `B`-module `E`. It is exposed
so that the morphisms of its values are adjointable operators between interior tensor products by
definition. -/
@[expose]
def interiorTensor : HilbertModuleCat.{v} Bᵐᵒᵖ ⥤ HilbertModuleCat.{max v w} A where
  obj X := of A (InteriorTensorProduct X φ)
  map T := ofHom (InteriorTensorProduct.rTensor φ T.hom)
  map_id _ := hom_ext InteriorTensorProduct.rTensor_one
  map_comp S T := hom_ext (InteriorTensorProduct.rTensor_comp T.hom S.hom)

@[simp]
theorem interiorTensor_obj (X : HilbertModuleCat.{v} Bᵐᵒᵖ) :
    (interiorTensor φ).obj X = of A (InteriorTensorProduct X φ) :=
  (rfl)

@[simp]
theorem interiorTensor_map_hom {X Y : HilbertModuleCat.{v} Bᵐᵒᵖ} (T : X ⟶ Y) :
    ((interiorTensor φ).map T).hom = InteriorTensorProduct.rTensor φ T.hom :=
  (rfl)

instance : (interiorTensor.{v} φ).Additive where
  map_add {_ _ S T} := hom_ext (InteriorTensorProduct.rTensor_add S.hom T.hom)

instance : (interiorTensor.{v} φ).Linear ℂ where
  map_smul T c := hom_ext (InteriorTensorProduct.rTensor_smul c T.hom)

instance : (interiorTensor.{v} φ).PreservesDagger where
  map_dagger T := hom_ext (InteriorTensorProduct.adjoint_rTensor T.hom).symm

end InteriorTensor

variable {B : Type u₁} {C : Type u₂} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  [CStarAlgebra C] [PartialOrder C] [StarOrderedRing C] (f : B →⋆ₐ[ℂ] C)

/-- Extension of scalars `E ↦ E ⊗_B C` of right Hilbert C⋆-modules along a unital
`⋆`-homomorphism `f : B → C`: the interior tensor product for the action of `B` on `C` by left
multiplication through `f`. It is exposed for the same reason as
`TauCeti.HilbertModuleCat.interiorTensor`. -/
@[expose]
def extendScalars : HilbertModuleCat.{v} Bᵐᵒᵖ ⥤ HilbertModuleCat.{max v u₂} Cᵐᵒᵖ :=
  interiorTensor f.leftAction

@[simp]
theorem extendScalars_obj (X : HilbertModuleCat.{v} Bᵐᵒᵖ) :
    (extendScalars f).obj X = of Cᵐᵒᵖ (InteriorTensorProduct X f.leftAction) :=
  (rfl)

@[simp]
theorem extendScalars_map_hom {X Y : HilbertModuleCat.{v} Bᵐᵒᵖ} (T : X ⟶ Y) :
    ((extendScalars f).map T).hom = InteriorTensorProduct.rTensor f.leftAction T.hom :=
  (rfl)

instance : (extendScalars.{v} f).Additive := by
  unfold extendScalars
  infer_instance

instance : (extendScalars.{v} f).Linear ℂ := by
  unfold extendScalars
  infer_instance

instance : (extendScalars.{v} f).PreservesDagger := by
  unfold extendScalars
  infer_instance

end TauCeti.HilbertModuleCat
