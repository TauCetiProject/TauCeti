/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Transport
public import TauCeti.Analysis.InnerProductSpace.Category.Basic
public import TauCeti.CategoryTheory.Dagger.Monoidal
import TauCeti.CategoryTheory.Linear.FullSubcategory

/-!
# The tensor category of finite-dimensional Hilbert spaces

Finite-dimensional Hilbert spaces form a monoidal category under the algebraic tensor product
`E ⊗[𝕜] F`, with Mathlib's inner product `⟪x ⊗ₜ y, x' ⊗ₜ y'⟫ = ⟪x, x'⟫ ⟪y, y'⟫` and unit `𝕜`.
Tensor products of arrows are Mathlib's `TensorProduct.mapL`, and the associator and unitors are
Mathlib's linear isometric equivalences `TensorProduct.assocIsometry`,
`TensorProduct.lidIsometry` and `TensorProduct.ridIsometry`. No completion is needed, since
algebraic tensor products of finite-dimensional spaces are finite-dimensional.

The monoidal structure is induced along the faithful forgetful functor
`TauCeti.FDHilbertCat.forgetToModule` to `ModuleCat 𝕜`, which is therefore monoidal.
The structure is bilinear, the dagger (the Hilbert adjoint) commutes with tensor products of
arrows, and the coherence isomorphisms are unitary. Over `ℂ` this makes `FDHilbertCat ℂ` a
C*-tensor category, the target category `Hilb_f` of unitary fiber functors.

## Main declarations

* `TauCeti.FDHilbertCat.forgetToModule`: the faithful forgetful functor to `ModuleCat 𝕜`.
* `TauCeti.FDHilbertCat.isoOfLinearIsometryEquiv`: the unitary isomorphism of a linear isometric
  equivalence.
* `TauCeti.FDHilbertCat.instMonoidalCategory`: the tensor product of finite-dimensional Hilbert
  spaces, with `TauCeti.FDHilbertCat.tensorHom_hom` and the coherence formulas
  `TauCeti.FDHilbertCat.associator_hom_hom`, `TauCeti.FDHilbertCat.leftUnitor_hom_hom` and
  `TauCeti.FDHilbertCat.rightUnitor_hom_hom`.
* `TauCeti.FDHilbertCat.instDaggerMonoidalCategory`: dagger compatibility of the tensor product.

## References

* S. Neshveyev and L. Tuset, *Compact Quantum Groups and Their Representation Categories*,
  Cours Spécialisés 20, Société Mathématique de France (2013), §2.1, Example 2.1.2.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜]

/-! ### Isomorphisms from linear isometric equivalences -/

section Iso

variable {X Y : FDHilbertCat.{u, u} 𝕜}

/-- The isomorphism of finite-dimensional Hilbert spaces given by a linear isometric
equivalence. -/
@[expose] def isoOfLinearIsometryEquiv (e : X ≃ₗᵢ[𝕜] Y) : X ≅ Y where
  hom := ObjectProperty.homMk (e : X →L[𝕜] Y)
  inv := ObjectProperty.homMk (e.symm : Y →L[𝕜] X)
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

/-- The forward arrow of `isoOfLinearIsometryEquiv` is the equivalence. -/
@[simp] theorem isoOfLinearIsometryEquiv_hom_hom (e : X ≃ₗᵢ[𝕜] Y) :
    (isoOfLinearIsometryEquiv e).hom.hom = (e : X →L[𝕜] Y) := (rfl)

/-- The inverse arrow of `isoOfLinearIsometryEquiv` is the inverse equivalence. -/
@[simp] theorem isoOfLinearIsometryEquiv_inv_hom (e : X ≃ₗᵢ[𝕜] Y) :
    (isoOfLinearIsometryEquiv e).inv.hom = (e.symm : Y →L[𝕜] X) := (rfl)

/-- The isomorphism of a linear isometric equivalence is unitary. -/
@[simp] theorem isUnitary_isoOfLinearIsometryEquiv_hom (e : X ≃ₗᵢ[𝕜] Y) :
    IsUnitary (isoOfLinearIsometryEquiv e).hom :=
  (Functor.isUnitary_map_iff (HilbertCat.isFiniteDimensional.{u, u} 𝕜).ι _).1
    (HilbertCat.isUnitary_linearIsometryEquiv (X := X.obj) (Y := Y.obj) e)

end Iso

/-! ### The forgetful functor to modules -/

/-- The forgetful functor from finite-dimensional Hilbert spaces to `𝕜`-modules. -/
@[expose] def forgetToModule : FDHilbertCat.{u, u} 𝕜 ⥤ ModuleCat.{u} 𝕜 where
  obj X := ModuleCat.of 𝕜 X
  map f := ModuleCat.ofHom (f.hom : _ →L[𝕜] _).toLinearMap

/-- The forgetful functor sends a Hilbert space to its underlying module. -/
@[simp] theorem forgetToModule_obj (X : FDHilbertCat.{u, u} 𝕜) :
    forgetToModule.obj X = ModuleCat.of 𝕜 X := (rfl)

/-- The forgetful functor sends an arrow to its underlying linear map. -/
@[simp] theorem forgetToModule_map {X Y : FDHilbertCat.{u, u} 𝕜} (f : X ⟶ Y) :
    forgetToModule.map f = ModuleCat.ofHom (f.hom : X →L[𝕜] Y).toLinearMap := (rfl)

instance : (forgetToModule (𝕜 := 𝕜)).Faithful where
  map_injective {_ _} _ _ h := by
    ext x
    exact congrArg (fun g ↦ g.hom x) h

/-! ### The monoidal structure -/

/-- The tensor operations on finite-dimensional Hilbert spaces: Mathlib's Hilbert tensor product,
tensor products of continuous linear maps, and its coherence isometries. -/
instance instMonoidalCategoryStruct : MonoidalCategoryStruct (FDHilbertCat.{u, u} 𝕜) where
  tensorObj X Y := of 𝕜 (X ⊗[𝕜] Y)
  whiskerLeft X _ _ f := ObjectProperty.homMk ((f.hom : _ →L[𝕜] _).lTensor X)
  whiskerRight f Y := ObjectProperty.homMk ((f.hom : _ →L[𝕜] _).rTensor Y)
  tensorHom f g := ObjectProperty.homMk (mapL (f.hom : _ →L[𝕜] _) (g.hom : _ →L[𝕜] _))
  tensorUnit := of 𝕜 𝕜
  associator X Y Z := isoOfLinearIsometryEquiv (assocIsometry 𝕜 X Y Z)
  leftUnitor X := isoOfLinearIsometryEquiv (lidIsometry 𝕜 X)
  rightUnitor X := isoOfLinearIsometryEquiv (ridIsometry 𝕜 X)

section Formulas

variable (X Y Z : FDHilbertCat.{u, u} 𝕜)

/-- The tensor product of two finite-dimensional Hilbert spaces is their Hilbert tensor product. -/
@[simp] theorem tensorObj_carrier : ((X ⊗ Y : FDHilbertCat.{u, u} 𝕜) : Type u) = (X ⊗[𝕜] Y) :=
  (rfl)

/-- The tensor unit is the scalar field. -/
@[simp] theorem tensorUnit_carrier : ((𝟙_ (FDHilbertCat.{u, u} 𝕜)) : Type u) = 𝕜 := (rfl)

variable {X Y Z}

/-- Left whiskering is `ContinuousLinearMap.lTensor`. -/
@[simp] theorem whiskerLeft_hom {Y₁ Y₂ : FDHilbertCat.{u, u} 𝕜} (f : Y₁ ⟶ Y₂) :
    (X ◁ f).hom = (f.hom : Y₁ →L[𝕜] Y₂).lTensor X := (rfl)

/-- Right whiskering is `ContinuousLinearMap.rTensor`. -/
@[simp] theorem whiskerRight_hom {X₁ X₂ : FDHilbertCat.{u, u} 𝕜} (f : X₁ ⟶ X₂) :
    (f ▷ Y).hom = (f.hom : X₁ →L[𝕜] X₂).rTensor Y := (rfl)

/-- The tensor product of arrows is `TensorProduct.mapL`. -/
@[simp] theorem tensorHom_hom {X₁ Y₁ X₂ Y₂ : FDHilbertCat.{u, u} 𝕜} (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g).hom = mapL (f.hom : X₁ →L[𝕜] Y₁) (g.hom : X₂ →L[𝕜] Y₂) := (rfl)

/-- The associator is `TensorProduct.assocIsometry`. -/
@[simp] theorem associator_hom_hom :
    (α_ X Y Z).hom.hom = (assocIsometry 𝕜 X Y Z : (X ⊗[𝕜] Y) ⊗[𝕜] Z →L[𝕜] _) := (rfl)

/-- The inverse associator is the inverse of `TensorProduct.assocIsometry`. -/
@[simp] theorem associator_inv_hom :
    (α_ X Y Z).inv.hom = ((assocIsometry 𝕜 X Y Z).symm : X ⊗[𝕜] (Y ⊗[𝕜] Z) →L[𝕜] _) := (rfl)

/-- The left unitor is `TensorProduct.lidIsometry`. -/
@[simp] theorem leftUnitor_hom_hom :
    (λ_ X).hom.hom = (lidIsometry 𝕜 X : 𝕜 ⊗[𝕜] X →L[𝕜] X) := (rfl)

/-- The inverse left unitor is the inverse of `TensorProduct.lidIsometry`. -/
@[simp] theorem leftUnitor_inv_hom :
    (λ_ X).inv.hom = ((lidIsometry 𝕜 X).symm : X →L[𝕜] 𝕜 ⊗[𝕜] X) := (rfl)

/-- The right unitor is `TensorProduct.ridIsometry`. -/
@[simp] theorem rightUnitor_hom_hom :
    (ρ_ X).hom.hom = (ridIsometry 𝕜 X : X ⊗[𝕜] 𝕜 →L[𝕜] X) := (rfl)

/-- The inverse right unitor is the inverse of `TensorProduct.ridIsometry`. -/
@[simp] theorem rightUnitor_inv_hom :
    (ρ_ X).inv.hom = ((ridIsometry 𝕜 X).symm : X →L[𝕜] X ⊗[𝕜] 𝕜) := (rfl)

end Formulas

/-- The forgetful functor preserves the tensor operations on the nose. -/
def inducingFunctorData : Monoidal.InducingFunctorData (forgetToModule (𝕜 := 𝕜)) where
  μIso _ _ := Iso.refl _
  whiskerLeft_eq X _ _ _ := by ext1; exact ContinuousLinearMap.toLinearMap_lTensor (G := X) _
  whiskerRight_eq _ Y := by ext1; exact ContinuousLinearMap.toLinearMap_rTensor Y _
  tensorHom_eq _ _ := by ext1; exact TensorProduct.toLinearMap_mapL _ _
  εIso := Iso.refl _
  associator_eq _ _ _ := by ext1; exact TensorProduct.ext (TensorProduct.ext rfl)
  leftUnitor_eq _ := by ext1; exact TensorProduct.ext rfl
  rightUnitor_eq _ := by ext1; exact TensorProduct.ext rfl

/-- The tensor category of finite-dimensional Hilbert spaces. -/
instance instMonoidalCategory : MonoidalCategory (FDHilbertCat.{u, u} 𝕜) :=
  Monoidal.induced _ inducingFunctorData

/-- The forgetful functor to `𝕜`-modules is monoidal. -/
instance : (forgetToModule (𝕜 := 𝕜)).Monoidal :=
  Monoidal.fromInducedMonoidal _ inducingFunctorData

/-! ### Linearity and dagger compatibility -/

instance : MonoidalPreadditive (FDHilbertCat.{u, u} 𝕜) where
  whiskerLeft_zero := by intros; ext1; exact ContinuousLinearMap.lTensor_zero (G := _)
  zero_whiskerRight := by intros; ext1; exact ContinuousLinearMap.rTensor_zero (G := _)
  whiskerLeft_add := by intros; ext1; exact ContinuousLinearMap.lTensor_add (G := _) _ _
  add_whiskerRight := by intros; ext1; exact ContinuousLinearMap.rTensor_add (G := _) _ _

instance : MonoidalLinear 𝕜 (FDHilbertCat.{u, u} 𝕜) where
  whiskerLeft_smul := by intros; ext1; exact ContinuousLinearMap.lTensor_smul (G := _) _ _
  smul_whiskerRight := by intros; ext1; exact ContinuousLinearMap.rTensor_smul (G := _) _ _

/-- The Hilbert adjoint commutes with tensor products of arrows, and the associators and unitors
of `FDHilbertCat 𝕜` are unitary. -/
instance instDaggerMonoidalCategory : DaggerMonoidalCategory (FDHilbertCat.{u, u} 𝕜) where
  dagger_whiskerLeft X Y Z f := by
    have := FiniteDimensional.completeSpace 𝕜 (X ⊗[𝕜] Y)
    have := FiniteDimensional.completeSpace 𝕜 (X ⊗[𝕜] Z)
    ext1
    exact ContinuousLinearMap.adjoint_lTensor X _
  dagger_whiskerRight {X Z} f Y := by
    have := FiniteDimensional.completeSpace 𝕜 (X ⊗[𝕜] Y)
    have := FiniteDimensional.completeSpace 𝕜 (Z ⊗[𝕜] Y)
    ext1
    exact ContinuousLinearMap.adjoint_rTensor Y _
  isUnitary_associator X Y Z := isUnitary_isoOfLinearIsometryEquiv_hom _
  isUnitary_leftUnitor X := isUnitary_isoOfLinearIsometryEquiv_hom _
  isUnitary_rightUnitor X := isUnitary_isoOfLinearIsometryEquiv_hom _

end TauCeti.FDHilbertCat
