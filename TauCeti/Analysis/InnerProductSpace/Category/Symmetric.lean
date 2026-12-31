/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import TauCeti.Analysis.InnerProductSpace.Category.UnitaryDual
public import TauCeti.CategoryTheory.Dagger.UnitaryDual.Symmetric

/-!
# The flip braiding of finite-dimensional Hilbert spaces

The flips `x ⊗ y ↦ y ⊗ x` make the tensor category `TauCeti.FDHilbertCat 𝕜` of finite-dimensional
Hilbert spaces a symmetric monoidal category with unitary braiding, and the forgetful functor to
`ModuleCat 𝕜` is braided.

The dagger of the cup of `X` is the flip followed by the cap of `X`. Hence the pivotal structure
induced by the unitary dual functor is the canonical pivotal structure of a symmetric rigid
category, given by the Drinfeld isomorphisms.

## Main declarations

* `TauCeti.FDHilbertCat.symmetricCategory`: the flip braiding, with
  `TauCeti.FDHilbertCat.braiding_hom_hom`, `TauCeti.FDHilbertCat.braiding_inv_hom` and
  `TauCeti.FDHilbertCat.braiding_hom_hom_tmul`.
* `TauCeti.FDHilbertCat.isUnitary_braiding_hom`: the braiding is unitary.
* `TauCeti.FDHilbertCat.dagger_coevaluation_eq_braiding`: the dagger of the cup is the braided cap.
* `TauCeti.FDHilbertCat.pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory`: the two pivotal
  structures agree.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

universe u

namespace TauCeti.FDHilbertCat

variable {𝕜 : Type u} [RCLike 𝕜]

/-! ### The braiding -/

/-- The flip braiding of finite-dimensional Hilbert spaces, `TensorProduct.commIsometry`. -/
instance braidedCategory : BraidedCategory (FDHilbertCat.{u, u} 𝕜) :=
  .ofFaithful forgetToModule (fun X Y ↦ (commIsometry 𝕜 X Y).toFDHilbertCatIso) fun X Y ↦ by
    ext1
    rw [forgetToModule_μ, forgetToModule_μ, forgetToModule_map,
      LinearIsometryEquiv.toFDHilbertCatIso_hom_hom]
    exact TensorProduct.ext rfl

variable (X Y : FDHilbertCat.{u, u} 𝕜)

/-- The braiding is `TensorProduct.commIsometry`. -/
@[simp] theorem braiding_hom_hom :
    (β_ X Y).hom.hom = (commIsometry 𝕜 X Y : X ⊗[𝕜] Y →L[𝕜] Y ⊗[𝕜] X) :=
  LinearIsometryEquiv.toFDHilbertCatIso_hom_hom _

/-- The inverse braiding is `TensorProduct.commIsometry` in the other direction. -/
@[simp] theorem braiding_inv_hom :
    (β_ X Y).inv.hom = (commIsometry 𝕜 Y X : Y ⊗[𝕜] X →L[𝕜] X ⊗[𝕜] Y) :=
  LinearIsometryEquiv.toFDHilbertCatIso_inv_hom _

variable {X Y} in
/-- The braiding sends `x ⊗ y` to `y ⊗ x`. -/
@[simp↓] theorem braiding_hom_hom_tmul (x : X) (y : Y) :
    ((β_ X Y).hom.hom : X ⊗[𝕜] Y →L[𝕜] Y ⊗[𝕜] X) (x ⊗ₜ y) = y ⊗ₜ x := by
  rw [braiding_hom_hom]
  exact TensorProduct.comm_tmul 𝕜 X Y x y

/-- The forgetful functor to `𝕜`-modules is braided. -/
instance : (forgetToModule (𝕜 := 𝕜) : FDHilbertCat.{u, u} 𝕜 ⥤ _).Braided where
  braided X Y := by
    ext1
    rw [forgetToModule_μ, forgetToModule_μ, forgetToModule_map, braiding_hom_hom]
    exact TensorProduct.ext rfl

/-- Finite-dimensional Hilbert spaces form a symmetric monoidal category under the flip. -/
instance symmetricCategory : SymmetricCategory (FDHilbertCat.{u, u} 𝕜) :=
  .ofFaithful forgetToModule

/-- The flip braiding is unitary. -/
@[simp] theorem isUnitary_braiding_hom : IsUnitary (β_ X Y).hom :=
  LinearIsometryEquiv.isUnitary_toFDHilbertCatIso_hom _

/-- The dagger of the flip braiding is its inverse. -/
@[simp] theorem dagger_braiding_hom : dagger (β_ X Y).hom = (β_ X Y).inv :=
  (β_ X Y).dagger_hom_eq_inv_of_isUnitary (isUnitary_braiding_hom X Y)

/-- The dagger of the inverse of the flip braiding is the braiding. -/
@[simp] theorem dagger_braiding_inv : dagger (β_ X Y).inv = (β_ X Y).hom := by
  rw [← dagger_braiding_hom, dagger_dagger]

/-! ### The pivotal structure -/

/-- The dagger of the cup of `X` is the flip followed by the cap of `X`: both send `x ⊗ φ` to
`φ x`. -/
theorem dagger_coevaluation_eq_braiding :
    dagger (η_ X (dual X)) = (β_ X (dual X)).hom ≫ ε_ X (dual X) := by
  ext1
  rw [ObjectProperty.FullSubcategory.comp_hom, braiding_hom_hom, HilbertCat.comp_eq_comp]
  refine ContinuousLinearMap.coe_injective (TensorProduct.ext' fun x φ ↦ ?_)
  exact (dagger_coevaluation_hom_tmul x φ).trans (StrongDual.evaluation_hom_tmul φ x).symm

/-- The pivotal structure induced by the unitary dual functor of finite-dimensional Hilbert spaces
is the canonical one of a symmetric rigid category, given by the Drinfeld isomorphisms. -/
theorem pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory :
    pivotalCategoryOfUnitaryDual (FDHilbertCat.{u, u} 𝕜) = symmetricPivotalCategory :=
  pivotalCategoryOfUnitaryDual_eq_symmetricPivotalCategory_iff.2 dagger_coevaluation_eq_braiding

end TauCeti.FDHilbertCat
