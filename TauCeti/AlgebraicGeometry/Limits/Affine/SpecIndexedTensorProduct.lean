/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.Algebra.Category.CommAlgCat.IndexedTensorProduct
public import TauCeti.RingTheory.PiTensorProduct.FiberwiseMul

import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Products of affine schemes over an affine base

Any product of affine schemes that exists in the slice over an affine base is affine
(`AlgebraicGeometry.isAffine_pi_left`).

The spectrum of the indexed tensor product gives the product of a finite family of
affine schemes over the base. Its projections correspond to the single-factor tensor
inclusions. In particular, deleting a factor in a product of copies of an affine
scheme induces unit insertion on the tensor side.

The two-factor case is Stacks Project, Lemma 26.17.2 (tag 01JQ).
-/

public noncomputable section

open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace AlgebraicGeometry

universe u v

/-- Any existing product of affine schemes over an affine base is affine. -/
instance isAffine_pi_left {X : Scheme.{max u v}} [IsAffine X] {ι : Type v}
    (V : ι → Over X) [HasProduct V] [∀ i, IsAffine (V i).left] :
    IsAffine (∏ᶜ V).left := by
  have := hasLimitsOfSizeShrink.{v, v, u, u} (CommAlgCat.{max u v} Γ(X, ⊤))ᵒᵖ
  -- Postcomposition with the affine presentation preserves the product and its underlying scheme.
  let F := (Over.mapIso X.isoSpec).functor
  exact (essImage_algSpec (G := F.obj (∏ᶜ V))).mp
    ((algSpec Γ(X, ⊤)).essImage.prop_of_isLimit (isLimitOfPreserves F (productIsProduct V))
      fun i ↦ essImage_algSpec.mpr (inferInstanceAs (IsAffine (V i.as).left)))

variable (R : CommRingCat.{max u v}) {ι : Type v} [DecidableEq ι]
  (A : ι → CommAlgCat.{max u v} R)

/-- The projections of the spectrum of a tensor product to the spectra of its factors. -/
abbrev algSpecTensorFan : Fan (fun i ↦ (algSpec R).obj (op (A i))) :=
  Fan.mk ((algSpec R).obj (op (CommAlgCat.of R (⨂[R] i, A i))))
    (fun i ↦ (algSpec R).map ((CommAlgCat.tensorCofan A).inj i).op)

/-- The spectrum of the finite tensor product is a product in the slice over the base. -/
def isLimitAlgSpecTensorFan [Finite ι] : IsLimit (algSpecTensorFan R A) :=
  isLimitFanMkObjOfIsLimit (algSpec R) (fun i ↦ op (A i))
    (fun i ↦ ((CommAlgCat.tensorCofan A).inj i).op)
    (Cofan.IsColimit.op (CommAlgCat.isColimitTensorCofan A))

/-- The product of affine schemes over a common affine base is the spectrum of the tensor product.
-/
def algSpecTensorIsoProduct [Finite ι] :
    (algSpec R).obj (op (CommAlgCat.of R (⨂[R] i, A i))) ≅
      ∏ᶜ fun i ↦ (algSpec R).obj (op (A i)) :=
  (isLimitAlgSpecTensorFan R A).conePointUniqueUpToIso (productIsProduct _)

/-- The canonical comparison identifies each product projection with the corresponding tensor
inclusion. -/
@[reassoc (attr := simp)]
theorem algSpecTensorIsoProduct_hom_comp_π [Finite ι] (i : ι) :
    (algSpecTensorIsoProduct R A).hom ≫ Pi.π _ i =
      (algSpec R).map ((CommAlgCat.tensorCofan A).inj i).op :=
  IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk i)

/-- Selecting projections of a product of spectra corresponds to the tensor map placing each
factor in its selected slot. -/
theorem algSpecTensorIsoProduct_hom_comp_lift [Finite ι] {κ : Type v} [Fintype κ]
    [DecidableEq κ] (f : κ → ι) :
    (algSpecTensorIsoProduct R A).hom ≫
        Pi.lift (fun k ↦ Pi.π (fun i ↦ (algSpec R).obj (op (A i))) (f k)) =
      (algSpec R).map (CommAlgCat.ofHom
        (PiTensorProduct.fiberwiseMul (R := R) (A := fun i ↦ A i) f)).op ≫
          (algSpecTensorIsoProduct R (A ∘ f)).hom := by
  apply Pi.hom_ext
  intro k
  rw [Category.assoc, Pi.lift_comp_π, algSpecTensorIsoProduct_hom_comp_π,
    Category.assoc]
  -- Evaluate the composite at the selected projection, then compose the corresponding ring maps.
  erw [algSpecTensorIsoProduct_hom_comp_π R (A ∘ f) k, ← Functor.map_comp, ← op_comp]
  congr 2
  exact CommAlgCat.hom_ext (AlgHom.ext fun a ↦
    (PiTensorProduct.fiberwiseMul_singleAlgHom (R := R) (A := fun i ↦ A i) f k a).symm)

end AlgebraicGeometry
