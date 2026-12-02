/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import TauCeti.RingTheory.PiTensorProduct.Map

/-!
# Finite coproducts of commutative algebras

The tensor product of a finite family of commutative algebras is its categorical
coproduct. The inclusions are the maps inserting a single element among units.
-/

public noncomputable section

open CategoryTheory Limits
open scoped TensorProduct

namespace CommAlgCat

universe u v

variable {R : Type v} [CommRing R] {ι : Type u} [DecidableEq ι]
  (A : ι → CommAlgCat.{max u v} R)

/-- The cocone of the single-factor inclusions into the indexed tensor product. -/
abbrev tensorCofan : Cofan A :=
  Cofan.mk (CommAlgCat.of R (⨂[R] i, A i))
    (fun i ↦ CommAlgCat.ofHom (PiTensorProduct.singleAlgHom (R := R) (A := fun j ↦ A j) i))

/-- Each cocone leg inserts an element in its tensor factor. -/
@[simp]
theorem tensorCofan_inj (i : ι) :
    (tensorCofan A).inj i =
      CommAlgCat.ofHom (PiTensorProduct.singleAlgHom (R := R) (A := fun j ↦ A j) i) :=
  (rfl)

/-- The cocone of single-factor inclusions is a coproduct cocone. -/
def isColimitTensorCofan [Finite ι] : IsColimit (tensorCofan A) :=
  let := Fintype.ofFinite ι
  Cofan.IsColimit.mk _ (fun s ↦ CommAlgCat.ofHom (PiTensorProduct.productMap fun i ↦ (s.inj i).hom))
    (fun _s i ↦ CommAlgCat.hom_ext (PiTensorProduct.productMap_comp_singleAlgHom _ i))
    (fun _s _f h ↦ CommAlgCat.hom_ext (PiTensorProduct.algHom_ext fun i ↦
      congrArg CommAlgCat.Hom.hom ((h i).trans
        (CommAlgCat.hom_ext (PiTensorProduct.productMap_comp_singleAlgHom _ i)).symm)))

end CommAlgCat
