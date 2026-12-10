/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.LinearAlgebra.TensorProduct.Map

/-!
# Tensor products of abelian groups in `AddCommGrpCat`

Two morphisms of `AddCommGrpCat` out of the tensor product `A ⊗[ℤ] B` of abelian groups agree if
they agree on pure tensors (`AddCommGrpCat.tensor_hom_ext`). Tensoring on the left with a fixed
abelian group `A` defines an additive endofunctor `AddCommGrpCat.tensorLeft A` on `AddCommGrpCat`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, files
  `src/Lib/Cohomology/Hodge/CupProduct.lean` (declaration `New.Variety.addCommGrp_tensor_hom_ext`)
  and `src/Lib/PadicComparison/HodgeTate/Map.lean`; Apache 2.0, Copyright 2026 Anthropic, PBC.
  The lemmas and functor are adapted from these declarations.
-/

public section

open CategoryTheory TensorProduct

universe w

namespace AddCommGrpCat

/-- Two homomorphisms out of a tensor product of abelian groups agree if they agree on pure
tensors. -/
lemma tensor_hom_ext {A B X : AddCommGrpCat.{w}} {f g : AddCommGrpCat.of (A ⊗[ℤ] B) ⟶ X}
    (h : ∀ (a : A) (b : B), f (a ⊗ₜ b) = g (a ⊗ₜ b)) : f = g :=
  AddCommGrpCat.hom_ext (AddMonoidHom.toIntLinearMap_injective (TensorProduct.ext' h))

/-- Tensoring on the left with a fixed abelian group `A` as an endofunctor of `AddCommGrpCat`. -/
@[expose] noncomputable def tensorLeft (A : AddCommGrpCat.{w}) :
    AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} where
  obj B := AddCommGrpCat.of (A ⊗[ℤ] B)
  map f := ofHom (TensorProduct.map (LinearMap.id (R := ℤ) (M := A)) f.hom.toIntLinearMap)
  map_id _ := tensor_hom_ext fun _ _ ↦ by simp
  map_comp _ _ := tensor_hom_ext fun _ _ ↦ by simp

/-- Two morphisms out of `(tensorLeft A).obj X` agree if they agree on pure tensors. -/
-- The `show (tensorLeft A).obj X from a ⊗ₜ x` ascription lets downstream `rw` steps (which check
-- types at `implicit` transparency) match `ConcreteCategory.hom` on `(tensorLeft A).obj X`.
lemma tensorLeft_hom_ext {A X Y : AddCommGrpCat.{w}} {f g : (tensorLeft A).obj X ⟶ Y}
    (h : ∀ (a : A) (x : X),
      f (show (tensorLeft A).obj X from a ⊗ₜ x) = g (show (tensorLeft A).obj X from a ⊗ₜ x)) :
    f = g :=
  tensor_hom_ext h

/-- Action of `(tensorLeft A).map f` on pure tensors. -/
-- The `show (tensorLeft A).obj X from a ⊗ₜ x` ascription lets downstream `rw` steps (which check
-- types at `implicit` transparency) match `ConcreteCategory.hom` on `(tensorLeft A).obj X`.
@[simp]
lemma tensorLeft_map_tmul (A : AddCommGrpCat.{w}) {X Y : AddCommGrpCat.{w}} (f : X ⟶ Y)
    (a : A) (x : X) :
    (tensorLeft A).map f (show (tensorLeft A).obj X from a ⊗ₜ x) = a ⊗ₜ f x :=
  (rfl)

instance (A : AddCommGrpCat.{w}) : (tensorLeft A).Additive where
  map_add := tensorLeft_hom_ext fun _ _ ↦ by
    rw [AddCommGrpCat.hom_add_apply, tensorLeft_map_tmul, tensorLeft_map_tmul, tensorLeft_map_tmul,
      AddCommGrpCat.hom_add_apply, tmul_add]
    -- `(tensorLeft A).obj Y` is definitionally `AddCommGrpCat.of (A ⊗[ℤ] Y)`, so addition matches.
    rfl

end AddCommGrpCat
