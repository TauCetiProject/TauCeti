/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Basic
public import TauCeti.LinearAlgebra.BilinearForm.Prod

/-!
# Isometric equivalences of orthogonal sums of bilinear forms

The orthogonal sum `B₁.prod B₂` of bilinear forms is functorial for isometric equivalences, and the
linear equivalences exchanging, reassociating and deleting factors of a product are isometric. These
are the counterparts for bilinear forms of the isometric equivalences of products of quadratic maps
in `Mathlib.LinearAlgebra.QuadraticForm.Prod`.

## Main definitions

* `LinearMap.BilinForm.IsometryEquiv.prod`: the orthogonal sum of two isometric equivalences.
* `LinearMap.BilinForm.IsometryEquiv.prodComm`, `LinearMap.BilinForm.IsometryEquiv.prodAssoc`:
  `LinearEquiv.prodComm` and `LinearEquiv.prodAssoc` are isometric.
* `LinearMap.BilinForm.IsometryEquiv.uniqueProd`, `LinearMap.BilinForm.IsometryEquiv.prodUnique`:
  a trivial factor can be deleted from an orthogonal sum.

## Main results

* `LinearMap.BilinForm.IsometryEquiv.prod_refl`, `LinearMap.BilinForm.IsometryEquiv.prod_trans`:
  the orthogonal sum preserves identities and composition.
* `LinearMap.BilinForm.Equivalent.prod`: orthogonal sums of equivalent forms are equivalent.
-/

public section

namespace LinearMap.BilinForm.IsometryEquiv

variable {R M₁ M₂ M₃ N₁ N₂ : Type*} [CommSemiring R] [AddCommMonoid M₁] [AddCommMonoid M₂]
  [AddCommMonoid M₃] [AddCommMonoid N₁] [AddCommMonoid N₂] [Module R M₁] [Module R M₂]
  [Module R M₃] [Module R N₁] [Module R N₂]

section Prod

variable {B₁ : LinearMap.BilinForm R M₁} {B₂ : LinearMap.BilinForm R M₂}
  {C₁ : LinearMap.BilinForm R N₁} {C₂ : LinearMap.BilinForm R N₂}

/-- The orthogonal sum of two isometric equivalences. -/
def prod (e₁ : B₁.IsometryEquiv C₁) (e₂ : B₂.IsometryEquiv C₂) :
    (B₁.prod B₂).IsometryEquiv (C₁.prod C₂) where
  toLinearEquiv := e₁.toLinearEquiv.prodCongr e₂.toLinearEquiv
  map_app' x y := by simp

/-- An orthogonal sum of isometric equivalences acts componentwise. -/
@[simp]
theorem prod_apply (e₁ : B₁.IsometryEquiv C₁) (e₂ : B₂.IsometryEquiv C₂) (x : M₁ × M₂) :
    e₁.prod e₂ x = (e₁ x.1, e₂ x.2) :=
  (rfl)

/-- The inverse of an orthogonal sum of isometric equivalences is the orthogonal sum of the
inverses. -/
@[simp]
theorem prod_symm (e₁ : B₁.IsometryEquiv C₁) (e₂ : B₂.IsometryEquiv C₂) :
    (e₁.prod e₂).symm = e₁.symm.prod e₂.symm :=
  (rfl)

/-- The orthogonal sum of identities is the identity. -/
@[simp]
theorem prod_refl (B₁ : LinearMap.BilinForm R M₁) (B₂ : LinearMap.BilinForm R M₂) :
    (refl B₁).prod (refl B₂) = refl (B₁.prod B₂) :=
  DFunLike.ext _ _ fun x ↦ by simp

/-- Orthogonal sums of isometric equivalences compose componentwise. -/
theorem prod_trans {P₁ P₂ : Type*} [AddCommMonoid P₁] [AddCommMonoid P₂] [Module R P₁]
    [Module R P₂] {D₁ : LinearMap.BilinForm R P₁} {D₂ : LinearMap.BilinForm R P₂}
    (e₁ : B₁.IsometryEquiv C₁) (e₂ : B₂.IsometryEquiv C₂) (f₁ : C₁.IsometryEquiv D₁)
    (f₂ : C₂.IsometryEquiv D₂) :
    (e₁.prod e₂).trans (f₁.prod f₂) = (e₁.trans f₁).prod (e₂.trans f₂) :=
  DFunLike.ext _ _ fun x ↦ by simp

/-- Orthogonal sums of equivalent forms are equivalent. -/
theorem _root_.LinearMap.BilinForm.Equivalent.prod (h₁ : B₁.Equivalent C₁)
    (h₂ : B₂.Equivalent C₂) : (B₁.prod B₂).Equivalent (C₁.prod C₂) :=
  Nonempty.map2 IsometryEquiv.prod h₁ h₂

end Prod

variable (B₁ : LinearMap.BilinForm R M₁) (B₂ : LinearMap.BilinForm R M₂)
  (B₃ : LinearMap.BilinForm R M₃)

/-- `LinearEquiv.prodComm` is isometric. -/
def prodComm : (B₁.prod B₂).IsometryEquiv (B₂.prod B₁) where
  toLinearEquiv := .prodComm R M₁ M₂
  map_app' x y := by simp [add_comm]

@[simp]
theorem prodComm_apply (x : M₁ × M₂) : prodComm B₁ B₂ x = x.swap :=
  (rfl)

@[simp]
theorem prodComm_symm : (prodComm B₁ B₂).symm = prodComm B₂ B₁ :=
  (rfl)

/-- `LinearEquiv.prodAssoc` is isometric. -/
def prodAssoc : ((B₁.prod B₂).prod B₃).IsometryEquiv (B₁.prod (B₂.prod B₃)) where
  toLinearEquiv := .prodAssoc R M₁ M₂ M₃
  map_app' x y := by simp [add_assoc]

@[simp]
theorem prodAssoc_apply (x : (M₁ × M₂) × M₃) :
    prodAssoc B₁ B₂ B₃ x = (x.1.1, x.1.2, x.2) :=
  (rfl)

@[simp]
theorem prodAssoc_symm_apply (x : M₁ × M₂ × M₃) :
    (prodAssoc B₁ B₂ B₃).symm x = ((x.1, x.2.1), x.2.2) :=
  (rfl)

/-- `LinearEquiv.uniqueProd` is isometric: a left factor carried by a trivial module can be deleted
from an orthogonal sum. -/
def uniqueProd [Unique M₁] : (B₁.prod B₂).IsometryEquiv B₂ where
  toLinearEquiv := .uniqueProd
  map_app' x _ := by simp [Subsingleton.elim x.1 0]

@[simp]
theorem uniqueProd_apply [Unique M₁] (x : M₁ × M₂) : uniqueProd B₁ B₂ x = x.2 :=
  (rfl)

@[simp]
theorem uniqueProd_symm_apply [Unique M₁] (x : M₂) : (uniqueProd B₁ B₂).symm x = (0, x) :=
  Prod.ext (Subsingleton.elim _ _) rfl

/-- `LinearEquiv.prodUnique` is isometric: a right factor carried by a trivial module can be deleted
from an orthogonal sum. -/
def prodUnique [Unique M₂] : (B₁.prod B₂).IsometryEquiv B₁ where
  toLinearEquiv := .prodUnique
  map_app' x _ := by simp [Subsingleton.elim x.2 0]

@[simp]
theorem prodUnique_apply [Unique M₂] (x : M₁ × M₂) : prodUnique B₁ B₂ x = x.1 :=
  (rfl)

@[simp]
theorem prodUnique_symm_apply [Unique M₂] (x : M₁) : (prodUnique B₁ B₂).symm x = (x, 0) :=
  Prod.ext rfl (Subsingleton.elim _ _)

end LinearMap.BilinForm.IsometryEquiv
