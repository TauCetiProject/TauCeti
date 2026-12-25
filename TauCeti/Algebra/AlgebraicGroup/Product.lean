/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
public import TauCeti.Algebra.Bialgebra.TensorProduct
public import TauCeti.RingTheory.TensorProduct.Maps
import TauCeti.Algebra.Group.Prod

/-!
# Products of convolution monoids of algebra maps

For two bialgebras `H₁` and `H₂` over `R` and every commutative `R`-algebra `A`, the
convolution monoid of algebra maps `(H₁ ⊗[R] H₂) →ₐ[R] A` is multiplicatively equivalent to
the product of the convolution monoids `H₁ →ₐ[R] A` and `H₂ →ₐ[R] A` (`pointsMulEquiv`).
The bialgebras need not be commutative. When they are Hopf algebras these convolution monoids
are groups, so the equivalence is automatically a group isomorphism.

For commutative Hopf algebras, `H₁ ⊗[R] H₂` is the coordinate algebra of the direct product
of the affine group schemes `Spec H₁` and `Spec H₂`. The equivalence identifies the points
of this product group scheme with the product of the points of the two factors.

The equivalence sends a point `f : (H₁ ⊗[R] H₂) →ₐ[R] A` to its two restrictions
`f ∘ (· ⊗ₜ 1)` and `f ∘ (1 ⊗ₜ ·)`; its inverse is Mathlib's tensor-product product map,
`Algebra.TensorProduct.productMap f₁ f₂ : x ⊗ₜ y ↦ f₁ x * f₂ y`. Both restrictions are
instances of pre-composition with the bialgebra morphisms from
`TauCeti.Algebra.Bialgebra.TensorProduct`, so the restriction map is a monoid homomorphism by
`BialgHom.mapDomain`; Mathlib's product map is its inverse by the universal property.

## Main definitions

* `TauCeti.Bialgebra.TensorProduct.includeLeft` and
  `TauCeti.Bialgebra.TensorProduct.includeRight`: the inclusions `x ↦ x ⊗ₜ 1` and
  `y ↦ 1 ⊗ₜ y` packaged as bialgebra morphisms.
* `TauCeti.AffineGroup.Product.pointsMulEquiv`: the convolution monoid isomorphism between
  `(H₁ ⊗[R] H₂) →ₐ[R] A` and the product `(H₁ →ₐ[R] A) × (H₂ →ₐ[R] A)`. When `H₁` and `H₂` are
  Hopf algebras these are convolution groups, so this is automatically a group isomorphism.
* `TauCeti.AffineGroup.Product.mapDomain_projectLeft` and `mapDomain_projectRight`: precomposition
  with a tensor-product projection inserts a point into the corresponding product factor.
* `TauCeti.AffineGroup.Product.pointsMulEquiv_mapDomain_mulBialgHom_comp_map`:
  evaluation on a product morphism gives the pair of its images.
* `TauCeti.AffineGroup.Product.pointsMulEquiv_mapValue`: the product-points equivalence is
  natural in the value algebra.

## References

The tensor-product bialgebra structure and its unit and identity
isomorphisms are from Mathlib's `Mathlib.RingTheory.Bialgebra.TensorProduct`; the universal
property `Algebra.TensorProduct.lift` is from Mathlib's
`Mathlib.RingTheory.TensorProduct.Maps`. The convolution monoid and its contravariant
functoriality `BialgHom.mapDomain` are Tau Ceti's existing functor-of-points
infrastructure, built on the Mathlib convolution monoid of Yaël Dillies, Michał Mrugała and
Yunzhou Xie.
-/

public section

open TensorProduct WithConv

namespace TauCeti

namespace AffineGroup.Product

open _root_.TauCeti.Bialgebra.TensorProduct

variable {R H₁ H₂ A : Type*} [CommSemiring R]
variable [Semiring H₁] [Semiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂]
variable [CommSemiring A] [Algebra R A]

/-- Restriction of an algebra map out of `H₁ ⊗[R] H₂` to its two factors, as a monoid
homomorphism of convolution monoids. Its components are pre-composition with the bialgebra
inclusions `includeLeft` and `includeRight`. -/
noncomputable def restrictHom :
    WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A) →*
      WithConv (H₁ →ₐ[R] A) × WithConv (H₂ →ₐ[R] A) :=
  (BialgHom.mapDomain includeLeft).prod (BialgHom.mapDomain includeRight)

@[simp]
theorem restrictHom_apply (f : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    restrictHom f = (BialgHom.mapDomain includeLeft f, BialgHom.mapDomain includeRight f) := (rfl)

/-- The convolution monoid of `R`-algebra homomorphisms out of a tensor product of
bialgebras `H₁ ⊗[R] H₂` is the product of the convolution monoids out of `H₁` and `H₂`.

For commutative bialgebras, this computes the functor of points of the direct product of
`Spec H₁` and `Spec H₂`: Mathlib's product map sends `x ⊗ₜ y` to `f₁ x * f₂ y`, and
convolution is computed componentwise. When `H₁` and `H₂` are Hopf algebras these convolution
monoids are groups (`AlgHom.convGroupOfSemiring`), so this is automatically a group isomorphism. -/
noncomputable def pointsMulEquiv :
    WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A) ≃* WithConv (H₁ →ₐ[R] A) × WithConv (H₂ →ₐ[R] A) where
  toFun := restrictHom
  invFun p := toConv (Algebra.TensorProduct.productMap p.1.ofConv p.2.ofConv)
  left_inv f := by
    apply WithConv.ofConv_injective
    simp only [restrictHom_apply, BialgHom.mapDomain_apply, ofConv_toConv,
      includeLeft_toAlgHom, includeRight_toAlgHom,
      _root_.AlgHom.productMap_comp_includeLeft_includeRight]
  right_inv p := by
    obtain ⟨f₁, f₂⟩ := p
    simp only [restrictHom_apply, BialgHom.mapDomain_apply,
      includeLeft_toAlgHom, includeRight_toAlgHom, Algebra.TensorProduct.productMap_left,
      Algebra.TensorProduct.productMap_right,
      toConv_ofConv]
  map_mul' := restrictHom.map_mul

@[simp]
theorem pointsMulEquiv_apply (f : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    pointsMulEquiv f =
      (BialgHom.mapDomain includeLeft f, BialgHom.mapDomain includeRight f) := (rfl)

@[simp]
theorem pointsMulEquiv_symm_apply
    (p : WithConv (H₁ →ₐ[R] A) × WithConv (H₂ →ₐ[R] A)) :
    pointsMulEquiv.symm p = toConv (Algebra.TensorProduct.productMap p.1.ofConv p.2.ofConv) :=
  (rfl)

variable {H : Type*} [CommSemiring H] [_root_.Bialgebra R H] in
/-- A point evaluated on the product morphism gives the pair of its two images. -/
theorem pointsMulEquiv_mapDomain_mulBialgHom_comp_map
    (f : H₁ →ₐc[R] H) (g : H₂ →ₐc[R] H) (x : WithConv (H →ₐ[R] A)) :
    pointsMulEquiv (BialgHom.mapDomain
      ((_root_.Bialgebra.mulBialgHom R H).comp (_root_.Bialgebra.TensorProduct.map f g)) x) =
      ((BialgHom.mapDomain f).prod (BialgHom.mapDomain g)) x := by
  rw [pointsMulEquiv_apply, MonoidHom.prod_apply]
  simp only [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp,
    mulBialgHom_comp_map_comp_includeLeft, mulBialgHom_comp_map_comp_includeRight]

/-- Precomposition with the left tensor-product projection inserts a point as the left factor of
the product, with the identity in the right factor. -/
@[simp]
theorem mapDomain_projectLeft (g : WithConv (H₁ →ₐ[R] A)) :
    toConv (g.ofConv.comp (Bialgebra.TensorProduct.projectLeft
      (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom) =
      pointsMulEquiv.symm (g, 1) := by
  apply WithConv.ofConv_injective
  apply Algebra.TensorProduct.ext'
  intro x y
  simp [AlgHom.convOne_apply, Algebra.smul_def, mul_comm]

/-- Precomposition with the right tensor-product projection inserts a point as the right factor of
the product, with the identity in the left factor. -/
@[simp]
theorem mapDomain_projectRight (g : WithConv (H₂ →ₐ[R] A)) :
    toConv (g.ofConv.comp (Bialgebra.TensorProduct.projectRight
      (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom) =
      pointsMulEquiv.symm ((1 : WithConv (H₁ →ₐ[R] A)), g) := by
  apply WithConv.ofConv_injective
  apply Algebra.TensorProduct.ext'
  intro x y
  simp [AlgHom.convOne_apply, Algebra.smul_def]

section

variable {H : Type*} [Semiring H] [_root_.Bialgebra R H] (f : H →ₐc[R] H₁ ⊗[R] H₂)
  (x : WithConv (H₁ →ₐ[R] A)) (y : WithConv (H₂ →ₐ[R] A))

/-- Restricting a morphism out of a product to the first factor evaluates it at
the identity in the second factor. -/
theorem mapDomain_projectLeft_comp :
    (projectLeft.comp f).mapDomain x = f.mapDomain (pointsMulEquiv.symm (x, 1)) := by
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  rw [BialgHom.mapDomain_apply _ x, mapDomain_projectLeft]

/-- Restricting a morphism out of a product to the second factor evaluates it at
the identity in the first factor. -/
theorem mapDomain_projectRight_comp :
    (projectRight.comp f).mapDomain y = f.mapDomain (pointsMulEquiv.symm (1, y)) := by
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  rw [BialgHom.mapDomain_apply _ y, mapDomain_projectRight]

/-- The two restrictions to the coordinate factors have commuting values. -/
theorem commute_mapDomain_projectLeft_projectRight :
    Commute ((projectLeft.comp f).mapDomain x) ((projectRight.comp f).mapDomain y) := by
  rw [mapDomain_projectLeft_comp, mapDomain_projectRight_comp]
  let e := pointsMulEquiv (R := R) (H₁ := H₁) (H₂ := H₂) (A := A)
  simpa only [e, MulEquiv.coe_toMonoidHom] using
    (e.symm.toMonoidHom.commute_apply_mk_one_apply_one_mk x y).map f.mapDomain

/-- A morphism out of a product is the pointwise product of its restrictions to
the two factors. -/
theorem mapDomain_pointsMulEquiv_symm_eq_mul :
    f.mapDomain (pointsMulEquiv.symm (x, y)) =
      (projectLeft.comp f).mapDomain x * (projectRight.comp f).mapDomain y := by
  rw [mapDomain_projectLeft_comp, mapDomain_projectRight_comp]
  let e := pointsMulEquiv (R := R) (H₁ := H₁) (H₂ := H₂) (A := A)
  rw [← map_mul]
  apply congrArg f.mapDomain
  let g : WithConv (H₁ →ₐ[R] A) × WithConv (H₂ →ₐ[R] A) →*
      WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A) := e.symm.toMonoidHom
  simpa only [g, e, MulEquiv.coe_toMonoidHom] using (g.apply_mk_one_mul_apply_one_mk x y).symm

end

variable {B : Type*} [CommSemiring B] [Algebra R B]

/-- Restricting a product point to the two factors commutes with post-composition in the value
algebra. This is the naturality square for the restriction homomorphism underlying
`pointsMulEquiv`. -/
theorem restrictHom_mapValue (φ : A →ₐ[R] B)
    (f : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    restrictHom (AlgHom.mapValue (H := H₁ ⊗[R] H₂) φ f) =
      (AlgHom.mapValue (H := H₁) φ (restrictHom f).1,
        AlgHom.mapValue (H := H₂) φ (restrictHom f).2) := by
  rw [restrictHom_apply, restrictHom_apply]
  exact Prod.ext
    (DFunLike.congr_fun
      (BialgHom.mapValue_mapDomain (H₁ := H₁) (H₂ := H₁ ⊗[R] H₂) includeLeft φ) f)
    (DFunLike.congr_fun
      (BialgHom.mapValue_mapDomain (H₁ := H₂) (H₂ := H₁ ⊗[R] H₂) includeRight φ) f)

/-- The product-points equivalence is natural in the value algebra.

Post-composing an algebra map `(H₁ ⊗[R] H₂) →ₐ[R] A` by `φ : A →ₐ[R] B`, then restricting
to its two factors, gives the same pair as first restricting and then post-composing each
factor map by `φ`. -/
theorem pointsMulEquiv_mapValue (φ : A →ₐ[R] B)
    (f : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    pointsMulEquiv (A := B) (AlgHom.mapValue (H := H₁ ⊗[R] H₂) φ f) =
      (AlgHom.mapValue (H := H₁) φ (pointsMulEquiv f).1,
        AlgHom.mapValue (H := H₂) φ (pointsMulEquiv f).2) :=
  restrictHom_mapValue φ f

/-- First-component form of `pointsMulEquiv_mapValue`. -/
theorem pointsMulEquiv_mapValue_fst (φ : A →ₐ[R] B)
    (f : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    (pointsMulEquiv (A := B) (AlgHom.mapValue (H := H₁ ⊗[R] H₂) φ f)).1 =
      AlgHom.mapValue (H := H₁) φ (pointsMulEquiv f).1 := by
  rw [pointsMulEquiv_mapValue]

/-- Second-component form of `pointsMulEquiv_mapValue`. -/
theorem pointsMulEquiv_mapValue_snd (φ : A →ₐ[R] B)
    (f : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    (pointsMulEquiv (A := B) (AlgHom.mapValue (H := H₁ ⊗[R] H₂) φ f)).2 =
      AlgHom.mapValue (H := H₂) φ (pointsMulEquiv f).2 := by
  rw [pointsMulEquiv_mapValue]

/-- The inverse product-points map is natural in the value algebra.

Assembling an `A`-valued product point from a pair of factor points and then post-composing by
`φ : A →ₐ[R] B` is the same as post-composing both factor points by `φ` and then assembling the
resulting `B`-valued product point. -/
theorem mapValue_pointsMulEquiv_symm_apply (φ : A →ₐ[R] B)
    (p : WithConv (H₁ →ₐ[R] A) × WithConv (H₂ →ₐ[R] A)) :
    AlgHom.mapValue (H := H₁ ⊗[R] H₂) φ
        ((pointsMulEquiv (R := R) (H₁ := H₁) (H₂ := H₂) (A := A)).symm p) =
      (pointsMulEquiv (R := R) (H₁ := H₁) (H₂ := H₂) (A := B)).symm
        (AlgHom.mapValue (H := H₁) φ p.1, AlgHom.mapValue (H := H₂) φ p.2) := by
  simp only [pointsMulEquiv_symm_apply, AlgHom.mapValue_apply]
  rw [_root_.Algebra.TensorProduct.comp_productMap]

end AffineGroup.Product

end TauCeti
