/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Product
import TauCeti.Algebra.Group.Prod

/-!
# Homomorphisms out of a product of affine groups

A homomorphism out of a product `G₁ × G₂` of affine groups is determined by its restrictions to
the two factors, whose images commute. In coordinates the restrictions are the composites with the
counit projections `H₁ ⊗ H₂ → H₁` and `H₁ ⊗ H₂ → H₂`. If one restriction is trivial, the
homomorphism factors through the projection to the other factor.

Conversely, two homomorphisms `G₁ → G` and `G₂ → G` whose images commute have a product
`G₁ × G₂ → G`, `(y₁, y₂) ↦ y₁ y₂`, and it is the only homomorphism with these restrictions. In
coordinates it is `(f ⊗ g) ∘ Δ`. The images commute as soon as the two generic points, with values
in `H₁ ⊗ H₂`, do.

## Main definitions

* `TauCeti.AffineGroup.Product.lift`: the product of two homomorphisms with commuting images.

## Main results

* `TauCeti.AffineGroup.Product.mapDomain_projectLeft_mul_projectRight`: a homomorphism out of a
  product is the product of its restrictions to the factors.
* `TauCeti.AffineGroup.Product.commute_mapDomain_projectLeft_projectRight`: the images of the two
  factors commute.
* `TauCeti.AffineGroup.Product.includeRight_comp_projectRight_comp_eq` and
  `TauCeti.AffineGroup.Product.includeLeft_comp_projectLeft_comp_eq`: a homomorphism that is
  trivial on one factor factors through the projection to the other.
* `TauCeti.AffineGroup.Product.hom_ext`: a homomorphism out of a product is determined by its
  restrictions to the factors.
* `TauCeti.AffineGroup.Product.mapDomain_lift`: on points, `lift f g h` is `(y₁, y₂) ↦ y₁ y₂`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 5.
-/

public section

open TensorProduct WithConv

namespace TauCeti

open _root_.TauCeti.Bialgebra.TensorProduct

namespace AffineGroup.Product

section Restriction

variable {R H₁ H₂ A Q : Type*} [CommSemiring R]
variable [Semiring H₁] [Semiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂]
variable [Semiring Q] [_root_.Bialgebra R Q]
variable [CommSemiring A] [Algebra R A]

/-- A homomorphism `φ` out of a product group is the product of its restrictions to the two
factors: `φ (y₁, y₂) = φ (y₁, 1) * φ (1, y₂)`. -/
theorem mapDomain_projectLeft_mul_projectRight (φ : Q →ₐc[R] H₁ ⊗[R] H₂)
    (y : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    BialgHom.mapDomain (projectLeft.comp φ) (BialgHom.mapDomain includeLeft y) *
      BialgHom.mapDomain (projectRight.comp φ) (BialgHom.mapDomain includeRight y) =
      BialgHom.mapDomain φ y := by
  let e := pointsMulEquiv (R := R) (H₁ := H₁) (H₂ := H₂) (A := A)
  have h := ((BialgHom.mapDomain φ).comp e.symm.toMonoidHom).apply_mk_one_mul_apply_one_mk
    (BialgHom.mapDomain includeLeft y) (BialgHom.mapDomain includeRight y)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at h
  rw [← pointsMulEquiv_apply, e.symm_apply_apply, ← mapDomain_projectLeft,
    ← mapDomain_projectRight, ← BialgHom.mapDomain_apply, ← BialgHom.mapDomain_apply] at h
  simpa only [BialgHom.mapDomain_comp, MonoidHom.comp_apply] using h

/-- The images of the two factors under a homomorphism out of a product group commute. -/
theorem commute_mapDomain_projectLeft_projectRight (φ : Q →ₐc[R] H₁ ⊗[R] H₂)
    (y : WithConv (H₁ →ₐ[R] A)) (z : WithConv (H₂ →ₐ[R] A)) :
    Commute (BialgHom.mapDomain (projectLeft.comp φ) y)
      (BialgHom.mapDomain (projectRight.comp φ) z) := by
  have h := (MonoidHom.commute_apply_mk_one_apply_one_mk
    (pointsMulEquiv (R := R) (H₁ := H₁) (H₂ := H₂) (A := A)).symm.toMonoidHom y z).map
      (BialgHom.mapDomain φ)
  rw [MulEquiv.coe_toMonoidHom, ← mapDomain_projectLeft, ← mapDomain_projectRight,
    ← BialgHom.mapDomain_apply, ← BialgHom.mapDomain_apply] at h
  simpa only [BialgHom.mapDomain_comp, MonoidHom.comp_apply] using h

end Restriction

section Factorization

variable {R H₁ H₂ Q : Type*} [CommSemiring R]
variable [CommSemiring H₁] [CommSemiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂]
variable [Semiring Q] [_root_.Bialgebra R Q]

/-- A homomorphism out of a product that is trivial on the left factor factors through the
projection to the right factor. -/
theorem includeRight_comp_projectRight_comp_eq (φ : Q →ₐc[R] H₁ ⊗[R] H₂)
    (hφ : projectLeft.comp φ = (_root_.Bialgebra.unitBialgHom R H₁).comp
      (_root_.Bialgebra.counitBialgHom R Q)) :
    includeRight.comp (projectRight.comp φ) = φ := by
  have h := mapDomain_projectLeft_mul_projectRight φ (toConv (AlgHom.id R (H₁ ⊗[R] H₂)))
  rw [hφ, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom, one_mul, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp] at h
  ext x
  simpa [BialgHom.mapDomain_apply] using congrArg (fun y ↦ y.ofConv x) h

/-- A homomorphism out of a product that is trivial on the right factor factors through the
projection to the left factor. -/
theorem includeLeft_comp_projectLeft_comp_eq (φ : Q →ₐc[R] H₁ ⊗[R] H₂)
    (hφ : projectRight.comp φ = (_root_.Bialgebra.unitBialgHom R H₂).comp
      (_root_.Bialgebra.counitBialgHom R Q)) :
    includeLeft.comp (projectLeft.comp φ) = φ := by
  have h := mapDomain_projectLeft_mul_projectRight φ (toConv (AlgHom.id R (H₁ ⊗[R] H₂)))
  rw [hφ, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom, mul_one, ← MonoidHom.comp_apply,
    ← BialgHom.mapDomain_comp] at h
  ext x
  simpa [BialgHom.mapDomain_apply] using congrArg (fun y ↦ y.ofConv x) h

end Factorization

section Lift

variable {R H₁ H₂ Q : Type*} [CommSemiring R]
variable [CommSemiring H₁] [CommSemiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂]
variable [Semiring Q] [_root_.Bialgebra R Q]

/-- A homomorphism out of a product group is determined by its restrictions to the two factors. -/
theorem hom_ext {φ ψ : Q →ₐc[R] H₁ ⊗[R] H₂} (hl : projectLeft.comp φ = projectLeft.comp ψ)
    (hr : projectRight.comp φ = projectRight.comp ψ) : φ = ψ := by
  have h := mapDomain_projectLeft_mul_projectRight φ (toConv (AlgHom.id R (H₁ ⊗[R] H₂)))
  rw [hl, hr, mapDomain_projectLeft_mul_projectRight ψ] at h
  ext x
  simpa [BialgHom.mapDomain_apply] using congrArg (fun y ↦ y.ofConv x) h.symm

variable (f : Q →ₐc[R] H₁) (g : Q →ₐc[R] H₂)

/-- The product of the generic points of `f` and `g` specializes to the product of any two
points. -/
private theorem mapValue_generic_mul {A : Type*} [CommSemiring A] [Algebra R A]
    (y : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    AlgHom.mapValue y.ofConv
        (BialgHom.mapDomain f (toConv Algebra.TensorProduct.includeLeft) *
          BialgHom.mapDomain g (toConv Algebra.TensorProduct.includeRight)) =
      BialgHom.mapDomain f (BialgHom.mapDomain includeLeft y) *
        BialgHom.mapDomain g (BialgHom.mapDomain includeRight y) := by
  rw [map_mul]
  simp only [AlgHom.mapValue_apply, BialgHom.mapDomain_apply, AlgHom.comp_assoc,
    includeLeft_toAlgHom, includeRight_toAlgHom]

variable {f g}

/-- If the images of the generic points of two homomorphisms commute, then the images of all
points of the two groups commute, over every value algebra. -/
theorem commute_mapDomain_of_generic
    (h : Commute
      (BialgHom.mapDomain f
        (toConv (Algebra.TensorProduct.includeLeft : H₁ →ₐ[R] H₁ ⊗[R] H₂)))
      (BialgHom.mapDomain g (toConv Algebra.TensorProduct.includeRight)))
    {A : Type*} [CommSemiring A] [Algebra R A]
    (y : WithConv (H₁ →ₐ[R] A)) (z : WithConv (H₂ →ₐ[R] A)) :
    Commute (BialgHom.mapDomain f y) (BialgHom.mapDomain g z) := by
  have h' := h.map (AlgHom.mapValue (H := Q)
    (Algebra.TensorProduct.productMap y.ofConv z.ofConv))
  simpa only [AlgHom.mapValue_apply, BialgHom.mapDomain_apply, ofConv_toConv,
    ← AlgHom.comp_assoc, Algebra.TensorProduct.productMap_left,
    Algebra.TensorProduct.productMap_right] using h'

/-- The pointwise product of two homomorphisms with commuting images is multiplicative. -/
private theorem mapDomain_mul_mapDomain_mul
    (h : Commute
      (BialgHom.mapDomain f
        (toConv (Algebra.TensorProduct.includeLeft : H₁ →ₐ[R] H₁ ⊗[R] H₂)))
      (BialgHom.mapDomain g (toConv Algebra.TensorProduct.includeRight)))
    {A : Type*} [CommSemiring A] [Algebra R A] (y z : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    BialgHom.mapDomain f (BialgHom.mapDomain includeLeft (y * z)) *
        BialgHom.mapDomain g (BialgHom.mapDomain includeRight (y * z)) =
      BialgHom.mapDomain f (BialgHom.mapDomain includeLeft y) *
          BialgHom.mapDomain g (BialgHom.mapDomain includeRight y) *
        (BialgHom.mapDomain f (BialgHom.mapDomain includeLeft z) *
          BialgHom.mapDomain g (BialgHom.mapDomain includeRight z)) := by
  rw [map_mul, map_mul, map_mul, map_mul]
  exact (commute_mapDomain_of_generic h _ _).mul_mul_mul_comm _ _

variable (f g)

/-- **The product of two homomorphisms with commuting images.** Let `f` and `g` be the coordinate
morphisms of homomorphisms `G₁ → G` and `G₂ → G` whose images commute, which is tested on the
generic points. Then `lift f g h` is the coordinate morphism of the homomorphism `G₁ × G₂ → G`,
`(y₁, y₂) ↦ y₁ y₂`. -/
noncomputable def lift
    (h : Commute
      (BialgHom.mapDomain f
        (toConv (Algebra.TensorProduct.includeLeft : H₁ →ₐ[R] H₁ ⊗[R] H₂)))
      (BialgHom.mapDomain g (toConv Algebra.TensorProduct.includeRight))) :
    Q →ₐc[R] H₁ ⊗[R] H₂ :=
  BialgHom.ofAlgHom
    (BialgHom.mapDomain f (toConv Algebra.TensorProduct.includeLeft) *
      BialgHom.mapDomain g (toConv Algebra.TensorProduct.includeRight)).ofConv
    (by
      have hu := mapValue_generic_mul f g (1 : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] R))
      rw [map_one, map_one, map_one, map_one, one_mul, AlgHom.mapValue_apply] at hu
      rw [← Bialgebra.ofConv_one_eq_counitAlgHom, ← Bialgebra.ofConv_one_eq_counitAlgHom, ← hu,
        ofConv_toConv])
    (AlgHom.map_comp_comulAlgHom_of_mul _ fun y z ↦ by
      rw [← AlgHom.mapValue_apply, ← AlgHom.mapValue_apply, ← AlgHom.mapValue_apply,
        mapValue_generic_mul, mapValue_generic_mul, mapValue_generic_mul,
        mapDomain_mul_mapDomain_mul h])

variable (h : Commute
  (BialgHom.mapDomain f (toConv (Algebra.TensorProduct.includeLeft : H₁ →ₐ[R] H₁ ⊗[R] H₂)))
  (BialgHom.mapDomain g (toConv Algebra.TensorProduct.includeRight)))

/-- On points, the product of two homomorphisms with commuting images is `(y₁, y₂) ↦ y₁ y₂`. -/
theorem mapDomain_lift {A : Type*} [CommSemiring A] [Algebra R A]
    (y : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    BialgHom.mapDomain (lift f g h) y =
      BialgHom.mapDomain f (BialgHom.mapDomain includeLeft y) *
        BialgHom.mapDomain g (BialgHom.mapDomain includeRight y) := by
  rw [← mapValue_generic_mul, AlgHom.mapValue_apply, BialgHom.mapDomain_apply]
  rfl

/-- In coordinates, the product of two homomorphisms with commuting images is `(f ⊗ g) ∘ Δ`. -/
theorem lift_apply (x : Q) :
    lift f g h x = Algebra.TensorProduct.map (f : Q →ₐ[R] H₁) (g : Q →ₐ[R] H₂)
      (Coalgebra.comul (R := R) x) := by
  have hid : Algebra.TensorProduct.lift
      (Algebra.TensorProduct.includeLeft : H₁ →ₐ[R] H₁ ⊗[R] H₂)
      Algebra.TensorProduct.includeRight (fun _ _ ↦ .all _ _) = AlgHom.id R _ :=
    Algebra.TensorProduct.ext' fun a b ↦ by simp
  have hx := AlgHom.toConv_comp_convMul_toConv_comp_apply
    (Algebra.TensorProduct.includeLeft : H₁ →ₐ[R] H₁ ⊗[R] H₂) (f : Q →ₐ[R] H₁)
    Algebra.TensorProduct.includeRight (g : Q →ₐ[R] H₂) x
  rw [hid, AlgHom.id_apply] at hx
  rw [← hx, lift, BialgHom.ofAlgHom_apply, BialgHom.mapDomain_apply, BialgHom.mapDomain_apply,
    ofConv_toConv, ofConv_toConv]

/-- The restriction of `lift f g h` to the left factor is `f`. -/
@[simp]
theorem projectLeft_comp_lift : projectLeft.comp (lift f g h) = f := by
  ext x
  rw [BialgHom.comp_apply, lift_apply, Bialgebra.TensorProduct.projectLeft_map_apply,
    projectLeft_comul, BialgHom.coe_toAlgHom]

/-- The restriction of `lift f g h` to the right factor is `g`. -/
@[simp]
theorem projectRight_comp_lift : projectRight.comp (lift f g h) = g := by
  ext x
  rw [BialgHom.comp_apply, lift_apply, Bialgebra.TensorProduct.projectRight_map_apply,
    projectRight_comul, BialgHom.coe_toAlgHom]

end Lift

end AffineGroup.Product

end TauCeti
