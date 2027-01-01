/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Product
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Group.Prod

/-!
# Homomorphisms out of a product of affine groups

A homomorphism out of a product `G₁ × G₂` of affine groups is determined by its restrictions to
the two factors, whose images commute. In coordinates the restrictions are the composites with the
counit projections `H₁ ⊗ H₂ → H₁` and `H₁ ⊗ H₂ → H₂`. If one restriction is trivial, the
homomorphism factors through the projection to the other factor. Conversely, two homomorphisms
`G₁ → G` and `G₂ → G` whose images commute are the restrictions of a unique homomorphism
`G₁ × G₂ → G`, their product.

## Main definitions

* `TauCeti.AffineGroup.Product.liftOfCommute`: the homomorphism out of a product given by two
  commuting homomorphisms out of the factors.

## Main results

* `TauCeti.AffineGroup.Product.mapDomain_projectLeft_mul_projectRight`: a homomorphism out of a
  product is the product of its restrictions to the factors.
* `TauCeti.AffineGroup.Product.commute_mapDomain_projectLeft_projectRight`: the images of the two
  factors commute.
* `TauCeti.AffineGroup.Product.includeRight_comp_projectRight_comp_eq` and
  `TauCeti.AffineGroup.Product.includeLeft_comp_projectLeft_comp_eq`: a homomorphism that is
  trivial on one factor factors through the projection to the other.
* `TauCeti.AffineGroup.Product.bialgHom_ext`: a homomorphism out of a product is determined by its
  restrictions to the factors.
* `TauCeti.AffineGroup.Product.projectLeft_comp_liftOfCommute`,
  `TauCeti.AffineGroup.Product.projectRight_comp_liftOfCommute` and
  `TauCeti.AffineGroup.Product.mapDomain_liftOfCommute`: the restrictions of `liftOfCommute` to the
  factors, and its values on points.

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

/-- A homomorphism out of a product is determined by its restrictions to the two factors. -/
theorem bialgHom_ext {φ ψ : Q →ₐc[R] H₁ ⊗[R] H₂} (hl : projectLeft.comp φ = projectLeft.comp ψ)
    (hr : projectRight.comp φ = projectRight.comp ψ) : φ = ψ := by
  have h := mapDomain_projectLeft_mul_projectRight φ (toConv (AlgHom.id R (H₁ ⊗[R] H₂)))
  rw [hl, hr, mapDomain_projectLeft_mul_projectRight] at h
  ext x
  simpa [BialgHom.mapDomain_apply] using congr(($h).ofConv x).symm

/-- A homomorphism out of a product that is trivial on the left factor factors through the
projection to the right factor. -/
theorem includeRight_comp_projectRight_comp_eq (φ : Q →ₐc[R] H₁ ⊗[R] H₂)
    (hφ : projectLeft.comp φ = (_root_.Bialgebra.unitBialgHom R H₁).comp
      (_root_.Bialgebra.counitBialgHom R Q)) :
    includeRight.comp (projectRight.comp φ) = φ :=
  bialgHom_ext (by rw [← BialgHom.comp_assoc, projectLeft_comp_includeRight, hφ,
    BialgHom.unitBialgHom_comp_counitBialgHom_comp])
    (by rw [← BialgHom.comp_assoc, projectRight_comp_includeRight, BialgHom.id_comp])

/-- A homomorphism out of a product that is trivial on the right factor factors through the
projection to the left factor. -/
theorem includeLeft_comp_projectLeft_comp_eq (φ : Q →ₐc[R] H₁ ⊗[R] H₂)
    (hφ : projectRight.comp φ = (_root_.Bialgebra.unitBialgHom R H₂).comp
      (_root_.Bialgebra.counitBialgHom R Q)) :
    includeLeft.comp (projectLeft.comp φ) = φ :=
  bialgHom_ext (by rw [← BialgHom.comp_assoc, projectLeft_comp_includeLeft, BialgHom.id_comp])
    (by rw [← BialgHom.comp_assoc, projectRight_comp_includeLeft, hφ,
      BialgHom.unitBialgHom_comp_counitBialgHom_comp])

end Factorization

section Lift

variable {R H₁ H₂ A Q : Type*} [CommSemiring R]
variable [CommSemiring H₁] [CommSemiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂]
variable [Semiring Q] [_root_.Bialgebra R Q] [CommSemiring A] [Algebra R A]

/-- If `f₁ y₁` and `f₂ y₂` commute for the universal point `(y₁, y₂)` of `G₁ × G₂`, then the images
of `f₁` and `f₂` commute over every algebra. -/
theorem commute_mapDomain_of_commute {f₁ : Q →ₐc[R] H₁} {f₂ : Q →ₐc[R] H₂}
    (h : Commute (toConv (includeLeft (H₂ := H₂).comp f₁).toAlgHom)
      (toConv (includeRight (H₁ := H₁).comp f₂).toAlgHom))
    (y : WithConv (H₁ →ₐ[R] A)) (z : WithConv (H₂ →ₐ[R] A)) :
    Commute (BialgHom.mapDomain f₁ y) (BialgHom.mapDomain f₂ z) := by
  convert h.map (AlgHom.mapValue (Algebra.TensorProduct.productMap y.ofConv z.ofConv)) using 1 <;>
  · ext x
    simp [AlgHom.mapValue_apply]

/-- If `f₁ : G₁ → G` and `f₂ : G₂ → G` commute, then so do their composites with homomorphisms
`K₁ → G₁` and `K₂ → G₂`. -/
theorem commute_includeLeft_includeRight_comp {K₁ K₂ : Type*} [CommSemiring K₁] [CommSemiring K₂]
    [_root_.Bialgebra R K₁] [_root_.Bialgebra R K₂] {f₁ : Q →ₐc[R] H₁} {f₂ : Q →ₐc[R] H₂}
    (h : Commute (toConv (includeLeft (H₂ := H₂).comp f₁).toAlgHom)
      (toConv (includeRight (H₁ := H₁).comp f₂).toAlgHom))
    (g₁ : H₁ →ₐc[R] K₁) (g₂ : H₂ →ₐc[R] K₂) :
    Commute (toConv (includeLeft (H₂ := K₂).comp (g₁.comp f₁)).toAlgHom)
      (toConv (includeRight (H₁ := K₁).comp (g₂.comp f₂)).toAlgHom) := by
  have h' := commute_mapDomain_of_commute h (toConv (includeLeft (H₂ := K₂).comp g₁).toAlgHom)
    (toConv (includeRight (H₁ := K₁).comp g₂).toAlgHom)
  rwa [BialgHom.mapDomain_toConv_toAlgHom, BialgHom.mapDomain_toConv_toAlgHom, BialgHom.comp_assoc,
    BialgHom.comp_assoc] at h'

/-- The product of two commuting homomorphisms is multiplicative at the universal pair of points. -/
private theorem mapValue_comulAlgHom_mul {f₁ : Q →ₐc[R] H₁} {f₂ : Q →ₐc[R] H₂}
    (h : Commute (toConv (includeLeft (H₂ := H₂).comp f₁).toAlgHom)
      (toConv (includeRight (H₁ := H₁).comp f₂).toAlgHom)) :
    let p := toConv (includeLeft (H₂ := H₂).comp f₁).toAlgHom *
      toConv (includeRight (H₁ := H₁).comp f₂).toAlgHom
    AlgHom.mapValue (_root_.Bialgebra.comulAlgHom R (H₁ ⊗[R] H₂)) p =
      AlgHom.mapValue Algebra.TensorProduct.includeLeft p *
        AlgHom.mapValue Algebra.TensorProduct.includeRight p := by
  -- The value of `f₂` at the first point of the pair commutes with that of `f₁` at the second.
  have hc : Commute
      (AlgHom.mapValue (Algebra.TensorProduct.includeLeft (R := R) (S := R)
        (A := H₁ ⊗[R] H₂) (B := H₁ ⊗[R] H₂)) (toConv (includeRight.comp f₂).toAlgHom))
      (AlgHom.mapValue (Algebra.TensorProduct.includeRight (R := R)
        (A := H₁ ⊗[R] H₂) (B := H₁ ⊗[R] H₂)) (toConv (includeLeft.comp f₁).toAlgHom)) := by
    simpa only [← BialgHom.mapDomain_toConv, BialgHom.mapDomain_comp, MonoidHom.comp_apply] using
      (commute_mapDomain_of_commute h _ _).symm
  simp only [map_mul, BialgHom.mapValue_comulAlgHom]
  exact Commute.mul_mul_mul_comm (S := WithConv (Q →ₐ[R] _)) hc.symm _ _

/-- **Two commuting homomorphisms give a homomorphism out of the product.** If the images of
`f₁ : G₁ → G` and `f₂ : G₂ → G` commute, then `(y₁, y₂) ↦ f₁ y₁ * f₂ y₂` is a homomorphism
`G₁ × G₂ → G`. It is enough that `f₁ y₁` and `f₂ y₂` commute for the universal point `(y₁, y₂)` of
`G₁ × G₂`. -/
noncomputable def liftOfCommute (f₁ : Q →ₐc[R] H₁) (f₂ : Q →ₐc[R] H₂)
    (h : Commute (toConv (includeLeft (H₂ := H₂).comp f₁).toAlgHom)
      (toConv (includeRight (H₁ := H₁).comp f₂).toAlgHom)) : Q →ₐc[R] H₁ ⊗[R] H₂ :=
  .ofAlgHom (toConv (includeLeft.comp f₁).toAlgHom * toConv (includeRight.comp f₂).toAlgHom).ofConv
    (toConv_injective <| by
      rw [← AlgHom.mapValue_apply, map_mul, BialgHom.mapValue_counitAlgHom,
        BialgHom.mapValue_counitAlgHom, one_mul]
      ext x
      simp [AlgHom.convOne_apply])
    (toConv_injective <| by
      rw [AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
        Algebra.TensorProduct.map_comp_includeRight]
      simpa only [AlgHom.mapValue_apply] using (mapValue_comulAlgHom_mul h).symm)

/-- As a point of `G` with values in `H₁ ⊗ H₂`, the homomorphism `liftOfCommute f₁ f₂` is the
product of `f₁` and `f₂`. -/
theorem toConv_toAlgHom_liftOfCommute {f₁ : Q →ₐc[R] H₁} {f₂ : Q →ₐc[R] H₂} (h) :
    toConv (liftOfCommute f₁ f₂ h).toAlgHom =
      toConv (includeLeft.comp f₁).toAlgHom * toConv (includeRight.comp f₂).toAlgHom :=
  ofConv_injective <| AlgHom.ext fun _ ↦ by
    rw [ofConv_toConv, liftOfCommute, BialgHom.coe_toAlgHom, BialgHom.ofAlgHom_apply]

/-- On points, `liftOfCommute f₁ f₂` is `(y₁, y₂) ↦ f₁ y₁ * f₂ y₂`. -/
theorem mapDomain_liftOfCommute {f₁ : Q →ₐc[R] H₁} {f₂ : Q →ₐc[R] H₂} (h)
    (y : WithConv ((H₁ ⊗[R] H₂) →ₐ[R] A)) :
    BialgHom.mapDomain (liftOfCommute f₁ f₂ h) y =
      BialgHom.mapDomain f₁ (BialgHom.mapDomain includeLeft y) *
        BialgHom.mapDomain f₂ (BialgHom.mapDomain includeRight y) := by
  rw [← toConv_ofConv y, BialgHom.mapDomain_toConv, toConv_toAlgHom_liftOfCommute, map_mul]
  simp only [← BialgHom.mapDomain_toConv, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- The restriction of `liftOfCommute f₁ f₂` to the first factor is `f₁`. -/
@[simp]
theorem projectLeft_comp_liftOfCommute {f₁ : Q →ₐc[R] H₁} {f₂ : Q →ₐc[R] H₂} (h) :
    projectLeft.comp (liftOfCommute f₁ f₂ h) = f₁ := by
  have h₁ : BialgHom.mapDomain (includeLeft (H₂ := H₂))
      (toConv (projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom) =
      toConv (BialgHom.id R H₁).toAlgHom := by
    rw [BialgHom.mapDomain_toConv_toAlgHom, projectLeft_comp_includeLeft]
  have h₂ : BialgHom.mapDomain (includeRight (H₁ := H₁) (H₂ := H₂))
      (toConv (projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom) = 1 := by
    ext; simp [AlgHom.convOne_apply, Algebra.algebraMap_eq_smul_one]
  have key := mapDomain_liftOfCommute h
    (toConv (projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom)
  rw [h₁, h₂, map_one, mul_one, BialgHom.mapDomain_toConv_toAlgHom,
    BialgHom.mapDomain_toConv_toAlgHom, BialgHom.id_comp] at key
  exact BialgHom.coe_toAlgHom_injective (toConv_injective key)

/-- The restriction of `liftOfCommute f₁ f₂` to the second factor is `f₂`. -/
@[simp]
theorem projectRight_comp_liftOfCommute {f₁ : Q →ₐc[R] H₁} {f₂ : Q →ₐc[R] H₂} (h) :
    projectRight.comp (liftOfCommute f₁ f₂ h) = f₂ := by
  have h₁ : BialgHom.mapDomain (includeLeft (H₁ := H₁) (H₂ := H₂))
      (toConv (projectRight (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom) = 1 := by
    ext; simp [AlgHom.convOne_apply, Algebra.algebraMap_eq_smul_one]
  have h₂ : BialgHom.mapDomain (includeRight (H₁ := H₁))
      (toConv (projectRight (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom) =
      toConv (BialgHom.id R H₂).toAlgHom := by
    rw [BialgHom.mapDomain_toConv_toAlgHom, projectRight_comp_includeRight]
  have key := mapDomain_liftOfCommute h
    (toConv (projectRight (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom)
  rw [h₁, h₂, map_one, one_mul, BialgHom.mapDomain_toConv_toAlgHom,
    BialgHom.mapDomain_toConv_toAlgHom, BialgHom.id_comp] at key
  exact BialgHom.coe_toAlgHom_injective (toConv_injective key)

end Lift

end AffineGroup.Product

end TauCeti
