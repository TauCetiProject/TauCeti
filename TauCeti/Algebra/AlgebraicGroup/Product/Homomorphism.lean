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

A homomorphism out of a product `G₁ × G₂` of affine groups is determined by its restrictions to the
two factors, whose images commute. Conversely, two homomorphisms `G₁ → G` and `G₂ → G` whose images
commute are the restrictions of a homomorphism `G₁ × G₂ → G`. In coordinates the restrictions are
the composites with the counit projections `H₁ ⊗ H₂ → H₁` and `H₁ ⊗ H₂ → H₂`. If one restriction is
trivial, the homomorphism factors through the projection to the other factor.

## Main results

* `TauCeti.AffineGroup.Product.mapDomain_projectLeft_mul_projectRight`: a homomorphism out of a
  product is the product of its restrictions to the factors.
* `TauCeti.AffineGroup.Product.commute_mapDomain_projectLeft_projectRight`: the images of the two
  factors commute.
* `TauCeti.AffineGroup.Product.includeRight_comp_projectRight_comp_eq` and
  `TauCeti.AffineGroup.Product.includeLeft_comp_projectLeft_comp_eq`: a homomorphism that is
  trivial on one factor factors through the projection to the other.
* `TauCeti.AffineGroup.Product.exists_toConv_toAlgHom_eq_mul`: the product of two homomorphisms
  whose images commute is a homomorphism.
* `TauCeti.AffineGroup.Product.existsUnique_projectLeft_comp_eq_and_projectRight_comp_eq`:
  two homomorphisms whose images commute are the restrictions of a unique homomorphism out of the
  product.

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

section OfCommute

variable {R H₁ H₂ Q : Type*} [CommSemiring R]
variable [CommSemiring H₁] [CommSemiring H₂] [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂]
variable [Semiring Q] [_root_.Bialgebra R Q]

/-- The point given by the trivial homomorphism is trivial. -/
private theorem toConv_unitBialgHom_comp_counitBialgHom {K : Type*} [CommSemiring K]
    [_root_.Bialgebra R K] :
    toConv ((_root_.Bialgebra.unitBialgHom R K).comp
      (_root_.Bialgebra.counitBialgHom R Q)).toAlgHom = 1 := by
  rw [← BialgHom.id_comp ((_root_.Bialgebra.unitBialgHom R K).comp _),
    ← BialgHom.mapDomain_toConv_toAlgHom, BialgHom.mapDomain_unitBialgHom_comp_counitBialgHom]

/-- **The product of two homomorphisms with commuting images is a homomorphism.** Here `f` and `g`
present homomorphisms from an affine monoid `Spec K` to `Spec Q`, and it is enough that `f y₂` and
`g y₁` commute for the universal pair of points `(y₁, y₂)` of `Spec K`. -/
theorem exists_toConv_toAlgHom_eq_mul {K : Type*} [CommSemiring K] [_root_.Bialgebra R K]
    {f g : Q →ₐc[R] K}
    (h : Commute
      (AlgHom.mapValue (Algebra.TensorProduct.includeRight : K →ₐ[R] K ⊗[R] K) (toConv f.toAlgHom))
      (AlgHom.mapValue (Algebra.TensorProduct.includeLeft : K →ₐ[R] K ⊗[R] K)
        (toConv g.toAlgHom))) :
    ∃ φ : Q →ₐc[R] K, toConv φ.toAlgHom = toConv f.toAlgHom * toConv g.toAlgHom := by
  -- `BialgHom.ofAlgHom` does not change the underlying function.
  refine ⟨BialgHom.ofAlgHom (toConv f.toAlgHom * toConv g.toAlgHom).ofConv
    (toConv_injective ?_) (toConv_injective ?_), by ext x; rfl⟩
  · rw [← AlgHom.mapValue_apply, map_mul, BialgHom.mapValue_counitAlgHom,
      BialgHom.mapValue_counitAlgHom, one_mul]
    -- The unit of the convolution product on `Q →ₐ[R] R` is the counit.
    rfl
  · rw [AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
      Algebra.TensorProduct.map_comp_includeRight, ← AlgHom.mapValue_apply,
      ← AlgHom.mapValue_apply, ← AlgHom.mapValue_apply]
    simp only [map_mul, BialgHom.mapValue_comulAlgHom]
    exact h.symm.mul_mul_mul_comm _ _

/-- **Two homomorphisms `f : G₁ → G` and `g : G₂ → G` with commuting images are the restrictions of
a unique homomorphism `G₁ × G₂ → G`**, namely `(y₁, y₂) ↦ f y₁ * g y₂`. It is enough that the
universal points of `G₁` and `G₂`, with values in the coordinate ring of the product, have commuting
images. The converse is `TauCeti.AffineGroup.Product.commute_mapDomain_projectLeft_projectRight`. -/
theorem existsUnique_projectLeft_comp_eq_and_projectRight_comp_eq {f : Q →ₐc[R] H₁}
    {g : Q →ₐc[R] H₂}
    (h : Commute
      (BialgHom.mapDomain f (toConv (includeLeft (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom))
      (BialgHom.mapDomain g (toConv (includeRight (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom))) :
    ∃! φ : Q →ₐc[R] H₁ ⊗[R] H₂, projectLeft.comp φ = f ∧ projectRight.comp φ = g := by
  rw [BialgHom.mapDomain_toConv_toAlgHom, BialgHom.mapDomain_toConv_toAlgHom] at h
  -- Move the commuting points to the two different copies of the product.
  have hcomm := h.map (AlgHom.mapValue (H := Q) (Algebra.TensorProduct.lift
    (Algebra.TensorProduct.includeRight.comp (Algebra.TensorProduct.includeLeft) :
      H₁ →ₐ[R] (H₁ ⊗[R] H₂) ⊗[R] (H₁ ⊗[R] H₂))
    (Algebra.TensorProduct.includeLeft.comp (Algebra.TensorProduct.includeRight) :
      H₂ →ₐ[R] (H₁ ⊗[R] H₂) ⊗[R] (H₁ ⊗[R] H₂)) fun _ _ ↦ .all _ _))
  obtain ⟨φ, hφ⟩ := exists_toConv_toAlgHom_eq_mul (K := H₁ ⊗[R] H₂)
    (f := (includeLeft (R := R) (H₁ := H₁) (H₂ := H₂)).comp f)
    (g := (includeRight (R := R) (H₁ := H₁) (H₂ := H₂)).comp g) (by
      convert hcomm using 1 <;>
      · ext x
        simp [Algebra.TensorProduct.one_def])
  have hl := congrArg (AlgHom.mapValue (projectLeft (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom) hφ
  have hr := congrArg (AlgHom.mapValue (projectRight (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom) hφ
  simp only [map_mul, AlgHom.mapValue_apply, ← BialgHom.comp_toAlgHom] at hl hr
  rw [← BialgHom.comp_assoc, ← BialgHom.comp_assoc, projectLeft_comp_includeLeft,
    projectLeft_comp_includeRight, BialgHom.unitBialgHom_comp_counitBialgHom_comp,
    toConv_unitBialgHom_comp_counitBialgHom, mul_one] at hl
  rw [← BialgHom.comp_assoc, ← BialgHom.comp_assoc, projectRight_comp_includeLeft,
    projectRight_comp_includeRight, BialgHom.unitBialgHom_comp_counitBialgHom_comp,
    toConv_unitBialgHom_comp_counitBialgHom, one_mul] at hr
  refine ⟨φ, ⟨BialgHom.coe_toAlgHom_injective (toConv_injective hl),
    BialgHom.coe_toAlgHom_injective (toConv_injective hr)⟩, fun φ' hφ' ↦ ?_⟩
  have h' := mapDomain_projectLeft_mul_projectRight φ' (toConv (AlgHom.id R (H₁ ⊗[R] H₂)))
  rw [hφ'.1, hφ'.2] at h'
  refine BialgHom.coe_toAlgHom_injective (toConv_injective ?_)
  simpa [BialgHom.mapDomain_apply, hφ] using h'.symm

end OfCommute

end AffineGroup.Product

end TauCeti
