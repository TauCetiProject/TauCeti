/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Product
import TauCeti.Algebra.AlgebraicGroup.Product.Homomorphism

/-!
# Central points of a product of affine groups

A point of a product `G₁ × G₂` of affine groups is central exactly when both of its components are.
If the restriction to `G₁` of a homomorphism out of `G₁ × G₂` is schematically dominant, then the
homomorphism maps `G₂` into the center.

## Main results

* `TauCeti.HopfAlgebra.isCentralPoint_tensorProduct_iff`: a point of a product is central exactly
  when both components are.
* `TauCeti.AffineGroup.Product.isCentralPoint_projectRight_of_injective`: if the restriction
  to the left factor is schematically dominant, the right factor maps into the center.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 1 and 5.
-/

public section

open TensorProduct WithConv

namespace TauCeti

open _root_.TauCeti.Bialgebra.TensorProduct

namespace HopfAlgebra

open AffineGroup.Product

/-- A point of a product group is central exactly when both of its components are. -/
theorem isCentralPoint_tensorProduct_iff {R H K A : Type*} [CommRing R] [Ring H] [Ring K]
    [_root_.Bialgebra R H] [_root_.Bialgebra R K] [CommRing A] [Algebra R A]
    {g : WithConv (H ⊗[R] K →ₐ[R] A)} :
    IsCentralPoint g ↔ IsCentralPoint (BialgHom.mapDomain includeLeft g) ∧
      IsCentralPoint (BialgHom.mapDomain includeRight g) := by
  constructor
  · intro hg
    rw [isCentralPoint_def, isCentralPoint_def]
    refine ⟨fun B _ _ φ h ↦ ?_, fun B _ _ φ h ↦ ?_⟩
    · have hc := (hg.commute_mapValue φ (pointsMulEquiv.symm (h, 1))).map
        (pointsMulEquiv (R := R) (H₁ := H) (H₂ := K) (A := B))
      rw [pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, pointsMulEquiv_apply] at hc
      exact (Prod.commute_iff.mp hc).1
    · have hc := (hg.commute_mapValue φ (pointsMulEquiv.symm (1, h))).map
        (pointsMulEquiv (R := R) (H₁ := H) (H₂ := K) (A := B))
      rw [pointsMulEquiv_mapValue, MulEquiv.apply_symm_apply, pointsMulEquiv_apply] at hc
      exact (Prod.commute_iff.mp hc).2
  · rintro ⟨hl, hr⟩
    rw [isCentralPoint_def]
    intro B _ _ φ h
    refine Commute.of_map (pointsMulEquiv (R := R) (H₁ := H) (H₂ := K) (A := B)).injective ?_
    rw [pointsMulEquiv_mapValue, pointsMulEquiv_apply g]
    exact Prod.commute_iff.mpr ⟨hl.commute_mapValue φ _, hr.commute_mapValue φ _⟩

end HopfAlgebra

namespace AffineGroup.Product

/-- If the restriction of a homomorphism out of a product to the left factor is injective on
coordinate algebras, that is, schematically dominant, then the homomorphism maps the right factor
into the center. For affine groups over a field the hypothesis says that the left factor maps onto
the target. -/
theorem isCentralPoint_projectRight_of_injective {k H₁ H₂ Q : Type*} [CommRing k]
    [CommRing H₁] [CommRing H₂] [_root_.Bialgebra k H₁] [_root_.Bialgebra k H₂]
    [Module.Flat k H₂]
    [CommRing Q] [_root_.Bialgebra k Q] (φ : Q →ₐc[k] H₁ ⊗[k] H₂)
    (hφ : Function.Injective (projectLeft.comp φ)) :
    HopfAlgebra.IsCentralPoint
      (toConv ((projectRight.comp φ : Q →ₐc[k] H₂) : Q →ₐ[k] H₂)) := by
  rw [HopfAlgebra.isCentralPoint_iff_commute_includeRight]
  let ψ : H₂ ⊗[k] Q →ₐ[k] H₂ ⊗[k] H₁ :=
    Algebra.TensorProduct.map (AlgHom.id k H₂) ((projectLeft.comp φ : Q →ₐc[k] H₁) : Q →ₐ[k] H₁)
  have hψ : Function.Injective ψ := by
    rw [← AlgHom.coe_toLinearMap, Algebra.TensorProduct.toLinearMap_map, AlgHom.toLinearMap_id,
      TensorProduct.AlgebraTensorModule.map_eq, ← LinearMap.lTensor_def]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hφ
  refine Commute.of_map (AlgHom.mapValue_injective hψ) ?_
  convert (commute_mapDomain_projectLeft_projectRight φ
    (toConv (Algebra.TensorProduct.includeRight (R := k) (A := H₂) (B := H₁)))
    (toConv (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := H₂) (B := H₁)))).symm using 1
  · ext x
    simp [ψ, BialgHom.mapDomain_apply, AlgHom.mapValue_apply]
  · ext x
    simp [ψ, BialgHom.mapDomain_apply, AlgHom.mapValue_apply]

end AffineGroup.Product

end TauCeti
