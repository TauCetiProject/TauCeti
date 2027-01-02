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
* `commute_mapDomain_includeLeft_includeRight_of_isCentralPoint_left` and
  `commute_mapDomain_includeLeft_includeRight_of_isCentralPoint_right`, both in the namespace
  `TauCeti.AffineGroup.Product`: a homomorphism with central image commutes with every
  other homomorphism, so the two give a homomorphism out of the product by
  `TauCeti.AffineGroup.Product.existsUnique_projectLeft_comp_eq_and_projectRight_comp_eq`.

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
  refine HopfAlgebra.isCentralPoint_of_commute_mapDomain hφ ?_
  rw [← BialgHom.mapDomain_toConv]
  exact (commute_mapDomain_projectLeft_projectRight φ _ _).symm

section Lift

variable {R H₁ H₂ Q : Type*} [CommRing R] [CommRing H₁] [CommRing H₂] [Ring Q]
variable [_root_.Bialgebra R H₁] [_root_.Bialgebra R H₂] [_root_.Bialgebra R Q]

/-- A homomorphism `G₁ → G` with central image commutes with each homomorphism `G₂ → G`, in the form
required by `existsUnique_projectLeft_comp_eq_and_projectRight_comp_eq`. -/
theorem commute_mapDomain_includeLeft_includeRight_of_isCentralPoint_left {f₁ : Q →ₐc[R] H₁}
    (h : HopfAlgebra.IsCentralPoint (toConv f₁.toAlgHom)) (f₂ : Q →ₐc[R] H₂) :
    Commute
      (BialgHom.mapDomain f₁ (toConv (includeLeft (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom))
      (BialgHom.mapDomain f₂ (toConv (includeRight (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom)) := by
  rw [BialgHom.mapDomain_toConv f₁]
  exact h.commute_mapValue _ _

/-- A homomorphism `G₂ → G` with central image commutes with each homomorphism `G₁ → G`, in the form
required by `existsUnique_projectLeft_comp_eq_and_projectRight_comp_eq`. -/
theorem commute_mapDomain_includeLeft_includeRight_of_isCentralPoint_right (f₁ : Q →ₐc[R] H₁)
    {f₂ : Q →ₐc[R] H₂} (h : HopfAlgebra.IsCentralPoint (toConv f₂.toAlgHom)) :
    Commute
      (BialgHom.mapDomain f₁ (toConv (includeLeft (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom))
      (BialgHom.mapDomain f₂ (toConv (includeRight (R := R) (H₁ := H₁) (H₂ := H₂)).toAlgHom)) := by
  rw [BialgHom.mapDomain_toConv f₂]
  exact (h.commute_mapValue _ _).symm

end Lift

end AffineGroup.Product

end TauCeti
