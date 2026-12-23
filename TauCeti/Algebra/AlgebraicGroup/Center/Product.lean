/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Center.RepresentableQuotient
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Injective
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order
import TauCeti.RingTheory.Flat.TensorProduct

/-!
# The center quotient of a product

The scheme-theoretic center of a product of affine groups is the product of the centers. Hence the
quotient of `G₁ × G₂` by its center is the product of the center quotients of `G₁` and `G₂`,
compatibly with the quotient maps and the two projections. No smoothness is assumed.

## Main declarations

* `TauCeti.HopfAlgebra.isCentralPoint_tensorProduct_iff`: a point of a product is central exactly
  when both components are.
* `TauCeti.FiniteTypeCommHopfAlgCat.kernelHopfIdeal_map_centerQuotientι`: the kernel of the product
  of the two center-quotient maps is the center of the product.
* `TauCeti.FiniteTypeCommHopfAlgCat.centerQuotientTensorProductIso`: the center quotient of a
  product is the product of the center quotients.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 1 and 5.
-/

public section

open TensorProduct WithConv CategoryTheory

namespace TauCeti

namespace HopfAlgebra

open AffineGroup.Product _root_.TauCeti.Bialgebra.TensorProduct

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

namespace FiniteTypeCommHopfAlgCat

open AffineGroup.Product _root_.TauCeti.Bialgebra.TensorProduct

universe u

variable {k : Type u} [Field k] (H K : FiniteTypeCommHopfAlgCat.{u, u} k)

/-- The coordinate map of the product of the two center-quotient projections. -/
private noncomputable abbrev centerQuotientTensorMap :
    (tensorProduct H.centerQuotient K.centerQuotient).obj ⟶ (tensorProduct H K).obj :=
  _root_.CommHopfAlgCat.ofHom
    (_root_.Bialgebra.TensorProduct.map H.centerQuotientι.hom K.centerQuotientι.hom)

/-- The kernel of the product of the two center-quotient projections is the center of the
product. -/
theorem kernelHopfIdeal_map_centerQuotientι :
    CommHopfAlgCat.kernelHopfIdeal (_root_.CommHopfAlgCat.ofHom
      (_root_.Bialgebra.TensorProduct.map H.centerQuotientι.hom K.centerQuotientι.hom)) =
      CommHopfAlgCat.centerDefiningIdeal (tensorProduct H K).obj := by
  have key (L : FiniteTypeCommHopfAlgCat.{u, u} k) (A : CommAlgCat.{u} k)
      (g : WithConv (L.obj →ₐ[k] A)) :
      BialgHom.mapDomain L.centerQuotientι.hom g = 1 ↔ HopfAlgebra.IsCentralPoint g := by
    rw [BialgHom.mapDomain_apply]
    refine (CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff L.centerQuotientι A g).trans ?_
    rw [L.kernelHopfIdeal_centerQuotientι_eq]
    exact CommHopfAlgCat.mem_centerPointsSubgroup_iff ..
  refine HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq fun A ↦ Subgroup.ext fun g ↦ ?_
  refine (CommHopfAlgCat.mapPointsFunctor_app_eq_one_iff
    (centerQuotientTensorMap H K) A g).symm.trans
      (Iff.trans ?_ (CommHopfAlgCat.mem_centerPointsSubgroup_iff ..).symm)
  rw [← BialgHom.mapDomain_apply, HopfAlgebra.isCentralPoint_tensorProduct_iff, ← key, ← key,
    ← map_eq_one_iff _ (AffineGroup.Product.pointsMulEquiv (R := k) (H₁ := H.centerQuotient.obj)
      (H₂ := K.centerQuotient.obj) (A := A)).injective,
    AffineGroup.Product.pointsMulEquiv_apply, Prod.mk_eq_one]
  simp only [← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, centerQuotientTensorMap,
    ConcreteCategory.hom_ofHom, map_comp_includeLeft, map_comp_includeRight]

/-- The product of the two center-quotient projections is faithfully flat. -/
theorem faithfullyFlat_map_centerQuotientι :
    (_root_.Bialgebra.TensorProduct.map
      H.centerQuotientι.hom K.centerQuotientι.hom).toAlgHom.toRingHom.FaithfullyFlat := by
  have h := Algebra.TensorProduct.map_injective_of_flat_flat H.centerQuotientι.hom.toAlgHom
    K.centerQuotientι.hom.toAlgHom H.faithfullyFlat_centerQuotientι.injective
    K.faithfullyFlat_centerQuotientι.injective
  rw [← _root_.Bialgebra.TensorProduct.map_toAlgHom, BialgHom.coe_toAlgHom] at h
  exact (centerQuotientTensorMap H K).faithfullyFlat_of_injective h

/-- **The center quotient of a product** is the product of the center quotients. -/
noncomputable def centerQuotientTensorProductIso :
    (tensorProduct H.centerQuotient K.centerQuotient).obj ≅
      (tensorProduct H K).centerQuotient.obj :=
  letI := isIso_liftCenterQuotient_of_faithfullyFlat (centerQuotientTensorMap H K)
    (faithfullyFlat_map_centerQuotientι H K) (kernelHopfIdeal_map_centerQuotientι H K)
  asIso (liftCenterQuotient (centerQuotientTensorMap H K)
    (kernelHopfIdeal_map_centerQuotientι H K).le)

/-- Under `centerQuotientTensorProductIso` the center-quotient projection of a product is the
product of the center-quotient projections. -/
@[reassoc (attr := simp)]
theorem centerQuotientTensorProductIso_hom_comp_centerQuotientι :
    (centerQuotientTensorProductIso H K).hom ≫ (tensorProduct H K).centerQuotientι =
      _root_.CommHopfAlgCat.ofHom
        (_root_.Bialgebra.TensorProduct.map H.centerQuotientι.hom K.centerQuotientι.hom) := by
  simp [centerQuotientTensorProductIso]

/-- The inverse comparison carries the product of the center-quotient projections to the
center-quotient projection of the product. -/
@[reassoc (attr := simp)]
theorem centerQuotientTensorProductIso_inv_comp_map :
    (centerQuotientTensorProductIso H K).inv ≫ _root_.CommHopfAlgCat.ofHom
        (_root_.Bialgebra.TensorProduct.map H.centerQuotientι.hom K.centerQuotientι.hom) =
      (tensorProduct H K).centerQuotientι := by
  rw [Iso.inv_comp_eq, centerQuotientTensorProductIso_hom_comp_centerQuotientι]

/-- The center-quotient projection of a product, followed by the projection to the left factor of
the quotient, is the projection to the left factor followed by its center-quotient projection. -/
@[reassoc]
theorem includeLeft_comp_centerQuotientTensorProductIso_hom_comp_centerQuotientι :
    _root_.CommHopfAlgCat.includeLeft H.centerQuotient.obj K.centerQuotient.obj ≫
        (centerQuotientTensorProductIso H K).hom ≫ (tensorProduct H K).centerQuotientι =
      H.centerQuotientι ≫ _root_.CommHopfAlgCat.includeLeft H.obj K.obj := by
  rw [centerQuotientTensorProductIso_hom_comp_centerQuotientι]
  exact _root_.CommHopfAlgCat.hom_ext (map_comp_includeLeft _ _)

/-- The center-quotient projection of a product, followed by the projection to the right factor of
the quotient, is the projection to the right factor followed by its center-quotient projection. -/
@[reassoc]
theorem includeRight_comp_centerQuotientTensorProductIso_hom_comp_centerQuotientι :
    _root_.CommHopfAlgCat.includeRight H.centerQuotient.obj K.centerQuotient.obj ≫
        (centerQuotientTensorProductIso H K).hom ≫ (tensorProduct H K).centerQuotientι =
      K.centerQuotientι ≫ _root_.CommHopfAlgCat.includeRight H.obj K.obj := by
  rw [centerQuotientTensorProductIso_hom_comp_centerQuotientι]
  exact _root_.CommHopfAlgCat.hom_ext (map_comp_includeRight _ _)

end FiniteTypeCommHopfAlgCat

end TauCeti
