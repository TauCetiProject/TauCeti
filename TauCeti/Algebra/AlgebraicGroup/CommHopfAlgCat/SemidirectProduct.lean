/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
public import TauCeti.CategoryTheory.Monoidal.SemidirectProduct.Basic

/-!
# Coordinate Hopf algebras of semidirect products

An internal action between the group objects represented by commutative Hopf algebras equips the
product of their underlying affine schemes with a semidirect-product group law. This file carries
that group object back across Mathlib's commutative-Hopf-algebra/cogroup equivalence, records the
coordinate morphisms representing the two canonical factor inclusions, and computes them on
algebra-valued points.

## Main declarations

* `TauCeti.GrpObj.Action.coordinateHopfAlgebra`: the coordinate Hopf algebra of an internal
  semidirect product.
* `TauCeti.GrpObj.Action.coordinateAlgEquiv`: its underlying tensor-product coordinate algebra.
* `TauCeti.GrpObj.Action.coordinateInl` and `coordinateInr`: the coordinate morphisms representing
  the two factor inclusions.
* `TauCeti.GrpObj.Action.ofConv_pointMulEquiv_symm`: the point with given components.
* `TauCeti.GrpObj.Action.pointMulEquiv_mapDomain_coordinateInl` and
  `pointMulEquiv_mapDomain_coordinateInr`: their formulas under the semidirect-product point
  equivalence.
* `TauCeti.GrpObj.Action.ofConv_mapDomain_coordinateInl_mul_mapDomain_coordinateInr`: the product
  of a point of the normal factor and a point of the acting factor, as an algebra map.
* `TauCeti.GrpObj.Action.mapDomain_coordinateInr_mul_mapDomain_coordinateInl`: the conjugation
  relation between points of the two factors.

## See also

* `Mathlib.Algebra.Category.CommHopfAlgCat`: the equivalence
  `commHopfAlgCatEquivCogrpCommAlgCat`.
* `TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda`: the group-object Yoneda equivalence.
-/

public section

open CategoryTheory Opposite WithConv
open scoped CategoryTheory.MonObj TensorProduct

namespace TauCeti.GrpObj.Action

universe u

noncomputable section

variable {k : Type u} [CommRing k]
variable {H K : _root_.CommHopfAlgCat.{u} k}

/-- The coordinate Hopf algebra of an internal semidirect product. -/
noncomputable abbrev coordinateHopfAlgebra
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    _root_.CommHopfAlgCat.{u} k :=
  (commHopfAlgCatEquivCogrpCommAlgCat k).inverse.obj (op A.semidirectProduct)

/-- The underlying coordinate algebra of a semidirect product is the tensor product of the
coordinate algebras of its factors. -/
noncomputable def coordinateAlgEquiv
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    A.coordinateHopfAlgebra ≃ₐ[k] H ⊗[k] K :=
  AlgEquiv.refl

/-- The coordinate algebra of a semidirect product is by definition the tensor product of the
coordinate algebras of its factors, and `coordinateAlgEquiv` is the identity map. -/
theorem coordinateAlgEquiv_apply
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    (x : A.coordinateHopfAlgebra) : A.coordinateAlgEquiv x = x :=
  (rfl)

/-- The coordinate algebra of a semidirect product is finite type when both factors are. -/
noncomputable instance coordinateHopfAlgebra_finiteType
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    [Algebra.FiniteType k H] [Algebra.FiniteType k K] :
    Algebra.FiniteType k A.coordinateHopfAlgebra :=
  Algebra.FiniteType.equiv
    (FiniteTypeCommHopfAlgCat.tensorProduct_finiteType (R := k) H K) A.coordinateAlgEquiv.symm

/-- The coordinate morphism representing inclusion of the normal factor in a semidirect
product. -/
noncomputable def coordinateInl
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    A.coordinateHopfAlgebra ⟶ H :=
  (commHopfAlgCatEquivCogrpCommAlgCat k).inverse.map (op A.inl)

/-- The coordinate morphism representing inclusion of the acting factor in a semidirect
product. -/
noncomputable def coordinateInr
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    A.coordinateHopfAlgebra ⟶ K :=
  (commHopfAlgCatEquivCogrpCommAlgCat k).inverse.map (op A.inr)

/-- The represented group-object morphism associated to `coordinateInl` is the canonical
inclusion of the normal factor. -/
@[simp]
theorem grpObjMap_coordinateInl
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    letI := A.semidirectProductGrpObj
    CommHopfAlgCat.Hom.grpObjMap A.coordinateInl = A.inl.hom.hom := by
  let _ := A.semidirectProductGrpObj
  apply Quiver.Hom.unop_inj
  rw [CommHopfAlgCat.Hom.grpObjMap_unop]
  rfl

/-- The represented group-object morphism associated to `coordinateInr` is the canonical
inclusion of the acting factor. -/
@[simp]
theorem grpObjMap_coordinateInr
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    letI := A.semidirectProductGrpObj
    CommHopfAlgCat.Hom.grpObjMap A.coordinateInr = A.inr.hom.hom := by
  let _ := A.semidirectProductGrpObj
  apply Quiver.Hom.unop_inj
  rw [CommHopfAlgCat.Hom.grpObjMap_unop]
  rfl

private theorem grpObjPointsMulEquiv_symm_mapDomain {B C : _root_.CommHopfAlgCat.{u} k}
    (f : B ⟶ C) (L : CommAlgCat.{u} k) (g : HopfAlgebra.points (R := k) (H := C) L) :
    (CommHopfAlgCat.grpObjPointsMulEquiv B (op L)).symm (BialgHom.mapDomain f.hom g) =
      (CommHopfAlgCat.grpObjPointsMulEquiv C (op L)).symm g ≫
        CommHopfAlgCat.Hom.grpObjMap f := by
  have hnat := CommHopfAlgCat.grpObjPointsMulEquiv_comp_grpObjMap f
    (op L) ((CommHopfAlgCat.grpObjPointsMulEquiv C (op L)).symm g)
  apply (CommHopfAlgCat.grpObjPointsMulEquiv B (op L)).injective
  simpa only [CommHopfAlgCat.Hom.mapPointsFunctor_app_apply, BialgHom.mapDomain_apply,
    MulEquiv.apply_symm_apply] using hnat.symm

/-- The point of a semidirect product with components `x.left` and `x.right` is their product on
the tensor-product coordinate algebra. -/
theorem ofConv_pointMulEquiv_symm
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    (L : CommAlgCat.{u} k)
    (x : (op L ⟶ CommHopfAlgCat.grpObj H) ⋊[A.toMulAutHom (op L)]
      (op L ⟶ CommHopfAlgCat.grpObj K)) :
    letI := A.semidirectProductGrpObj
    (((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm.trans
        (A.pointMulEquiv (op L))).symm x).ofConv =
      (Algebra.TensorProduct.lift x.left.unop.hom x.right.unop.hom fun _ _ ↦ .all _ _).comp
        A.coordinateAlgEquiv.toAlgHom := by
  let _ := A.semidirectProductGrpObj
  have h := congrArg (fun f : op L ⟶ CommHopfAlgCat.grpObj A.coordinateHopfAlgebra ↦
    (CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L) f).ofConv)
    (A.pointMulEquiv_symm_apply x)
  -- The composite equivalence and `coordinateAlgEquiv`, which is the identity of the tensor
  -- product, both unfold across the hidden carrier of `A.semidirectProduct`.
  refine h.trans ?_
  rw [CommHopfAlgCat.grpObjPointsMulEquiv_apply]
  exact CommAlgCat.lift_unop_hom x.left x.right

/-- Under the point equivalence for a semidirect product, precomposition with `coordinateInl`
is the ordinary inclusion of the normal factor. -/
theorem pointMulEquiv_mapDomain_coordinateInl
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    (L : CommAlgCat.{u} k) (g : HopfAlgebra.points (R := k) (H := H) L) :
    letI := A.semidirectProductGrpObj
    ((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm.trans
        (A.pointMulEquiv (op L))) (BialgHom.mapDomain A.coordinateInl.hom g) =
      SemidirectProduct.inl
        ((CommHopfAlgCat.grpObjPointsMulEquiv H (op L)).symm g) := by
  let _ := A.semidirectProductGrpObj
  -- Expose application of the composite equivalence; its intermediate object is definitionally
  -- the carrier of `A.semidirectProduct`, whose group-object implementation is intentionally
  -- hidden by the categorical semidirect-product API.
  change (A.pointMulEquiv (op L))
    ((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm
      (BialgHom.mapDomain A.coordinateInl.hom g)) = _
  have hcat :
      (CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm
          (BialgHom.mapDomain A.coordinateInl.hom g) =
        (CommHopfAlgCat.grpObjPointsMulEquiv H (op L)).symm g ≫ A.inl.hom.hom := by
    rw [grpObjPointsMulEquiv_symm_mapDomain]
    rw [A.grpObjMap_coordinateInl]
  rw [hcat, A.pointMulEquiv_comp_inl]

/-- Under the point equivalence for a semidirect product, precomposition with `coordinateInr`
is the ordinary inclusion of the acting factor. -/
theorem pointMulEquiv_mapDomain_coordinateInr
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    (L : CommAlgCat.{u} k) (g : HopfAlgebra.points (R := k) (H := K) L) :
    letI := A.semidirectProductGrpObj
    ((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm.trans
        (A.pointMulEquiv (op L))) (BialgHom.mapDomain A.coordinateInr.hom g) =
      SemidirectProduct.inr
        ((CommHopfAlgCat.grpObjPointsMulEquiv K (op L)).symm g) := by
  let _ := A.semidirectProductGrpObj
  -- As above, expose application of the composite across the hidden group-object carrier.
  change (A.pointMulEquiv (op L))
    ((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm
      (BialgHom.mapDomain A.coordinateInr.hom g)) = _
  have hcat :
      (CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm
          (BialgHom.mapDomain A.coordinateInr.hom g) =
        (CommHopfAlgCat.grpObjPointsMulEquiv K (op L)).symm g ≫ A.inr.hom.hom := by
    rw [grpObjPointsMulEquiv_symm_mapDomain]
    rw [A.grpObjMap_coordinateInr]
  rw [hcat, A.pointMulEquiv_comp_inr]

/-- **The point `n * g` of a semidirect product.** The product of a point `n` of the normal factor
and a point `g` of the acting factor has these two components: as an algebra map on the coordinate
algebra `H ⊗[k] K`, it is `n ⊗ g`. -/
theorem ofConv_mapDomain_coordinateInl_mul_mapDomain_coordinateInr
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    (L : CommAlgCat.{u} k) (n : HopfAlgebra.points (R := k) (H := H) L)
    (g : HopfAlgebra.points (R := k) (H := K) L) :
    (BialgHom.mapDomain A.coordinateInl.hom n * BialgHom.mapDomain A.coordinateInr.hom g).ofConv =
      (Algebra.TensorProduct.lift n.ofConv g.ofConv fun _ _ ↦ .all _ _).comp
        A.coordinateAlgEquiv.toAlgHom := by
  let _ := A.semidirectProductGrpObj
  have h : BialgHom.mapDomain A.coordinateInl.hom n * BialgHom.mapDomain A.coordinateInr.hom g =
      CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)
        (CartesianMonoidalCategory.lift ((CommHopfAlgCat.grpObjPointsMulEquiv H (op L)).symm n)
          ((CommHopfAlgCat.grpObjPointsMulEquiv K (op L)).symm g)) := by
    rw [← MulEquiv.symm_apply_eq, ← A.pointMulEquiv_symm_apply ⟨_, _⟩, MulEquiv.eq_symm_apply]
    have h := map_mul
      ((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm.trans
        (A.pointMulEquiv (op L)))
      (BialgHom.mapDomain A.coordinateInl.hom n) (BialgHom.mapDomain A.coordinateInr.hom g)
    rw [A.pointMulEquiv_mapDomain_coordinateInl, A.pointMulEquiv_mapDomain_coordinateInr] at h
    exact h.trans (SemidirectProduct.mk_eq_inl_mul_inr _ _).symm
  rw [h, CommHopfAlgCat.grpObjPointsMulEquiv_apply, ofConv_toConv]
  ext x
  rw [AlgHom.comp_apply, AlgEquiv.toAlgHom_apply, A.coordinateAlgEquiv_apply,
    CommAlgCat.lift_unop_hom, CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply,
    CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply, opEquiv_symm_apply, opEquiv_symm_apply]
  simp only [Quiver.Hom.unop_op, CommAlgCat.hom_ofHom]

/-- **The conjugation relation `g * n = act g n * g`** in a semidirect product, for a point `n` of
the normal factor and a point `g` of the acting factor. -/
theorem mapDomain_coordinateInr_mul_mapDomain_coordinateInl
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    (L : CommAlgCat.{u} k) (n : HopfAlgebra.points (R := k) (H := H) L)
    (g : HopfAlgebra.points (R := k) (H := K) L) :
    BialgHom.mapDomain A.coordinateInr.hom g * BialgHom.mapDomain A.coordinateInl.hom n =
      BialgHom.mapDomain A.coordinateInl.hom
        (CommHopfAlgCat.grpObjPointsMulEquiv H (op L)
          (A.act ((CommHopfAlgCat.grpObjPointsMulEquiv K (op L)).symm g)
            ((CommHopfAlgCat.grpObjPointsMulEquiv H (op L)).symm n))) *
        BialgHom.mapDomain A.coordinateInr.hom g := by
  let _ := A.semidirectProductGrpObj
  apply ((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm.trans
    (A.pointMulEquiv (op L))).injective
  rw [map_mul, map_mul, A.pointMulEquiv_mapDomain_coordinateInl,
    A.pointMulEquiv_mapDomain_coordinateInl, A.pointMulEquiv_mapDomain_coordinateInr,
    MulEquiv.symm_apply_apply]
  ext <;> simp

end

end TauCeti.GrpObj.Action
