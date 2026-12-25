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
* `TauCeti.GrpObj.Action.coordinateRightHom`: the coordinate morphism representing the projection
  to the acting factor.
* `TauCeti.GrpObj.Action.map_coordinateInl_coordinateInr_comul`: the two factor inclusions and the
  comultiplication give the tensor decomposition of the coordinate algebra.
* `TauCeti.GrpObj.Action.ofConv_pointMulEquiv_symm`: the point with given components.
* `TauCeti.GrpObj.Action.pointMulEquiv_mapDomain_coordinateInl` and
  `pointMulEquiv_mapDomain_coordinateInr`: their formulas under the semidirect-product point
  equivalence.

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

/-- The coordinate morphism representing the projection of a semidirect product to the acting
factor. -/
noncomputable def coordinateRightHom
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    K ⟶ A.coordinateHopfAlgebra :=
  (commHopfAlgCatEquivCogrpCommAlgCat k).inverse.map (op A.rightHom)

/-- The represented group-object morphism associated to `coordinateRightHom` is the canonical
projection to the acting factor. -/
@[simp]
theorem grpObjMap_coordinateRightHom
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    letI := A.semidirectProductGrpObj
    CommHopfAlgCat.Hom.grpObjMap A.coordinateRightHom = A.rightHom.hom.hom := by
  let _ := A.semidirectProductGrpObj
  apply Quiver.Hom.unop_inj
  rw [CommHopfAlgCat.Hom.grpObjMap_unop]
  -- The equivalence with cogroup objects keeps the underlying algebra morphism by definition.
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

private theorem points_trans_pointMulEquiv_apply
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    (L : CommAlgCat.{u} k) (g : HopfAlgebra.points (R := k) (H := A.coordinateHopfAlgebra) L) :
    letI := A.semidirectProductGrpObj
    ((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm.trans
        (A.pointMulEquiv (op L))) g =
      A.pointMulEquiv (op L)
        ((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm g) :=
  -- The intermediate carrier of the composite is that of the semidirect product by definition only.
  rfl

/-- Under the point equivalence for a semidirect product, precomposition with
`coordinateRightHom` is the projection to the acting factor. -/
theorem rightHom_pointMulEquiv
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    (L : CommAlgCat.{u} k) (g : HopfAlgebra.points (R := k) (H := A.coordinateHopfAlgebra) L) :
    letI := A.semidirectProductGrpObj
    SemidirectProduct.rightHom
        (((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm.trans
          (A.pointMulEquiv (op L))) g) =
      (CommHopfAlgCat.grpObjPointsMulEquiv K (op L)).symm
        (BialgHom.mapDomain A.coordinateRightHom.hom g) := by
  let _ := A.semidirectProductGrpObj
  rw [points_trans_pointMulEquiv_apply, grpObjPointsMulEquiv_symm_mapDomain,
    A.grpObjMap_coordinateRightHom, A.comp_rightHom]

/-- On coordinate algebras, the projection to the acting factor is the inclusion of the right tensor
factor. This is not a `simp` lemma, because it would hide `coordinateRightHom` from the lemmas on
its composites with `coordinateInl` and `coordinateInr`. -/
theorem coordinateRightHom_apply
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) (x : K) :
    A.coordinateRightHom.hom x = A.coordinateAlgEquiv.symm (1 ⊗ₜ x) := by
  let _ := A.semidirectProductGrpObj
  have h := A.grpObjMap_coordinateRightHom
  rw [A.rightHom_hom_hom] at h
  have h' := congrArg (fun f ↦ f.unop.hom x) h
  rw [CommHopfAlgCat.Hom.grpObjMap_unop, CommAlgCat.snd_unop_hom] at h'
  -- By definition, `coordinateAlgEquiv` is the identity on elements.
  exact h'

-- Not a `simp` lemma: `simp` rewrites the carrier of `coordinateHopfAlgebra` to a tensor product.
/-- The inclusion of the acting factor followed by the projection is the identity, on coordinate
algebras. -/
theorem coordinateInr_coordinateRightHom
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) (x : K) :
    A.coordinateInr.hom (A.coordinateRightHom.hom x) = x := by
  let _ := A.semidirectProductGrpObj
  have h : A.inr.hom.hom ≫ A.rightHom.hom.hom = 𝟙 _ := by
    rw [A.rightHom_hom_hom]
    exact A.inr_hom_snd
  rw [← A.grpObjMap_coordinateInr, ← A.grpObjMap_coordinateRightHom] at h
  have h' := congrArg (fun f ↦ f.unop.hom x) h
  rw [unop_comp, CommHopfAlgCat.Hom.grpObjMap_unop, CommHopfAlgCat.Hom.grpObjMap_unop] at h'
  -- Composites and identities of commutative algebras are by definition those of functions.
  exact h'

-- Not a `simp` lemma: `simp` rewrites the carrier of `coordinateHopfAlgebra` to a tensor product.
/-- The inclusion of the normal factor followed by the projection is trivial, on coordinate
algebras. -/
theorem coordinateInl_coordinateRightHom
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) (x : K) :
    A.coordinateInl.hom (A.coordinateRightHom.hom x) =
      algebraMap k H (Coalgebra.counit x) := by
  let _ := A.semidirectProductGrpObj
  have h : A.inl.hom.hom ≫ A.rightHom.hom.hom = 1 := by
    rw [A.rightHom_hom_hom]
    exact A.inl_hom_snd
  rw [← A.grpObjMap_coordinateInl, ← A.grpObjMap_coordinateRightHom] at h
  have h' := congrArg (fun f ↦ f.unop.hom x) h
  rw [unop_comp, CommHopfAlgCat.Hom.grpObjMap_unop, CommHopfAlgCat.Hom.grpObjMap_unop] at h'
  -- The unit of the group of morphisms is by definition the counit followed by the unit map.
  exact h'

/-- The point of the semidirect product given by `coordinateAlgEquiv` has the inclusion of the left
tensor factor as its component in the normal factor. -/
private theorem symm_coordinateAlgEquiv_comp_fst
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    (CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra
        (op (CommAlgCat.of k (H ⊗[k] K)))).symm (toConv A.coordinateAlgEquiv.toAlgHom) ≫
          CartesianMonoidalCategory.fst (CommHopfAlgCat.grpObj H) (CommHopfAlgCat.grpObj K) =
      (CommHopfAlgCat.grpObjPointsMulEquiv H (op (CommAlgCat.of k (H ⊗[k] K)))).symm
        (toConv Algebra.TensorProduct.includeLeft) := by
  rw [CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply,
    CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply]
  -- By definition, `coordinateAlgEquiv` is the identity on elements, and the projection is the
  -- opposite of the inclusion of the tensor factor (`CommAlgCat.fst_unop_hom`).
  rfl

/-- The point of the semidirect product given by `coordinateAlgEquiv` has the inclusion of the right
tensor factor as its component in the acting factor. -/
private theorem symm_coordinateAlgEquiv_comp_snd
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    (CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra
        (op (CommAlgCat.of k (H ⊗[k] K)))).symm (toConv A.coordinateAlgEquiv.toAlgHom) ≫
          CartesianMonoidalCategory.snd (CommHopfAlgCat.grpObj H) (CommHopfAlgCat.grpObj K) =
      (CommHopfAlgCat.grpObjPointsMulEquiv K (op (CommAlgCat.of k (H ⊗[k] K)))).symm
        (toConv Algebra.TensorProduct.includeRight) := by
  rw [CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply,
    CommHopfAlgCat.grpObjPointsMulEquiv_symm_apply]
  -- By definition, `coordinateAlgEquiv` is the identity on elements, and the projection is the
  -- opposite of the inclusion of the tensor factor (`CommAlgCat.snd_unop_hom`).
  rfl

/-- Comultiplying and then restricting the two factors to the two factor subgroups gives the tensor
decomposition of the coordinate algebra: every point `(n, g)` is the product of `(n, 1)` and
`(1, g)`. -/
theorem map_coordinateInl_coordinateInr_comul
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    (c : A.coordinateHopfAlgebra) :
    Algebra.TensorProduct.map (A.coordinateInl.hom : A.coordinateHopfAlgebra →ₐ[k] H)
      (A.coordinateInr.hom : A.coordinateHopfAlgebra →ₐ[k] K)
      (Bialgebra.comulAlgHom k _ c) = A.coordinateAlgEquiv c := by
  let _ := A.semidirectProductGrpObj
  let L : CommAlgCat.{u} k := CommAlgCat.of k (H ⊗[k] K)
  have hl := A.pointMulEquiv_mapDomain_coordinateInl L
    (toConv (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] K))
  have hr := A.pointMulEquiv_mapDomain_coordinateInr L
    (toConv (Algebra.TensorProduct.includeRight : K →ₐ[k] H ⊗[k] K))
  have hmul : toConv ((Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] K).comp
        (A.coordinateInl.hom : A.coordinateHopfAlgebra →ₐ[k] H)) *
      toConv ((Algebra.TensorProduct.includeRight : K →ₐ[k] H ⊗[k] K).comp
        (A.coordinateInr.hom : A.coordinateHopfAlgebra →ₐ[k] K)) =
      (toConv A.coordinateAlgEquiv.toAlgHom :
        HopfAlgebra.points (R := k) (H := A.coordinateHopfAlgebra) L) := by
    apply ((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm.trans
        (A.pointMulEquiv (op L))).injective
    rw [map_mul]
    rw [BialgHom.mapDomain_apply] at hl hr
    refine (congrArg₂ (· * ·) hl hr).trans ?_
    rw [← SemidirectProduct.mk_eq_inl_mul_inr]
    apply SemidirectProduct.ext
    · rw [points_trans_pointMulEquiv_apply, pointMulEquiv_left, symm_coordinateAlgEquiv_comp_fst]
    · rw [points_trans_pointMulEquiv_apply, pointMulEquiv_right, symm_coordinateAlgEquiv_comp_snd]
  have h := congrArg (fun g => g.ofConv c) hmul
  simp only [AlgHom.convMul_apply] at h
  rw [Bialgebra.comulAlgHom_apply]
  refine Eq.trans ?_ h
  exact DFunLike.congr_fun (Algebra.TensorProduct.ext' fun a b ↦ by
    rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
      AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply,
      Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      one_mul]) _

/-- On coordinate algebras, the inclusion of the normal factor is evaluation of the right tensor
factor at the identity. -/
theorem coordinateInl_apply
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    (c : A.coordinateHopfAlgebra) :
    A.coordinateInl.hom c = Algebra.TensorProduct.rid k k H
      (Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k K)
        (A.coordinateAlgEquiv c)) := by
  have hcounit (t : A.coordinateHopfAlgebra ⊗[k] A.coordinateHopfAlgebra) :
      Algebra.TensorProduct.map (AlgHom.id k H) (Bialgebra.counitAlgHom k K)
        (Algebra.TensorProduct.map (A.coordinateInl.hom : A.coordinateHopfAlgebra →ₐ[k] H)
          (A.coordinateInr.hom : A.coordinateHopfAlgebra →ₐ[k] K) t) =
      (A.coordinateInl.hom : A.coordinateHopfAlgebra →ₐ[k] H).toLinearMap.rTensor k
        (Coalgebra.counit.lTensor A.coordinateHopfAlgebra t) := by
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, LinearMap.lTensor_tmul,
        LinearMap.rTensor_tmul, AlgHom.id_apply, Bialgebra.counitAlgHom_apply]
      exact congrArg _ (CoalgHomClass.counit_comp_apply A.coordinateInr.hom b)
  rw [← A.map_coordinateInl_coordinateInr_comul, hcounit, Bialgebra.comulAlgHom_apply,
    Coalgebra.lTensor_counit_comul, LinearMap.rTensor_tmul, Algebra.TensorProduct.rid_tmul,
    one_smul]
  -- What remains is the coercion of the bialgebra morphism to a linear map.
  rfl

/-- On coordinate algebras, the inclusion of the normal factor is surjective: it is a closed
immersion. -/
theorem coordinateInl_surjective
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    Function.Surjective A.coordinateInl.hom := fun h ↦
  ⟨A.coordinateAlgEquiv.symm (h ⊗ₜ 1), by
    rw [coordinateInl_apply, AlgEquiv.apply_symm_apply, Algebra.TensorProduct.map_tmul, map_one,
      Algebra.TensorProduct.rid_tmul, one_smul, AlgHom.id_apply]⟩

/-- On coordinate algebras, the projection to the acting factor is injective. -/
theorem coordinateRightHom_injective
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    Function.Injective A.coordinateRightHom.hom :=
  Function.LeftInverse.injective A.coordinateInr_coordinateRightHom

end

end TauCeti.GrpObj.Action
