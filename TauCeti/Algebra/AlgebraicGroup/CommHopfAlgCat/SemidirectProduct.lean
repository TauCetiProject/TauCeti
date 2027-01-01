/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
public import TauCeti.Algebra.AlgebraicGroup.FiniteType.Product
public import TauCeti.CategoryTheory.Monoidal.SemidirectProduct.Basic
import TauCeti.Algebra.Bialgebra.FaithfullyFlat
import TauCeti.RingTheory.RingHom.FaithfullyFlat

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
* `TauCeti.GrpObj.Action.coordinateInl_apply` and `coordinateInr_apply`: the two factor inclusions
  on the tensor product; `coordinateInl_surjective` and `coordinateInr_surjective`: they are closed
  immersions.
* `TauCeti.GrpObj.Action.coordinateRightHom_comp_coordinateInr`: the inclusion of the acting factor
  is a section of the projection.
* `TauCeti.GrpObj.Action.faithfullyFlat_coordinateRightHom`: the projection to the acting factor is
  faithfully flat if the normal factor is flat over the base.
* `TauCeti.GrpObj.Action.map_coordinateInl_coordinateInr_comul`: the two factor inclusions and the
  comultiplication give the tensor decomposition of the coordinate algebra.
* `TauCeti.GrpObj.Action.ofConv_pointMulEquiv_symm`: the point with given components.
* `TauCeti.GrpObj.Action.pointMulEquiv_mapDomain_coordinateInl` and
  `pointMulEquiv_mapDomain_coordinateInr`: their formulas under the semidirect-product point
  equivalence.
* `TauCeti.GrpObj.Action.coordinateRightHom_comp_coordinateInr_comp`: a homomorphism that is trivial
  on the normal factor factors through the projection to the acting factor.
* `TauCeti.GrpObj.Action.coordinateMap`: the coordinate morphism of the homomorphism induced by
  equivariant homomorphisms of the factors; on tensor products it is the tensor product of their
  coordinate maps (`TauCeti.GrpObj.Action.coordinateAlgEquiv_coordinateMap`), and on points it acts
  componentwise (`TauCeti.GrpObj.Action.pointMulEquiv_mapDomain_coordinateMap`). It is functorial
  (`TauCeti.GrpObj.Action.coordinateMap_id`,
  `TauCeti.GrpObj.Action.coordinateMap_comp_coordinateMap`) and compatible with the factor
  inclusions (`TauCeti.GrpObj.Action.coordinateMap_comp_coordinateInl`,
  `TauCeti.GrpObj.Action.coordinateMap_comp_coordinateInr`) and with the projections to the acting
  factors (`TauCeti.GrpObj.Action.coordinateRightHom_comp_coordinateMap`).

## See also

* `Mathlib.Algebra.Category.CommHopfAlgCat`: the equivalence
  `commHopfAlgCatEquivCogrpCommAlgCat`.
* `TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda`: the group-object Yoneda equivalence.
-/

public section

open CategoryTheory MonoidalCategory Opposite WithConv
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

/-- The coordinate algebra of a semidirect product is flat when both factors are. -/
instance coordinateHopfAlgebra_flat
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    [Module.Flat k H] [Module.Flat k K] : Module.Flat k A.coordinateHopfAlgebra :=
  .of_linearEquiv A.coordinateAlgEquiv.toLinearEquiv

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

-- The lemma fires before the subterms of its left-hand side are simplified: `simp` would otherwise
-- first rewrite the carrier of `coordinateHopfAlgebra` to a tensor product.
/-- The inclusion of the acting factor followed by the projection is the identity, on coordinate
algebras. -/
@[simp↓]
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

-- The lemma fires before the subterms of its left-hand side are simplified: `simp` would otherwise
-- first rewrite the carrier of `coordinateHopfAlgebra` to a tensor product.
/-- The inclusion of the normal factor followed by the projection is trivial, on coordinate
algebras. -/
@[simp↓]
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

/-- On coordinate Hopf algebras, the projection to the acting factor followed by the inclusion of
that factor is the identity. -/
@[reassoc (attr := simp)]
theorem coordinateRightHom_comp_coordinateInr
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    A.coordinateRightHom ≫ A.coordinateInr = 𝟙 K := by
  ext x
  exact A.coordinateInr_coordinateRightHom x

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

/-- A homomorphism from a semidirect product to an affine monoid scheme `Spec B` that is trivial on
the normal factor factors through the projection to the acting factor: it is the projection followed
by its restriction to the acting factor. -/
theorem coordinateRightHom_comp_coordinateInr_comp
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    {B : Type*} [Semiring B] [Bialgebra k B] {φ : B →ₐc[k] A.coordinateHopfAlgebra}
    (hφ : A.coordinateInl.hom.comp φ =
      (Bialgebra.unitBialgHom k H).comp (Bialgebra.counitBialgHom k B)) :
    A.coordinateRightHom.hom.comp (A.coordinateInr.hom.comp φ) = φ := by
  have key (t : B ⊗[k] B) :
      Algebra.TensorProduct.map (A.coordinateInl.hom : A.coordinateHopfAlgebra →ₐ[k] H)
        (A.coordinateInr.hom : A.coordinateHopfAlgebra →ₐ[k] K)
        (TensorProduct.map (φ : B →ₗ[k] A.coordinateHopfAlgebra)
          (φ : B →ₗ[k] A.coordinateHopfAlgebra) t) =
      1 ⊗ₜ A.coordinateInr.hom (φ (TensorProduct.lid k B (Coalgebra.counit.rTensor B t))) := by
    induction t with
    | add s t hs ht => simp only [map_add, TensorProduct.tmul_add, hs, ht]
    | tmul a b =>
      have ha : A.coordinateInl.hom (φ a) = Coalgebra.counit (R := k) a • 1 := by
        simpa [Algebra.algebraMap_eq_smul_one] using DFunLike.congr_fun hφ a
      simp [ha, TensorProduct.smul_tmul]
  ext b
  apply A.coordinateAlgEquiv.injective
  rw [BialgHom.comp_apply, BialgHom.comp_apply, coordinateRightHom_apply,
    AlgEquiv.apply_symm_apply, ← A.map_coordinateInl_coordinateInr_comul,
    Bialgebra.comulAlgHom_apply, ← CoalgHomClass.map_comp_comul_apply]
  rw [key, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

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

/-- On coordinate algebras, the inclusion of the acting factor is evaluation of the left tensor
factor at the identity. -/
theorem coordinateInr_apply
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H))
    (c : A.coordinateHopfAlgebra) :
    A.coordinateInr.hom c = Algebra.TensorProduct.lid k K
      (Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k K)
        (A.coordinateAlgEquiv c)) := by
  have hcounit (t : A.coordinateHopfAlgebra ⊗[k] A.coordinateHopfAlgebra) :
      Algebra.TensorProduct.map (Bialgebra.counitAlgHom k H) (AlgHom.id k K)
        (Algebra.TensorProduct.map (A.coordinateInl.hom : A.coordinateHopfAlgebra →ₐ[k] H)
          (A.coordinateInr.hom : A.coordinateHopfAlgebra →ₐ[k] K) t) =
      (A.coordinateInr.hom : A.coordinateHopfAlgebra →ₐ[k] K).toLinearMap.lTensor k
        (Coalgebra.counit.rTensor A.coordinateHopfAlgebra t) := by
    induction t with
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul, LinearMap.rTensor_tmul,
        LinearMap.lTensor_tmul, AlgHom.id_apply, Bialgebra.counitAlgHom_apply]
      exact congrArg (· ⊗ₜ[k] _) (CoalgHomClass.counit_comp_apply A.coordinateInl.hom a)
  rw [← A.map_coordinateInl_coordinateInr_comul, hcounit, Bialgebra.comulAlgHom_apply,
    Coalgebra.rTensor_counit_comul, LinearMap.lTensor_tmul, Algebra.TensorProduct.lid_tmul,
    one_smul]
  -- What remains is the coercion of the bialgebra morphism to a linear map.
  rfl

/-- On coordinate algebras, the inclusion of the acting factor is surjective: it is a closed
immersion. -/
theorem coordinateInr_surjective
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    Function.Surjective A.coordinateInr.hom :=
  Function.LeftInverse.surjective A.coordinateInr_coordinateRightHom

/-- On coordinate algebras, the projection to the acting factor is injective. -/
theorem coordinateRightHom_injective
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) :
    Function.Injective A.coordinateRightHom.hom :=
  Function.LeftInverse.injective A.coordinateInr_coordinateRightHom

/-- The projection `N ⋊ Q → Q` is faithfully flat if the normal factor `N` is flat over the base: it
is the projection of a product of schemes, and the coordinate ring of `N` is faithfully flat. -/
theorem faithfullyFlat_coordinateRightHom
    (A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)) [Module.Flat k H] :
    A.coordinateRightHom.hom.toAlgHom.toRingHom.FaithfullyFlat := by
  have hH : (Algebra.ofId k H : k →+* H).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr (Bialgebra.faithfullyFlat_of_flat (R := k) (H := H))
  have hK : (AlgHom.id k K : K →+* K).FaithfullyFlat := .of_bijective Function.bijective_id
  -- The projection is the base change `k ⊗ K → H ⊗ K` of `k → H`, up to isomorphism.
  have h : A.coordinateRightHom.hom.toAlgHom.toRingHom =
      (A.coordinateAlgEquiv.symm.toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.map (Algebra.ofId k H) (AlgHom.id k K) :
          k ⊗[k] K →+* H ⊗[k] K)).comp
        (Algebra.TensorProduct.lid k K).symm.toRingEquiv.toRingHom :=
    RingHom.ext fun x ↦ by simpa using A.coordinateRightHom_apply x
  rw [h]
  exact .comp (.of_bijective (Algebra.TensorProduct.lid k K).symm.bijective)
    (.comp (.tensorProductMap hH hK) (.of_bijective A.coordinateAlgEquiv.symm.bijective))

section Map

variable {H' K' : _root_.CommHopfAlgCat.{u} k}
  {A : GrpObj.Action (CommHopfAlgCat.grpObj K) (CommHopfAlgCat.grpObj H)}
  {A' : GrpObj.Action (CommHopfAlgCat.grpObj K') (CommHopfAlgCat.grpObj H')}
  {e : K ⟶ K'} {f : H ⟶ H'}

/-- The coordinate morphism of the homomorphism of semidirect products induced by homomorphisms of
the factors that intertwine the actions. The coordinate morphisms `e : K ⟶ K'` and `f : H ⟶ H'`
represent homomorphisms from the affine groups of `K'` and `H'` to those of `K` and `H`. -/
noncomputable def coordinateMap
    (h : A'.hom ≫ CommHopfAlgCat.Hom.grpObjMap f =
      (CommHopfAlgCat.Hom.grpObjMap e ⊗ₘ CommHopfAlgCat.Hom.grpObjMap f) ≫ A.hom) :
    A.coordinateHopfAlgebra ⟶ A'.coordinateHopfAlgebra :=
  (commHopfAlgCatEquivCogrpCommAlgCat k).inverse.map (map h).op

/-- The represented group-object morphism associated to `coordinateMap` is the induced homomorphism
of semidirect products. -/
@[simp]
theorem grpObjMap_coordinateMap
    (h : A'.hom ≫ CommHopfAlgCat.Hom.grpObjMap f =
      (CommHopfAlgCat.Hom.grpObjMap e ⊗ₘ CommHopfAlgCat.Hom.grpObjMap f) ≫ A.hom) :
    letI := A.semidirectProductGrpObj
    letI := A'.semidirectProductGrpObj
    CommHopfAlgCat.Hom.grpObjMap (coordinateMap h) = (map h).hom.hom := by
  let _ := A.semidirectProductGrpObj
  let _ := A'.semidirectProductGrpObj
  apply Quiver.Hom.unop_inj
  rw [CommHopfAlgCat.Hom.grpObjMap_unop]
  -- `coordinateMap h` is the value on `map h` of the inverse functor of
  -- `commHopfAlgCatEquivCogrpCommAlgCat`, which rebundles the same algebra homomorphism.
  -- Mathlib has no lemma for the algebra homomorphism underlying `inverse.map`, so the functor is
  -- unfolded.
  rfl

-- The lemma fires before the subterms of its left-hand side are simplified: `simp` would otherwise
-- first unfold `coordinateHopfAlgebra` to a tensor product in the type of `coordinateAlgEquiv`.
/-- On the tensor products underlying the coordinate algebras, `coordinateMap` is `f ⊗ e`. -/
@[simp↓]
theorem coordinateAlgEquiv_coordinateMap
    (h : A'.hom ≫ CommHopfAlgCat.Hom.grpObjMap f =
      (CommHopfAlgCat.Hom.grpObjMap e ⊗ₘ CommHopfAlgCat.Hom.grpObjMap f) ≫ A.hom)
    (x : A.coordinateHopfAlgebra) :
    A'.coordinateAlgEquiv ((coordinateMap h).hom x) =
      Algebra.TensorProduct.map (f.hom : H →ₐ[k] H') (e.hom : K →ₐ[k] K')
        (A.coordinateAlgEquiv x) := by
  have hx := congrArg (fun φ ↦ φ.unop.hom x) (grpObjMap_coordinateMap h)
  rw [map_hom_hom, CommHopfAlgCat.Hom.grpObjMap_unop, unop_tensorHom,
    CommHopfAlgCat.Hom.grpObjMap_unop, CommHopfAlgCat.Hom.grpObjMap_unop,
    CommAlgCat.tensorHom_hom] at hx
  -- `coordinateAlgEquiv` is by definition the identity: the coordinate algebra of `A` is the tensor
  -- product object of `CommAlgCat`, whose carrier is `H ⊗[k] K`. The two sides of the goal are
  -- those of `hx` up to these identifications of types, which no rewrite can perform.
  exact hx

/-- Under the point equivalences for semidirect products, precomposition with `coordinateMap` is
composition with the homomorphism represented by `f` on the normal component and with that
represented by `e` on the acting component. -/
theorem pointMulEquiv_mapDomain_coordinateMap
    (h : A'.hom ≫ CommHopfAlgCat.Hom.grpObjMap f =
      (CommHopfAlgCat.Hom.grpObjMap e ⊗ₘ CommHopfAlgCat.Hom.grpObjMap f) ≫ A.hom)
    (L : CommAlgCat.{u} k) (g : HopfAlgebra.points (R := k) (H := A'.coordinateHopfAlgebra) L) :
    letI := A.semidirectProductGrpObj
    letI := A'.semidirectProductGrpObj
    letI x := ((CommHopfAlgCat.grpObjPointsMulEquiv A'.coordinateHopfAlgebra (op L)).symm.trans
      (A'.pointMulEquiv (op L))) g
    ((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm.trans
        (A.pointMulEquiv (op L))) (BialgHom.mapDomain (coordinateMap h).hom g) =
      ⟨x.left ≫ CommHopfAlgCat.Hom.grpObjMap f, x.right ≫ CommHopfAlgCat.Hom.grpObjMap e⟩ := by
  let _ := A.semidirectProductGrpObj
  let _ := A'.semidirectProductGrpObj
  have hcat :
      (CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm
          (BialgHom.mapDomain (coordinateMap h).hom g) =
        (CommHopfAlgCat.grpObjPointsMulEquiv A'.coordinateHopfAlgebra (op L)).symm g ≫
          (map h).hom.hom := by
    rw [grpObjPointsMulEquiv_symm_mapDomain, grpObjMap_coordinateMap]
  -- As above, expose application of the composite across the hidden group-object carrier. The
  -- composite for `A'` on the right-hand side is exposed in the same way by the last step.
  change (A.pointMulEquiv (op L))
    ((CommHopfAlgCat.grpObjPointsMulEquiv A.coordinateHopfAlgebra (op L)).symm
      (BialgHom.mapDomain (coordinateMap h).hom g)) = _
  rw [hcat]
  exact pointMulEquiv_comp_map h _

/-- The coordinate morphism induced by the identities of the factors is the identity. -/
@[simp]
theorem coordinateMap_id
    (h : A.hom ≫ CommHopfAlgCat.Hom.grpObjMap (𝟙 H) =
      (CommHopfAlgCat.Hom.grpObjMap (𝟙 K) ⊗ₘ CommHopfAlgCat.Hom.grpObjMap (𝟙 H)) ≫ A.hom) :
    coordinateMap h = 𝟙 A.coordinateHopfAlgebra := by
  have hmap : map h = 𝟙 A.semidirectProduct := by
    apply Grp.hom_ext
    simp
  rw [coordinateMap, hmap, op_id, CategoryTheory.Functor.map_id]

/-- Induced coordinate morphisms compose: the composite is induced by the composites on the
factors. -/
@[reassoc (attr := simp)]
theorem coordinateMap_comp_coordinateMap {H'' K'' : _root_.CommHopfAlgCat.{u} k}
    {A'' : GrpObj.Action (CommHopfAlgCat.grpObj K'') (CommHopfAlgCat.grpObj H'')}
    {e' : K' ⟶ K''} {f' : H' ⟶ H''}
    (h : A'.hom ≫ CommHopfAlgCat.Hom.grpObjMap f =
      (CommHopfAlgCat.Hom.grpObjMap e ⊗ₘ CommHopfAlgCat.Hom.grpObjMap f) ≫ A.hom)
    (h' : A''.hom ≫ CommHopfAlgCat.Hom.grpObjMap f' =
      (CommHopfAlgCat.Hom.grpObjMap e' ⊗ₘ CommHopfAlgCat.Hom.grpObjMap f') ≫ A'.hom) :
    coordinateMap h ≫ coordinateMap h' =
      coordinateMap (A := A) (A' := A'') (e := e ≫ e') (f := f ≫ f') (by
        rw [CommHopfAlgCat.Hom.grpObjMap_comp, CommHopfAlgCat.Hom.grpObjMap_comp, reassoc_of% h',
          h, tensorHom_comp_tensorHom_assoc]) := by
  apply CommHopfAlgCat.Hom.grpObjMap_injective
  rw [CommHopfAlgCat.Hom.grpObjMap_comp, grpObjMap_coordinateMap, grpObjMap_coordinateMap,
    grpObjMap_coordinateMap, map_hom_hom, map_hom_hom, map_hom_hom]
  simp

/-- The induced coordinate morphism is compatible with the projections to the acting factors. -/
@[reassoc (attr := simp)]
theorem coordinateRightHom_comp_coordinateMap
    (h : A'.hom ≫ CommHopfAlgCat.Hom.grpObjMap f =
      (CommHopfAlgCat.Hom.grpObjMap e ⊗ₘ CommHopfAlgCat.Hom.grpObjMap f) ≫ A.hom) :
    A.coordinateRightHom ≫ coordinateMap h = e ≫ A'.coordinateRightHom := by
  apply CommHopfAlgCat.Hom.grpObjMap_injective
  rw [CommHopfAlgCat.Hom.grpObjMap_comp, CommHopfAlgCat.Hom.grpObjMap_comp,
    grpObjMap_coordinateMap, grpObjMap_coordinateRightHom, grpObjMap_coordinateRightHom,
    ← Grp.comp_hom_hom, map_comp_rightHom, Grp.comp_hom_hom, Grp.ofHom_hom_hom]

/-- The induced coordinate morphism is compatible with the inclusions of the normal factors. -/
@[reassoc (attr := simp)]
theorem coordinateMap_comp_coordinateInl
    (h : A'.hom ≫ CommHopfAlgCat.Hom.grpObjMap f =
      (CommHopfAlgCat.Hom.grpObjMap e ⊗ₘ CommHopfAlgCat.Hom.grpObjMap f) ≫ A.hom) :
    coordinateMap h ≫ A'.coordinateInl = A.coordinateInl ≫ f := by
  apply CommHopfAlgCat.Hom.grpObjMap_injective
  rw [CommHopfAlgCat.Hom.grpObjMap_comp, CommHopfAlgCat.Hom.grpObjMap_comp,
    grpObjMap_coordinateMap, grpObjMap_coordinateInl, grpObjMap_coordinateInl,
    ← Grp.comp_hom_hom, inl_comp_map, Grp.comp_hom_hom, Grp.ofHom_hom_hom]

/-- The induced coordinate morphism is compatible with the inclusions of the acting factors. -/
@[reassoc (attr := simp)]
theorem coordinateMap_comp_coordinateInr
    (h : A'.hom ≫ CommHopfAlgCat.Hom.grpObjMap f =
      (CommHopfAlgCat.Hom.grpObjMap e ⊗ₘ CommHopfAlgCat.Hom.grpObjMap f) ≫ A.hom) :
    coordinateMap h ≫ A'.coordinateInr = A.coordinateInr ≫ e := by
  apply CommHopfAlgCat.Hom.grpObjMap_injective
  rw [CommHopfAlgCat.Hom.grpObjMap_comp, CommHopfAlgCat.Hom.grpObjMap_comp,
    grpObjMap_coordinateMap, grpObjMap_coordinateInr, grpObjMap_coordinateInr,
    ← Grp.comp_hom_hom, inr_comp_map, Grp.comp_hom_hom, Grp.ofHom_hom_hom]

end Map

end

end TauCeti.GrpObj.Action
