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
* `TauCeti.GrpObj.Action.coordinateMap`: the coordinate morphism of the homomorphism induced by
  equivariant homomorphisms of the factors; on tensor products it is the tensor product of their
  coordinate maps (`TauCeti.GrpObj.Action.coordinateAlgEquiv_coordinateMap`), and on points it acts
  componentwise (`TauCeti.GrpObj.Action.pointMulEquiv_mapDomain_coordinateMap`). It is functorial
  (`TauCeti.GrpObj.Action.coordinateMap_id`,
  `TauCeti.GrpObj.Action.coordinateMap_comp_coordinateMap`) and compatible with the factor
  inclusions (`TauCeti.GrpObj.Action.coordinateMap_comp_coordinateInl`,
  `TauCeti.GrpObj.Action.coordinateMap_comp_coordinateInr`).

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
