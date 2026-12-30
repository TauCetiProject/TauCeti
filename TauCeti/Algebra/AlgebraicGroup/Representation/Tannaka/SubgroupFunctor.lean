/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.GroupFunctor
import TauCeti.Algebra.Category.Grp.Ulift

/-!
# Subgroups of points and of tensor automorphisms

Let `H` be a Hopf algebra over `R`. A point `g : H →ₐ[R] A` acts on the scalar extensions of finite
`H`-comodules by a tensor automorphism, which gives a homomorphism
`TauCeti.Tannaka.fgPointTensorIsoHom` from the group of points to the group of tensor automorphisms.
Let `T` be a subgroup of the tensor automorphisms and `S` its preimage in the points. If the
homomorphism is an isomorphism, then `S` and `T` are isomorphic. If `S` and `T` are families stable
under change of the value algebra `A`, the isomorphism is natural in `A`.

This file proves the natural statement when `H` is flat over a noetherian ring `R`. The isomorphism
for a fixed `A` is `TauCeti.Tannaka.subgroupEquivOfComapEq`.

## Main declarations

* `TauCeti.Tannaka.tensorAutSubgroupFunctor`: the group functor of a stable family of subgroups of
  tensor automorphisms, with its natural inclusion `TauCeti.Tannaka.tensorAutSubgroupFunctorIncl`
  into the functor of all tensor automorphisms.
* `TauCeti.Tannaka.subgroupFunctorIsoTensorAutSubgroupFunctor`: the functor of a stable family of
  subgroups of tensor automorphisms is isomorphic to the functor of their preimages in the points.
* `TauCeti.Tannaka.isoWhiskerRight_trans_subgroupFunctorIsoTensorAutSubgroupFunctor_hom_app_apply`
  and its counterpart for the inverse: for a group functor isomorphic to the functor
  of preimages, the values of the resulting isomorphism with the subgroups of tensor automorphisms.

## References

* P. Deligne and J. S. Milne, *Tannakian categories* (2022), Proposition 2.8, for the group of all
  points.
-/

public section

open CategoryTheory

namespace TauCeti.Tannaka

universe u v

section Functor

variable {R : Type u} [CommRing R] {H : Type v} [Semiring H] [Bialgebra R H]
  (T : (A : CommAlgCat.{u} R) →
    Subgroup (Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)))
  (hT : ∀ {A B : CommAlgCat.{u} R} (φ : A ⟶ B),
    T A ≤ (T B).comap (tensorAutMapValueHom R H A B φ.hom))

/-- The group functor of a family of subgroups of tensor automorphisms stable under change of value
algebra. A morphism of value algebras acts by base change of components. It is
`GrpCat.subgroupFunctor` for the functor of all tensor automorphisms. -/
-- The object carrier must unfold when downstream modules evaluate natural transformations.
@[expose] noncomputable def tensorAutSubgroupFunctor :
    CommAlgCat.{u} R ⥤ GrpCat.{max (u + 1) v} :=
  GrpCat.subgroupFunctor (tensorAutFunctor R H) T hT

/-- The value of the functor at `A` is the subgroup `T A`. -/
@[simp]
theorem tensorAutSubgroupFunctor_obj (A : CommAlgCat.{u} R) :
    (tensorAutSubgroupFunctor T hT).obj A = GrpCat.of (T A) :=
  rfl

/-- A morphism of value algebras acts by the restriction of base change to the subgroups. -/
@[simp]
theorem tensorAutSubgroupFunctor_map {A B : CommAlgCat.{u} R} (φ : A ⟶ B) :
    (tensorAutSubgroupFunctor T hT).map φ = GrpCat.ofHom
      (((tensorAutMapValueHom R H A B φ.hom).domRestrict (T A)).codRestrict (T B)
        fun η ↦ Subgroup.mem_comap.mp (hT φ η.property)) :=
  rfl

/-- The inclusion of a stable family of subgroups into the functor of all tensor automorphisms is
natural in the value algebra. -/
noncomputable def tensorAutSubgroupFunctorIncl :
    tensorAutSubgroupFunctor T hT ⟶ tensorAutFunctor R H :=
  GrpCat.subgroupFunctorIncl (tensorAutFunctor R H) T hT

/-- The component of the inclusion at `A` is the inclusion of the subgroup `T A`. -/
@[simp]
theorem tensorAutSubgroupFunctorIncl_app (A : CommAlgCat.{u} R) :
    (tensorAutSubgroupFunctorIncl T hT).app A = GrpCat.ofHom (T A).subtype :=
  GrpCat.subgroupFunctorIncl_app (tensorAutFunctor R H) T hT A

end Functor

section Natural

variable {k H : Type u} [CommRing k] [IsNoetherianRing k] [Semiring H] [HopfAlgebra k H]
  [Module.Flat k H]
  {S : (A : CommAlgCat.{u} k) → Subgroup (WithConv (H →ₐ[k] A))}
  (hS : ∀ {A B : CommAlgCat.{u} k} (φ : A ⟶ B), S A ≤ (S B).comap (AlgHom.mapValue φ.hom))
  {T : (A : CommAlgCat.{u} k) →
    Subgroup (Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H A))}
  (hT : ∀ {A B : CommAlgCat.{u} k} (φ : A ⟶ B),
    T A ≤ (T B).comap (tensorAutMapValueHom k H A B φ.hom))
  (h : ∀ A, (T A).comap (fgPointTensorIsoHom k H A) = S A)

/-- **Natural Tannakian reconstruction for a family of subgroups.** The functor of a stable family
of subgroups of tensor automorphisms is isomorphic to the functor of the preimages in the points.
The latter is lifted by one universe, as in
`TauCeti.Tannaka.pointsFunctorIsoTensorAutFunctor`. -/
noncomputable def subgroupFunctorIsoTensorAutSubgroupFunctor :
    HopfAlgebra.subgroupFunctor (H := H) S hS ⋙ GrpCat.uliftFunctor.{u + 1, u} ≅
      tensorAutSubgroupFunctor T hT :=
  NatIso.ofComponents
    (fun A ↦ (MulEquiv.ulift.trans (subgroupEquivOfComapEq (h A))).toGrpIso)
    fun {A B} φ ↦ by
      -- The naturality square, evaluated at a point.
      have key (g : S A) :
          (subgroupEquivOfComapEq (h B) ⟨AlgHom.mapValue φ.hom g, hS φ g.property⟩).val =
            tensorAutMapValueHom k H A B φ.hom (subgroupEquivOfComapEq (h A) g).val := by
        rw [coe_subgroupEquivOfComapEq_apply, coe_subgroupEquivOfComapEq_apply,
          tensorAutMapValueHom_apply, tensorAutMapValue_fgPointTensorIso]
      refine GrpCat.ext fun g ↦ Subtype.ext ?_
      rw [GrpCat.comp_apply, GrpCat.comp_apply]
      -- The goal is `key g.down` once the four maps are evaluated. Rewriting is blocked by
      -- `GrpCat.uliftFunctor`: the groups are its values and not of the form `GrpCat.of _`, so
      -- `GrpCat.ofHom_apply` does not apply. The maps compute definitionally.
      exact key g.down

/-- The components of the natural isomorphism are the isomorphisms
`TauCeti.Tannaka.subgroupEquivOfComapEq`, after removing the universe lift. -/
@[simp]
theorem subgroupFunctorIsoTensorAutSubgroupFunctor_hom_app (A : CommAlgCat.{u} k) :
    (subgroupFunctorIsoTensorAutSubgroupFunctor hS hT h).hom.app A =
      GrpCat.ofHom (MulEquiv.ulift.trans (subgroupEquivOfComapEq (h A))).toMonoidHom :=
  (rfl)

/-- The components of the inverse are the inverses of `TauCeti.Tannaka.subgroupEquivOfComapEq`,
followed by the universe lift. -/
@[simp]
theorem subgroupFunctorIsoTensorAutSubgroupFunctor_inv_app (A : CommAlgCat.{u} k) :
    (subgroupFunctorIsoTensorAutSubgroupFunctor hS hT h).inv.app A =
      GrpCat.ofHom (MulEquiv.ulift.trans (subgroupEquivOfComapEq (h A))).symm.toMonoidHom :=
  (rfl)

section Whisker

variable {F : CommAlgCat.{u} k ⥤ GrpCat.{u}} (e : F ≅ HopfAlgebra.subgroupFunctor (H := H) S hS)
  (A : CommAlgCat.{u} k)

/-- Let `H` be flat over a noetherian ring, `T` a stable family of subgroups of tensor automorphisms
and `S` the family of preimages in the points. Suppose that a group functor `F` is isomorphic to the
functor of `S`. The resulting isomorphism from the universe lift of `F` to the functor of `T` sends
an element to the tensor automorphism given by its point. -/
@[simp↓]
theorem isoWhiskerRight_trans_subgroupFunctorIsoTensorAutSubgroupFunctor_hom_app_apply
    (x : ULift.{u + 1} (F.obj A)) :
    (Functor.isoWhiskerRight e GrpCat.uliftFunctor.{u + 1, u} ≪≫
        subgroupFunctorIsoTensorAutSubgroupFunctor hS hT h).hom.app A x =
      subgroupEquivOfComapEq (h A) (e.hom.app A x.down) := by
  rw [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    subgroupFunctorIsoTensorAutSubgroupFunctor_hom_app]
  -- The composite is applied to `x` definitionally. What remains is the value of the lifted map.
  exact congrArg (fun y ↦ subgroupEquivOfComapEq (h A) y.down)
    (GrpCat.uliftFunctor_map_apply (e.hom.app A) x)

/-- Let `H` be flat over a noetherian ring, `T` a stable family of subgroups of tensor automorphisms
and `S` the family of preimages in the points. Suppose that a group functor `F` is isomorphic to the
functor of `S`. The inverse of the resulting isomorphism from the universe lift of `F` to the
functor of `T` sends a tensor automorphism to the element of `F` given by its reconstructed
point. -/
@[simp↓]
theorem isoWhiskerRight_trans_subgroupFunctorIsoTensorAutSubgroupFunctor_inv_app_apply
    (η : T A) :
    ((Functor.isoWhiskerRight e GrpCat.uliftFunctor.{u + 1, u} ≪≫
        subgroupFunctorIsoTensorAutSubgroupFunctor hS hT h).inv.app A η).down =
      e.inv.app A ((subgroupEquivOfComapEq (h A)).symm η) := by
  rw [Iso.trans_inv, NatTrans.comp_app, Functor.isoWhiskerRight_inv, Functor.whiskerRight_app,
    subgroupFunctorIsoTensorAutSubgroupFunctor_inv_app]
  -- The composite is applied to `η` definitionally. What remains is the value of the lifted map.
  exact congrArg ULift.down (GrpCat.uliftFunctor_map_apply (e.inv.app A)
    (ULift.up ((subgroupEquivOfComapEq (h A)).symm η)))

end Whisker

end Natural

end TauCeti.Tannaka
