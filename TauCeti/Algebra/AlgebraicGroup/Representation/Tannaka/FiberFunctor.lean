/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.GroupFunctor
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.FiberFunctor
public import TauCeti.CategoryTheory.Tannaka.TensorAutFunctor

/-!
# Tensor automorphisms of the fibre functor of finite comodules

Let `H` be a bialgebra over a commutative ring `R`. Two group functors on commutative `R`-algebras
describe the tensor automorphisms of the finite `H`-comodules:

* `(FGComoduleCat.moduleFiberFunctor R H).tensorAutFunctor`, the instance of the construction
  `CategoryTheory.Functor.tensorAutFunctor` for an arbitrary fibre functor, which uses Mathlib's
  extension of scalars `ModuleCat.extendScalars`;
* `TauCeti.Tannaka.tensorAutFunctor R H`, which uses the scalar extension
  `A ⊗[R] M` of finite comodules with values in semimodules.

This file identifies them. Both take values in `GrpCat.{max (u + 1) v}` for `R : Type u` and
`H : Type v`, so no universe lift is needed. When `H` is a flat Hopf algebra over a noetherian ring,
the known reconstruction of `H` from its finite comodules
(`TauCeti.Tannaka.pointsFunctorIsoTensorAutFunctor`) then shows that `H` represents the tensor
automorphisms of the fibre functor. The first functor is invariant under monoidal equivalences of
the source category (`CategoryTheory.Functor.tensorAutFunctorIsoOfIso`), so this carries over to
every fibre functor on a monoidal category `D` with a monoidal equivalence `e` from `D` to the
finite comodules of `H` and a monoidal isomorphism between the fibre functor and
`e.functor ⋙ FGComoduleCat.moduleFiberFunctor R H`.

## Main declarations

* `TauCeti.Tannaka.fiberFunctorTensorAutEquiv`: the isomorphism of groups for one value algebra.
* `TauCeti.Tannaka.fiberFunctorTensorAutFunctorIso`: the isomorphism of group functors.
* `TauCeti.Tannaka.extendScalarsAlgebraMapIso_conj_fiberFunctorTensorAutEquiv_symm_apply`: the
  components of the automorphism of the fibre functor attached to a point of a Hopf algebra.
* `TauCeti.Tannaka.pointsFunctorIsoFiberFunctorTensorAutFunctor`: the functor of points of a
  flat Hopf algebra over a noetherian ring is the tensor-automorphism functor of its fibre functor.

## References

* P. Deligne, J. S. Milne, *Tannakian categories*, in *Hodge cycles, motives, and Shimura
  varieties*, Lecture Notes in Math. 900 (1982), §2, Proposition 2.8.
* J. S. Milne, *Algebraic Groups* (2017), §9.4.
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.Tannaka

universe u v

section Bialgebra

variable (R : Type u) [CommRing R]
variable (H : Type v) [Semiring H] [Bialgebra R H]
variable (A : Type u) [CommRing A] [Algebra R A]

/-- The monoidal automorphisms of the scalar extension to `A` of the fibre functor of finite
comodules are the tensor automorphisms of scalar extension of finite comodules to `A`. -/
noncomputable def fiberFunctorTensorAutEquiv :
    Aut (LaxMonoidalFunctor.of ((FGComoduleCat.moduleFiberFunctor R H).scalarExtension A)) ≃*
      Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A) :=
  (Functor.whiskerRightAutEquiv _ ModuleCat.equivalenceSemimoduleCat.functor).trans
    (Aut.autMulEquivOfIso (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _
      (.of ((FGComoduleCat.moduleFiberFunctor R H).scalarExtension A ⋙
        ModuleCat.equivalenceSemimoduleCat.functor))
      (FGComoduleCat.scalarExtensionMonoidalFunctor R H A)
      (FGComoduleCat.scalarExtensionForgetIso R H A)
      (FGComoduleCat.isMonoidal_scalarExtensionForgetIso_hom R H A)))

/-- The transported components of the tensor automorphism attached to `η` are the components of
`η`, conjugated by the identification of the two scalar extensions. -/
@[simp]
theorem scalarExtensionComponent_fiberFunctorTensorAutEquiv
    (η : Aut (LaxMonoidalFunctor.of ((FGComoduleCat.moduleFiberFunctor R H).scalarExtension A)))
    (M : FGComoduleCat.{u, v, u} R H) :
    scalarExtensionComponent R H A (fiberFunctorTensorAutEquiv R H A η) M =
      (FGComoduleCat.scalarExtensionForgetEquiv R H A M).toLinearMap ∘ₗ
        (η.asIso.hom.hom.app M).hom ∘ₗ
          (FGComoduleCat.scalarExtensionForgetEquiv R H A M).symm.toLinearMap := by
  let e := FGComoduleCat.scalarExtensionForgetEquiv R H A M
  let α := ((LaxMonoidalFunctor.forgetAut _ η).asIso.app M).toLinearEquiv
  let F := LinearMap.GeneralLinearGroup.ofLinearEquiv ((e.symm.trans α).trans e)
  -- `LaxMonoidalFunctor.of` does not change the functor, so the components of `η` and of its image
  -- under `forgetAut` have the same source and target after unfolding it.
  have hα : α.toLinearMap = (η.asIso.hom.hom.app M).hom :=
    congrArg (fun τ ↦ (τ.app M).hom) (LaxMonoidalFunctor.forgetAut_apply_asIso_hom _ η)
  have hFα : (F : Module.End A (A ⊗[R] M)) = e.toLinearMap ∘ₗ α.toLinearMap ∘ₗ e.symm := by
    rw [← LinearEquiv.coe_trans, ← LinearEquiv.coe_trans]
    -- An element of the general linear group is applied through its endomorphism, by definition.
    -- This is used again for `hF'`.
    exact DFunLike.coe_injective (LinearMap.GeneralLinearGroup.coe_ofLinearEquiv _)
  have hF : (F : Module.End A (A ⊗[R] M)) =
      e.toLinearMap ∘ₗ (η.asIso.hom.hom.app M).hom ∘ₗ e.symm.toLinearMap :=
    hFα.trans (congrArg (fun g ↦ e.toLinearMap ∘ₗ g ∘ₗ e.symm.toLinearMap) hα)
  refine (scalarExtensionComponent_eq_of_hom_app R H A M F _ ?_).trans hF
  have hF' : F.toLinearEquiv.toModuleIsoₛ.hom.hom = (F : Module.End A (A ⊗[R] M)) := by
    rw [LinearEquiv.toModuleIsoₛ_hom, SemimoduleCat.hom_ofHom]
    exact DFunLike.coe_injective (LinearMap.GeneralLinearGroup.coe_toLinearEquiv F)
  have h : F.toLinearEquiv.toModuleIsoₛ.hom =
      (FGComoduleCat.scalarExtensionForgetObjIso R H A M).inv ≫
        ModuleCat.equivalenceSemimoduleCat.functor.map (η.asIso.hom.hom.app M) ≫
          (FGComoduleCat.scalarExtensionForgetObjIso R H A M).hom :=
    SemimoduleCat.hom_ext (hF'.trans (hF.trans
      (FGComoduleCat.scalarExtensionForgetObjIso_conj_hom R H A M (η.asIso.hom.hom.app M)).symm))
  rw [h]
  simp only [fiberFunctorTensorAutEquiv, MulEquiv.trans_apply, Aut.autMulEquivOfIso_apply_asIso,
    Iso.trans_hom, Iso.symm_hom, LaxMonoidalFunctor.comp_hom, NatTrans.comp_app,
    Functor.whiskerRightAutEquiv_apply]
  rw [Functor.whiskerRightAut_apply_asIso_hom_hom_app]
  -- Normalize the bundling constructors before applying the component API.
  dsimp only [LaxMonoidalFunctor.isoMk, LaxMonoidalFunctor.homMk, LaxMonoidalFunctor.of]
  rw [FGComoduleCat.scalarExtensionForgetIso_inv_app,
    FGComoduleCat.scalarExtensionForgetIso_hom_app]
  simp only [Category.assoc]
  -- Only the associativity of the first two factors is left. The source of the composite is
  -- `(scalarExtensionMonoidalFunctor R H A).obj M`, but that of its first factor is
  -- `(scalarExtensionFunctor R H A).obj M`. The two agree by unfolding the bundled functor, which
  -- `exact` does and `rw` and `simp` do not.
  exact Category.assoc _ _ _

/-- The components of the monoidal automorphism attached to a tensor automorphism `θ` are the
transported components of `θ`, conjugated by the identification of the two scalar extensions. -/
@[simp]
theorem fiberFunctorTensorAutEquiv_symm_apply_asIso_hom_hom_app_hom
    (θ : Aut (FGComoduleCat.scalarExtensionMonoidalFunctor R H A))
    (M : FGComoduleCat.{u, v, u} R H) :
    (((fiberFunctorTensorAutEquiv R H A).symm θ).asIso.hom.hom.app M).hom =
      (FGComoduleCat.scalarExtensionForgetEquiv R H A M).symm.toLinearMap ∘ₗ
        scalarExtensionComponent R H A θ M ∘ₗ
          (FGComoduleCat.scalarExtensionForgetEquiv R H A M).toLinearMap := by
  obtain ⟨η, rfl⟩ := (fiberFunctorTensorAutEquiv R H A).surjective θ
  rw [MulEquiv.symm_apply_apply, scalarExtensionComponent_fiberFunctorTensorAutEquiv]
  let e := FGComoduleCat.scalarExtensionForgetEquiv R H A M
  exact LinearMap.ext fun x ↦ ((e.symm_apply_apply _).trans
    (congrArg (η.asIso.hom.hom.app M).hom (e.symm_apply_apply x))).symm

/-- `fiberFunctorTensorAutEquiv` commutes with base change of the value algebra. -/
theorem fiberFunctorTensorAutEquiv_tensorAutMapValue {B : Type u} [CommRing B] [Algebra R B]
    (f : A →ₐ[R] B)
    (η : Aut (LaxMonoidalFunctor.of ((FGComoduleCat.moduleFiberFunctor R H).scalarExtension A))) :
    fiberFunctorTensorAutEquiv R H B
        ((FGComoduleCat.moduleFiberFunctor R H).tensorAutMapValue f η) =
      tensorAutMapValue R H A B f (fiberFunctorTensorAutEquiv R H A η) := by
  apply scalarExtensionComponent_ext
  intro M
  rw [scalarExtensionComponent_tensorAutMapValue,
    scalarExtensionComponent_fiberFunctorTensorAutEquiv,
    scalarExtensionComponent_fiberFunctorTensorAutEquiv,
    Functor.tensorAutMapValue_apply_asIso_hom_hom_app]
  refine LinearMap.eq_mapValue f _ _ (LinearMap.ext fun t ↦ ?_)
  exact FGComoduleCat.scalarExtensionForgetEquiv_conj_rTensor R H A f M
    (η.asIso.hom.hom.app M) t

/-- The tensor-automorphism functor of the fibre functor of finite `H`-comodules is the
tensor-automorphism functor of the bialgebra `H`. -/
noncomputable def fiberFunctorTensorAutFunctorIso :
    (FGComoduleCat.moduleFiberFunctor R H).tensorAutFunctor ≅ tensorAutFunctor R H :=
  NatIso.ofComponents
    (fun A ↦ (fiberFunctorTensorAutEquiv R H A).toGrpIso ≪≫
      eqToIso (tensorAutFunctor_obj R H A).symm) fun {A B} φ ↦ by
    have h : GrpCat.ofHom ((FGComoduleCat.moduleFiberFunctor R H).tensorAutMapValue φ.hom) ≫
          (fiberFunctorTensorAutEquiv R H B).toGrpIso.hom =
        (fiberFunctorTensorAutEquiv R H A).toGrpIso.hom ≫
          GrpCat.ofHom (tensorAutMapValueHom R H A B φ.hom) :=
      GrpCat.hom_ext (MonoidHom.ext fun η ↦
        (fiberFunctorTensorAutEquiv_tensorAutMapValue R H A φ.hom η).trans
          (tensorAutMapValueHom_apply R H A B φ.hom _).symm)
    rw [Functor.tensorAutFunctor_map, tensorAutFunctor_map]
    simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    exact (reassoc_of% h) _

/-- The components of `fiberFunctorTensorAutFunctorIso` are the isomorphisms
`fiberFunctorTensorAutEquiv`. -/
@[simp]
theorem fiberFunctorTensorAutFunctorIso_hom_app (A : CommAlgCat.{u} R) :
    (fiberFunctorTensorAutFunctorIso R H).hom.app A =
      (fiberFunctorTensorAutEquiv R H A).toGrpIso.hom ≫
        eqToHom (tensorAutFunctor_obj R H A).symm := by
  simp only [fiberFunctorTensorAutFunctorIso, NatIso.ofComponents_hom_app, Iso.trans_hom,
    eqToIso.hom]

/-- The components of the inverse of `fiberFunctorTensorAutFunctorIso` are the inverses of the
isomorphisms `fiberFunctorTensorAutEquiv`. -/
@[simp]
theorem fiberFunctorTensorAutFunctorIso_inv_app (A : CommAlgCat.{u} R) :
    (fiberFunctorTensorAutFunctorIso R H).inv.app A =
      eqToHom (tensorAutFunctor_obj R H A) ≫ (fiberFunctorTensorAutEquiv R H A).toGrpIso.inv := by
  simp only [fiberFunctorTensorAutFunctorIso, NatIso.ofComponents_inv_app, Iso.trans_inv,
    eqToIso.inv]

/-- On elements, the components of `fiberFunctorTensorAutFunctorIso` are the isomorphisms
`fiberFunctorTensorAutEquiv`. -/
theorem fiberFunctorTensorAutFunctorIso_hom_app_apply (A : CommAlgCat.{u} R)
    (η : Aut (LaxMonoidalFunctor.of ((FGComoduleCat.moduleFiberFunctor R H).scalarExtension A))) :
    eqToHom (tensorAutFunctor_obj R H A) ((fiberFunctorTensorAutFunctorIso R H).hom.app A η) =
      fiberFunctorTensorAutEquiv R H A η := by
  rw [fiberFunctorTensorAutFunctorIso_hom_app]
  -- The object transports are reflexive by definition.
  rfl

/-- On elements, the components of the inverse of `fiberFunctorTensorAutFunctorIso` are the inverses
of the isomorphisms `fiberFunctorTensorAutEquiv`. -/
theorem fiberFunctorTensorAutFunctorIso_inv_app_apply (A : CommAlgCat.{u} R)
    (η : (tensorAutFunctor R H).obj A) :
    (fiberFunctorTensorAutFunctorIso R H).inv.app A η =
      (fiberFunctorTensorAutEquiv R H A).symm (eqToHom (tensorAutFunctor_obj R H A) η) := by
  rw [fiberFunctorTensorAutFunctorIso_inv_app]
  -- The object transport is reflexive by definition.
  rfl

end Bialgebra

section HopfAlgebra

variable (R : Type u) [CommRing R]
variable (H : Type v) [Semiring H] [HopfAlgebra R H]
variable (A : Type u) [CommRing A] [Algebra R A]

/-- The component at a finite comodule `M` of the monoidal automorphism of the fibre functor
attached to a point `g`, read on `A ⊗ M` through `ModuleCat.extendScalarsAlgebraMapIso`, is the
action `Comodule.endOfPoint` of `g`. -/
theorem extendScalarsAlgebraMapIso_conj_fiberFunctorTensorAutEquiv_symm_apply
    (g : WithConv (H →ₐ[R] A)) (M : FGComoduleCat.{u, v, u} R H) (z : A ⊗[R] M) :
    (ModuleCat.extendScalarsAlgebraMapIso ((FGComoduleCat.moduleFiberFunctor R H).obj M)).hom.hom
        ((((fiberFunctorTensorAutEquiv R H A).symm
            (fgPointTensorIso R H A g)).asIso.hom.hom.app M).hom
          ((ModuleCat.extendScalarsAlgebraMapIso
            ((FGComoduleCat.moduleFiberFunctor R H).obj M)).inv.hom z)) =
      Comodule.endOfPoint M g.ofConv z := by
  have h := scalarExtensionComponent_fiberFunctorTensorAutEquiv R H A
    ((fiberFunctorTensorAutEquiv R H A).symm (fgPointTensorIso R H A g)) M
  rw [MulEquiv.apply_symm_apply, scalarExtensionComponent_fgPointTensorIso,
    Comodule.pointsAction_toLinearMap, FGComoduleCat.scalarExtensionForgetEquiv_def] at h
  exact (LinearMap.congr_fun h z).symm

end HopfAlgebra

section Reconstruction

variable (k H : Type u) [CommRing k] [IsNoetherianRing k] [Semiring H] [HopfAlgebra k H]
  [Module.Flat k H]

/-- A flat Hopf algebra `H` over a noetherian ring represents the tensor automorphisms of the fibre
functor of its finite comodules: the functor of points of `H`, after the universe lift that
`pointsFunctorIsoTensorAutFunctor` needs, is the tensor-automorphism functor of the fibre
functor. -/
noncomputable def pointsFunctorIsoFiberFunctorTensorAutFunctor :
    HopfAlgebra.pointsFunctor (R := k) (H := H) ⋙ GrpCat.uliftFunctor.{u + 1, u} ≅
      (FGComoduleCat.moduleFiberFunctor k H).tensorAutFunctor :=
  pointsFunctorIsoTensorAutFunctor k H ≪≫ (fiberFunctorTensorAutFunctorIso k H).symm

/-- The monoidal automorphism attached to a point of `H` corresponds to the tensor action of the
point on finite comodules. Not a `simp` lemma, for the same reason as
`pointsFunctorIsoTensorAutFunctor_hom_app_apply`. -/
theorem fiberFunctorTensorAutEquiv_pointsFunctorIsoFiberFunctorTensorAutFunctor_hom_app_apply
    (A : CommAlgCat.{u} k) (x : ULift.{u + 1} (WithConv (H →ₐ[k] A))) :
    fiberFunctorTensorAutEquiv k H A
        ((pointsFunctorIsoFiberFunctorTensorAutFunctor k H).hom.app A x) =
      fgPointTensorIso k H A x.down := by
  rw [← pointsFunctorIsoTensorAutFunctor_hom_app_apply]
  exact (fiberFunctorTensorAutEquiv k H A).apply_symm_apply _

/-- The inverse of `pointsFunctorIsoFiberFunctorTensorAutFunctor` reconstructs the point of `H`
from the tensor automorphism of finite comodules that corresponds to a monoidal automorphism of the
fibre functor. Not a `simp` lemma, for the same reason as the previous one. -/
theorem pointsFunctorIsoFiberFunctorTensorAutFunctor_inv_app_apply (A : CommAlgCat.{u} k)
    (η : Aut (LaxMonoidalFunctor.of ((FGComoduleCat.moduleFiberFunctor k H).scalarExtension A))) :
    ((pointsFunctorIsoFiberFunctorTensorAutFunctor k H).inv.app A η).down =
      reconstructedPoint k H A (fiberFunctorTensorAutEquiv k H A η) := by
  rw [← pointsFunctorIsoTensorAutFunctor_inv_app_apply,
    pointsFunctorIsoFiberFunctorTensorAutFunctor, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    fiberFunctorTensorAutFunctorIso_hom_app]
  have h : (MulEquiv.toGrpIso (X := GrpCat.of _) (Y := GrpCat.of _)
      (fiberFunctorTensorAutEquiv k H A)).hom η = fiberFunctorTensorAutEquiv k H A η := by
    rw [MulEquiv.toGrpIso_hom, GrpCat.ofHom_apply, MulEquiv.coe_toMonoidHom]
  rw [← h]
  -- Both sides apply the same three group homomorphisms in turn. `GrpCat.comp_apply` does not
  -- rewrite the left side, since `η` lies in the value at `A` of the tensor-automorphism functor
  -- only by definition (`Functor.tensorAutFunctor_obj`).
  rfl

end Reconstruction

end TauCeti.Tannaka
