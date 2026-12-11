/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ExternalProduct
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Cross products in Hodge cohomology

Over a field `k` of characteristic zero, the exterior-algebra coefficient functor
`TauCeti.CommAlgCat.HodgePair.exteriorAddCommGrp` has flat `ℤ`-module values
(`TauCeti.CommAlgCat.HodgePair.instHasFlatValuesExteriorAddCommGrp`), and multiplication in the
exterior algebra defines a natural pairing
`TauCeti.CommAlgCat.HodgePair.exteriorMulPairing : exteriorAddCommGrp ⊗ exteriorAddCommGrp ⟶
  exteriorAddCommGrp`
that is `k`-bilinear with respect to `HodgePair.exteriorAction`.

Applying `CategoryTheory.Abelian.Ext.externalProduct` to `exteriorMulPairing` gives the
`k`-bilinear *Hodge cross product*
`CategoryTheory.Functor.hodgeCohomologyCross : M.HodgeCohomology a →ₗ[k] N.HodgeCohomology b →ₗ[k]
  ((objectwiseTensor (CommAlgCat k)).obj M |>.obj N).HodgeCohomology n`
for `a + b = n` and `M` with flat values on square-zero extensions. We prove its naturality under
pullbacks (`CategoryTheory.Functor.hodgeCohomologyCross_pullback`) and its compatibility with
module scaling (`CategoryTheory.Functor.hodgeCohomologyCross_scale`).

## Main definitions and results

* `TauCeti.CommAlgCat.HodgePair.instHasFlatValuesExteriorAddCommGrp`: `exteriorAddCommGrp` has
  flat values over any field of characteristic zero.
* `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing`,
  `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing_app_tmul`: the exterior multiplication pairing.
* `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing_comp_exteriorAction_left`,
  `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing_comp_exteriorAction_right`: `k`-bilinearity of
  `exteriorMulPairing`.
* `CategoryTheory.Functor.hodgeCohomologyCross`,
  `CategoryTheory.Functor.toExt_hodgeCohomologyCross`: the `k`-bilinear cross product on Hodge
  cohomology.
* `CategoryTheory.Functor.hodgeCohomologyCross_pullback`: naturality of the Hodge cross product
  under `NatTrans.hodgeCohomologyPullback`.
* `CategoryTheory.Functor.hodgeCohomologyCross_scale`: compatibility of the Hodge cross product
  with `Functor.hodgeCohomologyScale`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/Cohomology/Hodge/Site.lean` (`New.Variety.exteriorAlg.mulPairing`) and
`src/Lib/Cohomology/Hodge/CupProduct.lean` (`New.Variety.cup`, `New.Variety.cup_map`), upgraded
to a `k`-bilinear map on `Functor.HodgeCohomology` in arbitrary universes.
-/

public section

open CategoryTheory Abelian TensorProduct TauCeti.Abelian TauCeti.CommAlgCat

universe t u

namespace TauCeti.CommAlgCat.HodgePair

/-- Over a field of characteristic zero, `exteriorAddCommGrp` takes values in flat `ℤ`-modules. -/
instance instHasFlatValuesExteriorAddCommGrp {k : Type u} [Field k] [CharZero k] :
    (exteriorAddCommGrp (k := k)).HasFlatValues :=
  ⟨fun X ↦ by
    have : Module.IsTorsionFree ℤ (exteriorAddCommGrp.obj X) := by
      refine ⟨fun {n} hn ↦ ?_⟩
      intro x y hxy
      let x' : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) := x
      let y' : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) := y
      have hsub : (n : k) • (x' - y') = 0 := by
        rw [smul_sub, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, sub_eq_zero]
        exact hxy
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_left (Int.cast_ne_zero.mpr hn.ne_zero))
    infer_instance⟩

/-- Multiplication in the exterior algebra as a natural pairing on `exteriorAddCommGrp`. -/
noncomputable def exteriorMulPairing {k : Type u} [CommRing k] :
    ((objectwiseTensor (HodgePair.{u} k)).obj exteriorAddCommGrp).obj exteriorAddCommGrp ⟶
      exteriorAddCommGrp where
  app X :=
    AddCommGrpCat.ofHom
      (LinearMap.mul' ℤ (ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))).toAddMonoidHom
  naturality {X _} g := AddCommGrpCat.tensor_hom_ext fun
      (a : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg))
      (b : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) ↦
    (map_mul (ExteriorAlgebra.semilinearMap g.mod) a b).symm

/-- Evaluating `exteriorMulPairing` on a pure tensor multiplies the two exterior elements. -/
@[simp]
theorem exteriorMulPairing_app_tmul {k : Type u} [CommRing k] (X : HodgePair.{u} k)
    (a b : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    (exteriorMulPairing.app X) (a ⊗ₜ[ℤ] b) = a * b := by
  rfl

/-- `exteriorMulPairing` is `k`-linear in the first argument. -/
theorem exteriorMulPairing_comp_exteriorAction_left {k : Type u} [CommRing k] (c : k) :
    ((objectwiseTensor (HodgePair.{u} k)).map (exteriorAction (k := k) c).asHom).app
        exteriorAddCommGrp ≫ exteriorMulPairing =
      exteriorMulPairing ≫ (exteriorAction (k := k) c).asHom :=
  objectwiseTensor.hom_ext fun X a b ↦ by
    let a' : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) := a
    let b' : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) := b
    rw [NatTrans.comp_app, NatTrans.comp_app, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply,
      objectwiseTensor.map_app_app_tmul, Functor.moduleScalarAction_app_apply,
      Functor.moduleScalarAction_app_apply]
    exact smul_mul_assoc c a' b'

/-- `exteriorMulPairing` is `k`-linear in the second argument. -/
theorem exteriorMulPairing_comp_exteriorAction_right {k : Type u} [CommRing k] (c : k) :
    ((objectwiseTensor (HodgePair.{u} k)).obj exteriorAddCommGrp).map
        (exteriorAction (k := k) c).asHom ≫ exteriorMulPairing =
      exteriorMulPairing ≫ (exteriorAction (k := k) c).asHom :=
  objectwiseTensor.hom_ext fun X a b ↦ by
    let a' : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) := a
    let b' : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg) := b
    rw [NatTrans.comp_app, NatTrans.comp_app, AddCommGrpCat.comp_apply, AddCommGrpCat.comp_apply,
      objectwiseTensor.obj_map_app_tmul, Functor.moduleScalarAction_app_apply,
      Functor.moduleScalarAction_app_apply]
    exact mul_smul_comm c a' b'

end TauCeti.CommAlgCat.HodgePair

namespace CategoryTheory.Functor

variable {k : Type u} [Field k] [CharZero k]
variable [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

/-- The `k`-bilinear cross product on Hodge cohomology:
`Hᵃ_Hdg(M) →ₗ[k] Hᵇ_Hdg(N) →ₗ[k] Hⁿ_Hdg(M ⊗ N)` for `a + b = n`. -/
noncomputable def hodgeCohomologyCross {M N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    [(HodgePair.sqZeroExt ⋙ M).HasFlatValues] {a b n : ℕ} (h : a + b = n) :
    M.HodgeCohomology.{t} a →ₗ[k] N.HodgeCohomology.{t} b →ₗ[k]
      (((objectwiseTensor (_root_.CommAlgCat.{u} k)).obj M).obj N).HodgeCohomology.{t} n :=
  let e : Ext.{t} (((objectwiseTensor (HodgePair.{u} k)).obj (HodgePair.sqZeroExt ⋙ M)).obj
        (HodgePair.sqZeroExt ⋙ N)) HodgePair.exteriorAddCommGrp n ≃+
      (((objectwiseTensor (_root_.CommAlgCat.{u} k)).obj M).obj N).HodgeCohomology.{t} n :=
    (ExtWithAction.toExt _).symm
  LinearMap.mk₂ k
    (fun x y ↦ e (Ext.externalProduct HodgePair.exteriorMulPairing
      (ExtWithAction.toExt _ x) (ExtWithAction.toExt _ y) h))
    (fun x₁ x₂ y ↦ by
      rw [← _root_.map_add e]
      exact congrArg e (by
        rw [_root_.map_add]
        exact Ext.add_externalProduct HodgePair.exteriorMulPairing
          (ExtWithAction.toExt _ x₁) (ExtWithAction.toExt _ x₂) (ExtWithAction.toExt _ y) h))
    (fun c x y ↦ by
      have hsmul (z : Ext.{t} (((objectwiseTensor (HodgePair.{u} k)).obj
          (HodgePair.sqZeroExt ⋙ M)).obj (HodgePair.sqZeroExt ⋙ N))
          HodgePair.exteriorAddCommGrp n) :
          c • e z = e (z.comp (Ext.mk₀ (HodgePair.exteriorAction c).asHom) (add_zero n)) :=
        ExtWithAction.smul_toExt_symm _ c z
      rw [hsmul]
      refine congrArg e ?_
      rw [ExtWithAction.toExt_smul]
      have hl := Ext.externalProduct_comp_mk₀_left_right (HodgePair.exteriorAction c).asHom
        (𝟙 HodgePair.exteriorAddCommGrp) HodgePair.exteriorMulPairing
        (ExtWithAction.toExt _ x) (ExtWithAction.toExt _ y) h
      rw [Ext.comp_mk₀_id, Functor.map_id, Category.id_comp,
        HodgePair.exteriorMulPairing_comp_exteriorAction_left c,
        ← Ext.externalProduct_comp_mk₀] at hl
      exact hl)
    (fun x y₁ y₂ ↦ by
      rw [← _root_.map_add e]
      exact congrArg e (by
        rw [_root_.map_add]
        exact Ext.externalProduct_add HodgePair.exteriorMulPairing
          (ExtWithAction.toExt _ x) (ExtWithAction.toExt _ y₁) (ExtWithAction.toExt _ y₂) h))
    (fun c x y ↦ by
      have hsmul (z : Ext.{t} (((objectwiseTensor (HodgePair.{u} k)).obj
          (HodgePair.sqZeroExt ⋙ M)).obj (HodgePair.sqZeroExt ⋙ N))
          HodgePair.exteriorAddCommGrp n) :
          c • e z = e (z.comp (Ext.mk₀ (HodgePair.exteriorAction c).asHom) (add_zero n)) :=
        ExtWithAction.smul_toExt_symm _ c z
      rw [hsmul]
      refine congrArg e ?_
      rw [ExtWithAction.toExt_smul]
      have hr := Ext.externalProduct_comp_mk₀_left_right (𝟙 HodgePair.exteriorAddCommGrp)
        (HodgePair.exteriorAction c).asHom HodgePair.exteriorMulPairing
        (ExtWithAction.toExt _ x) (ExtWithAction.toExt _ y) h
      rw [Ext.comp_mk₀_id, Functor.map_id, NatTrans.id_app, Category.id_comp,
        HodgePair.exteriorMulPairing_comp_exteriorAction_right c,
        ← Ext.externalProduct_comp_mk₀] at hr
      exact hr)

/-- Underlying `Ext` formula for `hodgeCohomologyCross`. -/
@[simp]
theorem toExt_hodgeCohomologyCross {M N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    [(HodgePair.sqZeroExt ⋙ M).HasFlatValues] {a b n : ℕ} (h : a + b = n)
    (x : M.HodgeCohomology.{t} a) (y : N.HodgeCohomology.{t} b) :
    ExtWithAction.toExt _ (hodgeCohomologyCross.{t} h x y) =
      Ext.externalProduct HodgePair.exteriorMulPairing
        (ExtWithAction.toExt _ x) (ExtWithAction.toExt _ y) h :=
  (ExtWithAction.toExt _).apply_symm_apply _

/-- Naturality of the Hodge cross product under pullbacks `α : M' ⟶ M` and `β : N' ⟶ N`. -/
theorem hodgeCohomologyCross_pullback
    {M M' N N' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    [(HodgePair.sqZeroExt ⋙ M).HasFlatValues] [(HodgePair.sqZeroExt ⋙ M').HasFlatValues]
    (α : M' ⟶ M) (β : N' ⟶ N) {a b n : ℕ} (h : a + b = n)
    (x : M.HodgeCohomology.{t} a) (y : N.HodgeCohomology.{t} b) :
    NatTrans.hodgeCohomologyPullback
        (((objectwiseTensor (_root_.CommAlgCat.{u} k)).map α).app N' ≫
          ((objectwiseTensor (_root_.CommAlgCat.{u} k)).obj M).map β) n
        (hodgeCohomologyCross.{t} h x y) =
      hodgeCohomologyCross.{t} h
        (NatTrans.hodgeCohomologyPullback α a x) (NatTrans.hodgeCohomologyPullback β b y) := by
  apply (ExtWithAction.toExt _).injective
  rw [NatTrans.toExt_hodgeCohomologyPullback, toExt_hodgeCohomologyCross,
    toExt_hodgeCohomologyCross, NatTrans.toExt_hodgeCohomologyPullback,
    NatTrans.toExt_hodgeCohomologyPullback]
  have hmain := Ext.mk₀_comp_externalProduct HodgePair.exteriorMulPairing
    (ExtWithAction.toExt _ x) (ExtWithAction.toExt _ y) h
    (whiskerLeft HodgePair.sqZeroExt α) (whiskerLeft HodgePair.sqZeroExt β)
    (γ' := 𝟙 _) (Category.id_comp _)
  rw [Ext.mk₀_id_comp] at hmain
  exact hmain

/-- Scaling a Hodge cross product by `c : k` scales both factors by `c`. -/
theorem hodgeCohomologyCross_scale {M N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    [(HodgePair.sqZeroExt ⋙ M).HasFlatValues] (c : k) {a b n : ℕ} (h : a + b = n)
    (x : M.HodgeCohomology.{t} a) (y : N.HodgeCohomology.{t} b) :
    (((objectwiseTensor (_root_.CommAlgCat.{u} k)).obj M).obj N).hodgeCohomologyScale.{t} c n
        (hodgeCohomologyCross.{t} h x y) =
      hodgeCohomologyCross.{t} h
        (M.hodgeCohomologyScale.{t} c a x) (N.hodgeCohomologyScale.{t} c b y) := by
  apply (ExtWithAction.toExt _).injective
  rw [toExt_hodgeCohomologyScale, toExt_hodgeCohomologyCross, toExt_hodgeCohomologyCross,
    toExt_hodgeCohomologyScale, toExt_hodgeCohomologyScale]
  let α : (HodgePair.sqZeroExt ⋙ M) ⟶ (HodgePair.sqZeroExt ⋙ M) :=
    whiskerRight (HodgePair.scaleEnd c) (HodgePair.sqZeroExt ⋙ M)
  let β : (HodgePair.sqZeroExt ⋙ N) ⟶ (HodgePair.sqZeroExt ⋙ N) :=
    whiskerRight (HodgePair.scaleEnd c) (HodgePair.sqZeroExt ⋙ N)
  have hγ : 𝟙 _ ≫ ((objectwiseTensor (HodgePair.{u} k)).map α).app (HodgePair.sqZeroExt ⋙ N) ≫
      ((objectwiseTensor (HodgePair.{u} k)).obj (HodgePair.sqZeroExt ⋙ M)).map β =
      whiskerRight (HodgePair.scaleEnd c)
        (HodgePair.sqZeroExt ⋙ ((objectwiseTensor (_root_.CommAlgCat.{u} k)).obj M).obj N) := by
    rw [Category.id_comp]
    exact objectwiseTensor.hom_ext fun X u v ↦ by
      rw [NatTrans.comp_app, AddCommGrpCat.comp_apply, objectwiseTensor.map_app_app_tmul,
        objectwiseTensor.obj_map_app_tmul]
      rfl
  have hmain := Ext.mk₀_comp_externalProduct HodgePair.exteriorMulPairing
    (ExtWithAction.toExt _ x) (ExtWithAction.toExt _ y) h α β (γ' := 𝟙 _) hγ
  rw [Ext.mk₀_id_comp] at hmain
  exact hmain

end CategoryTheory.Functor
