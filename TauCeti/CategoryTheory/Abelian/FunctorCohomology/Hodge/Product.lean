/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.Exterior
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ExternalProduct
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge

/-!
# Cross products in Hodge cohomology

Over a commutative `ℚ`-algebra `k`, applying `CategoryTheory.Abelian.Ext.externalProduct` to the
exterior-algebra multiplication pairing `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing` gives the
`k`-bilinear *Hodge cross product*
`CategoryTheory.Functor.hodgeCohomologyCross : M.HodgeCohomology a →ₗ[k] N.HodgeCohomology b →ₗ[k]
  ((objectwiseTensor (CommAlgCat k)).obj M |>.obj N).HodgeCohomology n`
for `a + b = n` and `M` with flat values on square-zero extensions. We prove its naturality under
pullbacks (`CategoryTheory.Functor.hodgeCohomologyCross_pullback`) and its compatibility with the
scalings `s_c` (`CategoryTheory.Functor.hodgeCohomologyScale`, in
`CategoryTheory.Functor.hodgeCohomologyCross_scale`).

## Main definitions and results

* `CategoryTheory.Functor.hodgeCohomologyCross`,
  `CategoryTheory.Functor.toExt_hodgeCohomologyCross`: the `k`-bilinear cross product on Hodge
  cohomology.
* `CategoryTheory.Functor.hodgeCohomologyCross_pullback`: naturality of the Hodge cross product
  under `NatTrans.hodgeCohomologyPullback`.
* `CategoryTheory.Functor.hodgeCohomologyCross_scale`: multiplicativity of the scaling `s_c`
  (`Functor.hodgeCohomologyScale`) with respect to the Hodge cross product.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/Hodge/CupProduct.lean` (`New.Variety.cup`, `New.Variety.cup_map`), upgraded to
a `k`-bilinear map on `Functor.HodgeCohomology` over any commutative `ℚ`-algebra in arbitrary
universes.
-/

public section

open CategoryTheory Abelian TensorProduct TauCeti.Abelian TauCeti.CommAlgCat

universe t u

namespace CategoryTheory.Functor

variable {k : Type u} [CommRing k] [Algebra ℚ k]
variable [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]

private lemma externalProduct_comp_mk₀_smul {M N : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    [(HodgePair.sqZeroExt ⋙ M).HasFlatValues] {a b n : ℕ} (h : a + b = n)
    (c : k) (f g : HodgePair.exteriorAddCommGrp ⟶ HodgePair.exteriorAddCommGrp)
    (hcomm : ((objectwiseTensor (HodgePair.{u} k)).map f).app HodgePair.exteriorAddCommGrp ≫
        ((objectwiseTensor (HodgePair.{u} k)).obj HodgePair.exteriorAddCommGrp).map g ≫
        HodgePair.exteriorMulPairing =
      HodgePair.exteriorMulPairing ≫ (HodgePair.exteriorAction c).asHom)
    (x : M.HodgeCohomology.{t} a) (y : N.HodgeCohomology.{t} b) :
    Ext.externalProduct HodgePair.exteriorMulPairing
        ((ExtWithAction.toExt _ x).comp (Ext.mk₀ f) (add_zero a))
        ((ExtWithAction.toExt _ y).comp (Ext.mk₀ g) (add_zero b)) h =
      (Ext.externalProduct HodgePair.exteriorMulPairing
        (ExtWithAction.toExt _ x) (ExtWithAction.toExt _ y) h).comp
        (Ext.mk₀ (HodgePair.exteriorAction c).asHom) (add_zero n) := by
  rw [Ext.externalProduct_comp_mk₀_left_right f g HodgePair.exteriorMulPairing _ _ h,
    hcomm, ← Ext.externalProduct_comp_mk₀]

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
  have hsmul (c : k) (z) :
      c • e z = e (z.comp (Ext.mk₀ (HodgePair.exteriorAction c).asHom) (add_zero n)) :=
    ExtWithAction.smul_toExt_symm _ c z
  LinearMap.mk₂ k
    (fun x y ↦ e (Ext.externalProduct HodgePair.exteriorMulPairing
      (ExtWithAction.toExt _ x) (ExtWithAction.toExt _ y) h))
    (fun _ _ _ ↦ by simp only [_root_.map_add, Ext.add_externalProduct])
    (fun c x y ↦ by
      rw [hsmul]
      refine congrArg e ?_
      rw [ExtWithAction.toExt_smul]
      simpa only [Ext.comp_mk₀_id] using externalProduct_comp_mk₀_smul h c
        (HodgePair.exteriorAction c).asHom (𝟙 _)
        (by simp [HodgePair.exteriorMulPairing_comp_exteriorAction_left]) x y)
    (fun _ _ _ ↦ by simp only [_root_.map_add, Ext.externalProduct_add])
    (fun c x y ↦ by
      rw [hsmul]
      refine congrArg e ?_
      rw [ExtWithAction.toExt_smul]
      simpa only [Ext.comp_mk₀_id] using externalProduct_comp_mk₀_smul h c
        (𝟙 _) (HodgePair.exteriorAction c).asHom
        (by simp [HodgePair.exteriorMulPairing_comp_exteriorAction_right]) x y)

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

/-- The scaling `s_c` (`Functor.hodgeCohomologyScale`) is multiplicative for the cross product:
`s_c (x × y) = s_c x × s_c y`. -/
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
      -- On `(M ⊗ N).map f`, the morphism is defined as `M.map f ⊗ N.map f` on pure tensors.
      rfl
  have hmain := Ext.mk₀_comp_externalProduct HodgePair.exteriorMulPairing
    (ExtWithAction.toExt _ x) (ExtWithAction.toExt _ y) h α β (γ' := 𝟙 _) hγ
  rw [Ext.mk₀_id_comp] at hmain
  exact hmain

end CategoryTheory.Functor
