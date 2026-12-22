/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.FunctorTensor.ModuleCoeff
public import TauCeti.Algebra.Category.Grp.FunctorTensor.MulPairing
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ExternalProduct
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Basic

/-!
# The cross product on Hodge cohomology

Let `k` be a commutative ring. The exterior-algebra coefficients `(A, A^ι) ↦ ⋀_A A^ι` of Hodge
cohomology carry the wedge product `⋀ ⊗ ⋀ ⟶ ⋀`. When `k` is a `ℚ`-algebra these coefficients have
flat values, and the external product of `Ext` classes along the wedge product gives the
*cross product*
```
  H^a_Hdg(N) × H^b_Hdg(N') → H^(a+b)_Hdg(N ⊗ N'),
```
for functors `N`, `N'` from commutative `k`-algebras to abelian groups such that `N` has flat
values on square-zero extensions. Here `N ⊗ N'` is the objectwise tensor product. The cross
product is `k`-bilinear.

## Main definitions

* `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing`: the wedge product `⋀ ⊗ ⋀ ⟶ ⋀` of the
  exterior-algebra coefficients (`exteriorMulPairing_app_tmul`).
* `CategoryTheory.Functor.hodgeCross x y h`: the cross product of `x ∈ H^a_Hdg(N)` and
  `y ∈ H^b_Hdg(N')`, for `h : a + b = n`.
* `CategoryTheory.Functor.hodgeCrossBilin`: the cross product as a `k`-bilinear map.

## Main results

* `CategoryTheory.Functor.toExt_hodgeCross`: the cross product is the external product of the
  underlying `Ext` classes along `exteriorMulPairing`.
* `CategoryTheory.Functor.smul_hodgeCross`, `CategoryTheory.Functor.hodgeCross_smul`: the cross
  product is `k`-linear in each argument; with `add_hodgeCross` and `hodgeCross_add` it is
  `k`-bilinear.

## References

* `grh-lean`, https://github.com/lsernau/grh-lean, files `src/Lib/Cohomology/Hodge/Site.lean`
  (`CategoryTheory.Functor.mulPairing` for `exteriorAlg`) and
  `src/Lib/Cohomology/Hodge/CupProduct.lean` (`New.Variety.cup`), used with the multiplication of
  exterior algebras in `src/Lib/Cohomology/Hodge/Kunneth.lean` and
  `src/Lib/Cohomology/Hodge/GrothendieckSymbol.lean`; Apache 2.0, Copyright 2026 Anthropic, PBC.
  The cross product there is taken over a field of characteristic zero; here `k` is any
  `ℚ`-algebra.
-/

public section

universe t u

open CategoryTheory Abelian TauCeti.Abelian TauCeti.CommAlgCat TensorProduct

namespace TauCeti.CommAlgCat.HodgePair

variable {k : Type u} [CommRing k]

/-- The wedge product `⋀_A A^ι ⊗ ⋀_A A^ι ⟶ ⋀_A A^ι` of the exterior-algebra coefficients on Hodge
pairs, sending `x ⊗ₜ y` to `x * y`: the multiplication pairing `Functor.mulPairing` of the
exterior algebra functor `exteriorAlg`. -/
noncomputable def exteriorMulPairing :
    ((objectwiseTensor (HodgePair.{u} k)).obj exteriorAddCommGrp).obj exteriorAddCommGrp ⟶
      exteriorAddCommGrp :=
  -- `exteriorAddCommGrp` is `exteriorAlg` followed by the forgetful functors to `ModuleCat k`
  -- and `AddCommGrpCat`; it agrees with the composite through `RingCat` used by `mulPairing`.
  (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) RingCat.{u}).mulPairing

/-- The wedge product sends `x ⊗ₜ y` to `x * y`. -/
@[simp]
theorem exteriorMulPairing_app_tmul (X : HodgePair.{u} k)
    (x y : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) :
    dsimp% only [Functor.comp_obj, AlgCat.forget₂_module_obj, ModuleCat.forget₂_obj]
    exteriorMulPairing.app X
      (show (((objectwiseTensor _).obj exteriorAddCommGrp).obj exteriorAddCommGrp).obj X from
        x ⊗ₜ y) = x * y :=
  Functor.mulPairing_app_tmul (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) RingCat.{u}) X x y

/-- Scaling the first factor by `c : k` and then taking the wedge product is the wedge product
followed by scaling by `c`. -/
theorem exteriorAction_map_app_comp_exteriorMulPairing (c : k) :
    ((objectwiseTensor _).map (exteriorAction c).asHom).app exteriorAddCommGrp ≫
        exteriorMulPairing = exteriorMulPairing ≫ (exteriorAction (k := k) c).asHom :=
  objectwiseTensor.hom_ext fun X (x y : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) ↦ by
    have hx : (exteriorAction (k := k) c).asHom.app X x = c • x :=
      Functor.moduleScalarAction_app_apply
        (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)) c X x
    have hxy : (exteriorAction (k := k) c).asHom.app X (x * y) = c • (x * y) :=
      Functor.moduleScalarAction_app_apply
        (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)) c X (x * y)
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, exteriorMulPairing_app_tmul, hxy]
    -- `objectwiseTensor.map_app_app_tmul` (by `rfl`): the left factor is acted on first.
    exact (congrArg (fun z ↦ exteriorMulPairing.app X
      (show (((objectwiseTensor _).obj exteriorAddCommGrp).obj exteriorAddCommGrp).obj X from
        z ⊗ₜ y)) hx).trans ((exteriorMulPairing_app_tmul X (c • x) y).trans (smul_mul_assoc c x y))

/-- Scaling the second factor by `c : k` and then taking the wedge product is the wedge product
followed by scaling by `c`. -/
theorem exteriorAction_obj_map_comp_exteriorMulPairing (c : k) :
    ((objectwiseTensor _).obj exteriorAddCommGrp).map (exteriorAction c).asHom ≫
        exteriorMulPairing = exteriorMulPairing ≫ (exteriorAction (k := k) c).asHom :=
  objectwiseTensor.hom_ext fun X (x y : ExteriorAlgebra X.baseAlg (X.Index → X.baseAlg)) ↦ by
    have hy : (exteriorAction (k := k) c).asHom.app X y = c • y :=
      Functor.moduleScalarAction_app_apply
        (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)) c X y
    have hxy : (exteriorAction (k := k) c).asHom.app X (x * y) = c • (x * y) :=
      Functor.moduleScalarAction_app_apply
        (exteriorAlg ⋙ forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)) c X (x * y)
    rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, exteriorMulPairing_app_tmul, hxy]
    -- `objectwiseTensor.obj_map_app_tmul` (by `rfl`): the right factor is acted on first.
    exact (congrArg (fun z ↦ exteriorMulPairing.app X
      (show (((objectwiseTensor _).obj exteriorAddCommGrp).obj exteriorAddCommGrp).obj X from
        x ⊗ₜ z)) hy).trans ((exteriorMulPairing_app_tmul X x (c • y)).trans (mul_smul_comm c x y))

end TauCeti.CommAlgCat.HodgePair

namespace CategoryTheory.Functor

variable {k : Type u} [CommRing k] [Algebra ℚ k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]
  {N N' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} [(HodgePair.sqZeroExt ⋙ N).HasFlatValues]
  {a b n : ℕ}

/-- The *cross product* `H^a_Hdg(N) × H^b_Hdg(N') → H^(a+b)_Hdg(N ⊗ N')` over a `ℚ`-algebra `k`:
the external product (`Abelian.Ext.externalProduct`) of the underlying `Ext` classes along the
wedge product `HodgePair.exteriorMulPairing`, read on `sqZeroExt ⋙ (N ⊗ N')` through the equality
`objectwiseTensor.comp_obj_obj` with `(sqZeroExt ⋙ N) ⊗ (sqZeroExt ⋙ N')`. -/
noncomputable def hodgeCross (x : N.HodgeCohomology.{t} a) (y : N'.HodgeCohomology.{t} b)
    (h : a + b = n) : (((objectwiseTensor _).obj N).obj N').HodgeCohomology.{t} n :=
  (ExtWithAction.toExt _).symm
    ((Ext.mk₀ (eqToHom (objectwiseTensor.comp_obj_obj HodgePair.sqZeroExt N N'))).comp
      (Ext.externalProduct HodgePair.exteriorMulPairing (ExtWithAction.toExt _ x)
        (ExtWithAction.toExt _ y) h) (zero_add n))

/-- The cross product is the external product of the underlying `Ext` classes along the wedge
product. -/
@[simp]
theorem toExt_hodgeCross (x : N.HodgeCohomology.{t} a) (y : N'.HodgeCohomology.{t} b)
    (h : a + b = n) :
    ExtWithAction.toExt _ (hodgeCross x y h) =
      (Ext.mk₀ (eqToHom (objectwiseTensor.comp_obj_obj HodgePair.sqZeroExt N N'))).comp
        (Ext.externalProduct HodgePair.exteriorMulPairing (ExtWithAction.toExt _ x)
          (ExtWithAction.toExt _ y) h) (zero_add n) :=
  AddEquiv.apply_symm_apply _ _

/-- The cross product is additive in the first argument. -/
theorem add_hodgeCross (x x' : N.HodgeCohomology.{t} a) (y : N'.HodgeCohomology.{t} b)
    (h : a + b = n) : hodgeCross (x + x') y h = hodgeCross x y h + hodgeCross x' y h := by
  apply (ExtWithAction.toExt _).injective
  rw [_root_.map_add, toExt_hodgeCross, toExt_hodgeCross, toExt_hodgeCross, _root_.map_add,
    Ext.add_externalProduct, Ext.comp_add]

/-- The cross product is additive in the second argument. -/
theorem hodgeCross_add (x : N.HodgeCohomology.{t} a) (y y' : N'.HodgeCohomology.{t} b)
    (h : a + b = n) : hodgeCross x (y + y') h = hodgeCross x y h + hodgeCross x y' h := by
  apply (ExtWithAction.toExt _).injective
  rw [_root_.map_add, toExt_hodgeCross, toExt_hodgeCross, toExt_hodgeCross, _root_.map_add,
    Ext.externalProduct_add, Ext.comp_add]

/-- The cross product is `k`-linear in the first argument. -/
theorem smul_hodgeCross (c : k) (x : N.HodgeCohomology.{t} a) (y : N'.HodgeCohomology.{t} b)
    (h : a + b = n) : hodgeCross (c • x) y h = c • hodgeCross x y h := by
  apply (ExtWithAction.toExt _).injective
  rw [ExtWithAction.toExt_smul, toExt_hodgeCross, toExt_hodgeCross, ExtWithAction.toExt_smul,
    Ext.comp_assoc_of_third_deg_zero, Ext.externalProduct_comp_mk₀,
    ← Ext.comp_mk₀_id (ExtWithAction.toExt _ y), Ext.externalProduct_comp_mk₀_left_right,
    Ext.comp_mk₀_id, CategoryTheory.Functor.map_id, Category.id_comp,
    HodgePair.exteriorAction_map_app_comp_exteriorMulPairing]

/-- The cross product is `k`-linear in the second argument. -/
theorem hodgeCross_smul (c : k) (x : N.HodgeCohomology.{t} a) (y : N'.HodgeCohomology.{t} b)
    (h : a + b = n) : hodgeCross x (c • y) h = c • hodgeCross x y h := by
  apply (ExtWithAction.toExt _).injective
  rw [ExtWithAction.toExt_smul, toExt_hodgeCross, toExt_hodgeCross, ExtWithAction.toExt_smul,
    Ext.comp_assoc_of_third_deg_zero, Ext.externalProduct_comp_mk₀,
    ← Ext.comp_mk₀_id (ExtWithAction.toExt _ x), Ext.externalProduct_comp_mk₀_left_right,
    Ext.comp_mk₀_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    HodgePair.exteriorAction_obj_map_comp_exteriorMulPairing]

variable (N N') in
/-- The cross product `H^a_Hdg(N) →ₗ[k] H^b_Hdg(N') →ₗ[k] H^(a+b)_Hdg(N ⊗ N')`, as a `k`-bilinear
map. -/
noncomputable def hodgeCrossBilin (h : a + b = n) :
    N.HodgeCohomology.{t} a →ₗ[k] N'.HodgeCohomology.{t} b →ₗ[k]
      (((objectwiseTensor _).obj N).obj N').HodgeCohomology.{t} n :=
  LinearMap.mk₂ k (fun x y ↦ hodgeCross x y h) (fun x x' y ↦ add_hodgeCross x x' y h)
    (fun c x y ↦ smul_hodgeCross c x y h) (fun x y y' ↦ hodgeCross_add x y y' h)
    (fun c x y ↦ hodgeCross_smul c x y h)

/-- The bilinear map `hodgeCrossBilin N N' h` evaluates to the cross product. -/
@[simp]
theorem hodgeCrossBilin_apply_apply (h : a + b = n) (x : N.HodgeCohomology.{t} a)
    (y : N'.HodgeCohomology.{t} b) : hodgeCrossBilin N N' h x y = hodgeCross x y h :=
  LinearMap.mk₂_apply ..

end CategoryTheory.Functor
