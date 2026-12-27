/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Grp.FunctorTensor.ModuleCoeff
public import TauCeti.Algebra.Category.CommAlgCat.HodgePair.MulPairing
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.ExternalProduct
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Hodge.Basic
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.UliftCoeff.Tensor

/-!
# The cross product on Hodge cohomology

Let `k` be a commutative ring. The exterior-algebra coefficients `(A, A^ι) ↦ ⋀_A A^ι` of Hodge
cohomology carry the wedge product `⋀ ⊗ ⋀ ⟶ ⋀`
(`TauCeti.CommAlgCat.HodgePair.exteriorMulPairing`). When `k` is a `ℚ`-algebra these coefficients
have
flat values, and the external product of `Ext` classes along the wedge product gives the
*cross product*
```
  H^a_Hdg(N) × H^b_Hdg(N') → H^(a+b)_Hdg(N ⊗ N'),
```
for functors `N`, `N'` from commutative `k`-algebras to abelian groups such that `N` has flat
values on square-zero extensions. Here `N ⊗ N'` is the objectwise tensor product. The cross
product is `k`-bilinear and compatible with pull-backs and with the scalings `s_c`.

## Main definitions

* `CategoryTheory.Functor.hodgeCohomologyCross x y h`: the cross product of `x ∈ H^a_Hdg(N)` and
  `y ∈ H^b_Hdg(N')`, for `h : a + b = n`, along the wedge product
  `TauCeti.CommAlgCat.HodgePair.exteriorMulPairing`.
* `CategoryTheory.Functor.hodgeCohomologyCrossBilin`: the cross product as a `k`-bilinear map.
* `TauCeti.CommAlgCat.HodgePair.raisedExteriorMulPairing`: the wedge product with coefficients
  raised by `Functor.uliftCoeff`, the pairing for external products of raised Hodge classes.

## Main results

* `CategoryTheory.Functor.toExt_hodgeCohomologyCross`: the cross product is the external product
  of the underlying `Ext` classes along `exteriorMulPairing`.
* `CategoryTheory.Functor.smul_hodgeCohomologyCross`,
  `CategoryTheory.Functor.hodgeCohomologyCross_smul`: the cross product is `k`-linear in each
  argument; with `add_hodgeCohomologyCross` and `hodgeCohomologyCross_add` it is `k`-bilinear.
* `CategoryTheory.Functor.hodgeCohomologyPullback_hodgeCohomologyCross`: pulling a cross product
  back along `α ⊗ β` is the cross product of the pull-backs along `α` and `β`.
* `CategoryTheory.Functor.hodgeCohomologyScale_hodgeCohomologyCross`: the scaling `s_c` of a
  cross product is the cross product of the scalings.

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

universe t s u

open CategoryTheory Abelian TauCeti.Abelian TauCeti.CommAlgCat TensorProduct

namespace TauCeti.CommAlgCat.HodgePair

/-- The wedge product of the raised exterior forms on Hodge pairs. -/
noncomputable abbrev raisedExteriorMulPairing {k : Type u} [CommRing k] :
    ((objectwiseTensor _).obj ((Functor.uliftCoeff.{s, u} (HodgePair.{u} k)).obj
      exteriorAddCommGrp)).obj ((Functor.uliftCoeff.{s, u} _).obj exteriorAddCommGrp) ⟶
        (Functor.uliftCoeff.{s, u} _).obj exteriorAddCommGrp :=
  (Functor.uliftCoeffTensorIso.{s} exteriorAddCommGrp exteriorAddCommGrp).inv ≫
    (Functor.uliftCoeff.{s, u} _).map exteriorMulPairing

end TauCeti.CommAlgCat.HodgePair

namespace CategoryTheory.Functor

variable {k : Type u} [CommRing k] [Algebra ℚ k] [HasExt.{t} (HodgePair.{u} k ⥤ AddCommGrpCat.{u})]
  {N N' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}} [(HodgePair.sqZeroExt ⋙ N).HasFlatValues]
  {a b n : ℕ}

/-- The *cross product* `H^a_Hdg(N) × H^b_Hdg(N') → H^(a+b)_Hdg(N ⊗ N')` over a `ℚ`-algebra `k`:
the external product (`Abelian.Ext.externalProduct`) of the underlying `Ext` classes along the
wedge product `HodgePair.exteriorMulPairing`, read on `sqZeroExt ⋙ (N ⊗ N')` through the equality
`objectwiseTensor.comp_obj_obj` with `(sqZeroExt ⋙ N) ⊗ (sqZeroExt ⋙ N')`. -/
noncomputable def hodgeCohomologyCross (x : N.HodgeCohomology.{t} a) (y : N'.HodgeCohomology.{t} b)
    (h : a + b = n) : (((objectwiseTensor _).obj N).obj N').HodgeCohomology.{t} n :=
  (ExtWithAction.toExt _).symm
    ((Ext.mk₀ (eqToHom (objectwiseTensor.comp_obj_obj HodgePair.sqZeroExt N N'))).comp
      (Ext.externalProduct HodgePair.exteriorMulPairing (ExtWithAction.toExt _ x)
        (ExtWithAction.toExt _ y) h) (zero_add n))

/-- The cross product is the external product of the underlying `Ext` classes along the wedge
product. -/
@[simp]
theorem toExt_hodgeCohomologyCross (x : N.HodgeCohomology.{t} a) (y : N'.HodgeCohomology.{t} b)
    (h : a + b = n) :
    ExtWithAction.toExt _ (hodgeCohomologyCross x y h) =
      (Ext.mk₀ (eqToHom (objectwiseTensor.comp_obj_obj HodgePair.sqZeroExt N N'))).comp
        (Ext.externalProduct HodgePair.exteriorMulPairing (ExtWithAction.toExt _ x)
          (ExtWithAction.toExt _ y) h) (zero_add n) :=
  AddEquiv.apply_symm_apply _ _

/-- The cross product is additive in the first argument. -/
theorem add_hodgeCohomologyCross (x x' : N.HodgeCohomology.{t} a) (y : N'.HodgeCohomology.{t} b)
    (h : a + b = n) :
    hodgeCohomologyCross (x + x') y h =
      hodgeCohomologyCross x y h + hodgeCohomologyCross x' y h := by
  apply (ExtWithAction.toExt _).injective
  rw [_root_.map_add, toExt_hodgeCohomologyCross, toExt_hodgeCohomologyCross,
    toExt_hodgeCohomologyCross, _root_.map_add,
    Ext.add_externalProduct, Ext.comp_add]

/-- The cross product is additive in the second argument. -/
theorem hodgeCohomologyCross_add (x : N.HodgeCohomology.{t} a) (y y' : N'.HodgeCohomology.{t} b)
    (h : a + b = n) :
    hodgeCohomologyCross x (y + y') h =
      hodgeCohomologyCross x y h + hodgeCohomologyCross x y' h := by
  apply (ExtWithAction.toExt _).injective
  rw [_root_.map_add, toExt_hodgeCohomologyCross, toExt_hodgeCohomologyCross,
    toExt_hodgeCohomologyCross, _root_.map_add,
    Ext.externalProduct_add, Ext.comp_add]

/-- The cross product is `k`-linear in the first argument. -/
theorem smul_hodgeCohomologyCross (c : k) (x : N.HodgeCohomology.{t} a)
    (y : N'.HodgeCohomology.{t} b)
    (h : a + b = n) : hodgeCohomologyCross (c • x) y h = c • hodgeCohomologyCross x y h := by
  apply (ExtWithAction.toExt _).injective
  rw [ExtWithAction.toExt_smul, toExt_hodgeCohomologyCross, toExt_hodgeCohomologyCross,
    ExtWithAction.toExt_smul,
    Ext.comp_assoc_of_third_deg_zero, Ext.externalProduct_comp_mk₀,
    ← Ext.comp_mk₀_id (ExtWithAction.toExt _ y), Ext.externalProduct_comp_mk₀_left_right,
    Ext.comp_mk₀_id, CategoryTheory.Functor.map_id, Category.id_comp,
    HodgePair.exteriorAction_map_app_comp_exteriorMulPairing]

/-- The cross product is `k`-linear in the second argument. -/
theorem hodgeCohomologyCross_smul (c : k) (x : N.HodgeCohomology.{t} a)
    (y : N'.HodgeCohomology.{t} b)
    (h : a + b = n) : hodgeCohomologyCross x (c • y) h = c • hodgeCohomologyCross x y h := by
  apply (ExtWithAction.toExt _).injective
  rw [ExtWithAction.toExt_smul, toExt_hodgeCohomologyCross, toExt_hodgeCohomologyCross,
    ExtWithAction.toExt_smul,
    Ext.comp_assoc_of_third_deg_zero, Ext.externalProduct_comp_mk₀,
    ← Ext.comp_mk₀_id (ExtWithAction.toExt _ x), Ext.externalProduct_comp_mk₀_left_right,
    Ext.comp_mk₀_id, CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    HodgePair.exteriorAction_obj_map_comp_exteriorMulPairing]

/-- Pull-backs commute with the cross product: for `α : M ⟶ N` and `β : M' ⟶ N'`, pulling the cross
product of `x` and `y` back along `α ⊗ β : M ⊗ M' ⟶ N ⊗ N'` is the cross product of the
pull-backs of `x` along `α` and of `y` along `β`. -/
theorem hodgeCohomologyPullback_hodgeCohomologyCross
    {M M' : _root_.CommAlgCat.{u} k ⥤ AddCommGrpCat.{u}}
    [(HodgePair.sqZeroExt ⋙ M).HasFlatValues] (α : M ⟶ N) (β : M' ⟶ N')
    (x : N.HodgeCohomology.{t} a) (y : N'.HodgeCohomology.{t} b) (h : a + b = n) :
    NatTrans.hodgeCohomologyPullback
        (((objectwiseTensor _).map α).app M' ≫ ((objectwiseTensor _).obj N).map β) n
        (hodgeCohomologyCross x y h) =
      hodgeCohomologyCross (NatTrans.hodgeCohomologyPullback α a x)
        (NatTrans.hodgeCohomologyPullback β b y) h := by
  apply (ExtWithAction.toExt _).injective
  rw [NatTrans.toExt_hodgeCohomologyPullback, toExt_hodgeCohomologyCross,
    toExt_hodgeCohomologyCross, NatTrans.toExt_hodgeCohomologyPullback,
    NatTrans.toExt_hodgeCohomologyPullback, Ext.mk₀_comp_mk₀_assoc]
  -- On a pure tensor `m ⊗ₜ m'` both sides of the square act as `α ⊗ β`; the `eqToHom`s are
  -- identities, since `objectwiseTensor.comp_obj_obj` holds by `rfl`.
  exact Ext.mk₀_comp_externalProduct _ _ _ _ _ _
    (objectwiseTensor.hom_ext (M := HodgePair.sqZeroExt ⋙ M) (N := HodgePair.sqZeroExt ⋙ M')
      fun _ _ _ ↦ rfl)

/-- The scaling `s_c` of a cross product is the cross product of the scalings: on Hodge pairs it
precomposes both factors with the scaling `(a, m) ↦ (a, c • m)` of the square-zero extensions. -/
theorem hodgeCohomologyScale_hodgeCohomologyCross (c : k) (x : N.HodgeCohomology.{t} a)
    (y : N'.HodgeCohomology.{t} b) (h : a + b = n) :
    (((objectwiseTensor _).obj N).obj N').hodgeCohomologyScale c n (hodgeCohomologyCross x y h) =
      hodgeCohomologyCross (N.hodgeCohomologyScale c a x) (N'.hodgeCohomologyScale c b y) h := by
  apply (ExtWithAction.toExt _).injective
  rw [toExt_hodgeCohomologyScale, toExt_hodgeCohomologyCross, toExt_hodgeCohomologyCross,
    toExt_hodgeCohomologyScale, toExt_hodgeCohomologyScale, Ext.mk₀_comp_mk₀_assoc]
  -- On a pure tensor both sides of the square apply `N` and `N'` to the scaling of the
  -- square-zero extension; the `eqToHom`s are identities (`objectwiseTensor.comp_obj_obj`).
  exact Ext.mk₀_comp_externalProduct _ _ _ _ _ _
    (objectwiseTensor.hom_ext (M := HodgePair.sqZeroExt ⋙ N) (N := HodgePair.sqZeroExt ⋙ N')
      fun _ _ _ ↦ rfl)

variable (N N') in
/-- The cross product `H^a_Hdg(N) →ₗ[k] H^b_Hdg(N') →ₗ[k] H^(a+b)_Hdg(N ⊗ N')`, as a `k`-bilinear
map. -/
noncomputable def hodgeCohomologyCrossBilin (h : a + b = n) :
    N.HodgeCohomology.{t} a →ₗ[k] N'.HodgeCohomology.{t} b →ₗ[k]
      (((objectwiseTensor _).obj N).obj N').HodgeCohomology.{t} n :=
  LinearMap.mk₂ k (fun x y ↦ hodgeCohomologyCross x y h)
    (fun x x' y ↦ add_hodgeCohomologyCross x x' y h)
    (fun c x y ↦ smul_hodgeCohomologyCross c x y h) (fun x y y' ↦ hodgeCohomologyCross_add x y y' h)
    (fun c x y ↦ hodgeCohomologyCross_smul c x y h)

/-- The bilinear map `hodgeCohomologyCrossBilin N N' h` evaluates to the cross product. -/
@[simp]
theorem hodgeCohomologyCrossBilin_apply_apply (h : a + b = n) (x : N.HodgeCohomology.{t} a)
    (y : N'.HodgeCohomology.{t} b) :
    hodgeCohomologyCrossBilin N N' h x y = hodgeCohomologyCross x y h :=
  LinearMap.mk₂_apply ..

end CategoryTheory.Functor
