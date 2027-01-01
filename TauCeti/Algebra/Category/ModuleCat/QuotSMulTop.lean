/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.RingTheory.QuotSMulTop
public import TauCeti.Algebra.Regular.SMul

import Mathlib.RingTheory.Regular.Category

/-!
# Quotient-by-`π` endofunctor on `ModuleCat`

For a commutative ring `W` and an element `π : W`, this file packages Mathlib's `QuotSMulTop π`
and `QuotSMulTop.map π` as an endofunctor
`TauCeti.ModuleCat.quotSMulTopFunctor W π : ModuleCat W ⥤ ModuleCat W`, together with the
canonical projection
`TauCeti.ModuleCat.quotSMulTopNatTrans W π : 𝟭 (ModuleCat W) ⟶ quotSMulTopFunctor W π`
and its defining `IsSMulReductionMod π` property
(`TauCeti.ModuleCat.isSMulReductionMod_quotSMulTopNatTrans_app`).

## Main definitions

* `TauCeti.ModuleCat.quotSMulTopFunctor`: the endofunctor `M ↦ QuotSMulTop π M` on `ModuleCat W`.
* `TauCeti.ModuleCat.quotSMulTopNatTrans`: the canonical quotient projection
  `𝟭 (ModuleCat W) ⟶ quotSMulTopFunctor W π`.

## Main results

* `TauCeti.ModuleCat.isSMulReductionMod_quotSMulTopNatTrans_app`: each component of
  `quotSMulTopNatTrans W π` is a reduction modulo `π`.
* `ModuleCat.quotSMulTopIsoCokernel` identifies the reduction of any module modulo any
  scalar with the cokernel of scalar multiplication. Both maps are computed on generators.

## References

* Mathlib, `ModuleCat.smulShortComplex` and `ModuleCat.smulShortComplex_exact`.
-/

public section

open CategoryTheory
open scoped Pointwise

universe w

namespace TauCeti.ModuleCat

variable (W : Type w) [CommRing W] (π : W)

/-- The functor `ModuleCat W ⥤ ModuleCat W` sending `M` to `QuotSMulTop π M = M ⧸ (π • ⊤)`. -/
@[expose] noncomputable def quotSMulTopFunctor :
    _root_.ModuleCat.{w} W ⥤ _root_.ModuleCat.{w} W where
  obj M := _root_.ModuleCat.of W (QuotSMulTop π M)
  map f := _root_.ModuleCat.ofHom (QuotSMulTop.map π f.hom)
  map_id M := _root_.ModuleCat.hom_ext (QuotSMulTop.map_id π M)
  map_comp f g := _root_.ModuleCat.hom_ext (QuotSMulTop.map_comp π g.hom f.hom)

/-- The canonical projection `𝟭 (ModuleCat W) ⟶ quotSMulTopFunctor W π`. -/
noncomputable def quotSMulTopNatTrans :
    𝟭 (_root_.ModuleCat.{w} W) ⟶ quotSMulTopFunctor W π where
  app M := _root_.ModuleCat.ofHom (π • (⊤ : Submodule W M)).mkQ
  naturality _ _ _ := _root_.ModuleCat.hom_ext <| by ext x; rfl

@[simp]
theorem quotSMulTopFunctor_obj (M : _root_.ModuleCat.{w} W) :
    (quotSMulTopFunctor W π).obj M = _root_.ModuleCat.of W (QuotSMulTop π M) := (rfl)

@[simp]
theorem quotSMulTopFunctor_map_hom {M N : _root_.ModuleCat.{w} W} (f : M ⟶ N) :
    ((quotSMulTopFunctor W π).map f).hom = QuotSMulTop.map π f.hom := (rfl)

@[simp]
theorem quotSMulTopNatTrans_app_hom (M : _root_.ModuleCat.{w} W) :
    ((quotSMulTopNatTrans W π).app M).hom = (π • (⊤ : Submodule W M)).mkQ := (rfl)

/-- Pointwise evaluation of `quotSMulTopNatTrans W π` is the canonical quotient projection. -/
theorem quotSMulTopNatTrans_app_apply (M : _root_.ModuleCat.{w} W) (x : M) :
    (quotSMulTopNatTrans W π).app M x = (π • (⊤ : Submodule W M)).mkQ x := (rfl)

/-- Each component of `quotSMulTopNatTrans W π` is a reduction modulo `π` (surjective with kernel
`π • M`). -/
theorem isSMulReductionMod_quotSMulTopNatTrans_app (M : _root_.ModuleCat.{w} W) :
    TauCeti.IsSMulReductionMod π ((quotSMulTopNatTrans W π).app M) :=
  (TauCeti.isSMulReductionMod_iff π _).mpr
    ⟨Submodule.mkQ_surjective _, LinearMap.exact_lsmul_mkQ_smul_top M π⟩

end TauCeti.ModuleCat

namespace ModuleCat

open CategoryTheory.Limits

universe v

variable {W : Type w} [CommRing W] (X : ModuleCat.{v} W) (r : W)

/-- Reduction of a module modulo any scalar is the cokernel of scalar multiplication. -/
noncomputable def quotSMulTopIsoCokernel :
    of W (QuotSMulTop r X) ≅ cokernel (r • 𝟙 X) :=
  (colimit.isoColimitCocone ⟨_, (smulShortComplex_exact X r).gIsCokernel⟩).symm ≪≫
    cokernelIsoOfEq (smulShortComplex_f_eq_smul_id X r)

/-- The class of an element maps to its cokernel projection. -/
@[simp]
theorem quotSMulTopIsoCokernel_hom_mk (x : X) :
    dsimp% only (
      (quotSMulTopIsoCokernel X r).hom (Submodule.Quotient.mk x) =
        cokernel.π (r • 𝟙 X) x) := by
  have hπ : (smulShortComplex X r).g ≫
      (colimit.isoColimitCocone ⟨_, (smulShortComplex_exact X r).gIsCokernel⟩).inv =
      cokernel.π (smulShortComplex X r).f :=
    colimit.isoColimitCocone_ι_inv ⟨_, (smulShortComplex_exact X r).gIsCokernel⟩
      WalkingParallelPair.one
  have hx : (smulShortComplex X r).g x = Submodule.Quotient.mk x :=
    (smulShortComplex_g_hom_apply X r x).trans (Submodule.mkQ_apply (r • ⊤ : Submodule W X) x)
  rw [quotSMulTopIsoCokernel, Iso.trans_hom, Iso.symm_hom, comp_apply, ← hx]
  rw [← comp_apply (smulShortComplex X r).g, hπ, ← comp_apply, π_comp_cokernelIsoOfEq_hom]

/-- The inverse sends the cokernel projection to the quotient class. -/
@[simp]
theorem quotSMulTopIsoCokernel_inv_π (x : X) :
    dsimp% only (
      (quotSMulTopIsoCokernel X r).inv (cokernel.π (r • 𝟙 X) x) =
        Submodule.Quotient.mk x) := by
  rw [← quotSMulTopIsoCokernel_hom_mk, inv_hom_apply]

end ModuleCat
