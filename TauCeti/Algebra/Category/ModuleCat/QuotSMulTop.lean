/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.QuotSMulTop

/-!
# Quotient-by-`π` endofunctor on `ModuleCat`

For a commutative ring `W` and an element `π : W`, this file packages Mathlib's `QuotSMulTop π`
and `QuotSMulTop.map π` as an endofunctor
`TauCeti.ModuleCat.quotSMulTopFunctor W π : ModuleCat W ⥤ ModuleCat W`, together with the
canonical projection
`TauCeti.ModuleCat.quotSMulTopNatTrans W π : 𝟭 (ModuleCat W) ⟶ quotSMulTopFunctor W π`.

## Main definitions

* `TauCeti.ModuleCat.quotSMulTopFunctor`: the endofunctor `M ↦ QuotSMulTop π M` on `ModuleCat W`.
* `TauCeti.ModuleCat.quotSMulTopNatTrans`: the canonical quotient projection
  `𝟭 (ModuleCat W) ⟶ quotSMulTopFunctor W π`.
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

end TauCeti.ModuleCat
