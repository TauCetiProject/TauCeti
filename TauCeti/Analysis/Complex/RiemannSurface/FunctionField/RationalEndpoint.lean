/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Germ
public import TauCeti.Analysis.Complex.RiemannSurface.RationalFunction
public import TauCeti.Analysis.Meromorphic.AtInfty

/-!
# Endpoint germs of rational functions on the Riemann sphere

The algebraic germ of a rational function in the reciprocal coordinate agrees with its
meromorphic chart germ at infinity on the Riemann sphere. Laurent expansion of this germ
recovers the formal expansion at infinity. The affine chart gives the corresponding
comparison at zero.
-/

public section

open Filter OnePoint

namespace TauCeti.RiemannSurface.MeromorphicFunction

open meromorphicGerms

/-- In the affine chart at zero, the chart germ of a rational function is its rational germ. -/
@[simp]
theorem toChartGerm_zero_ratFuncEquiv (f : RatFunc ℂ) :
    cast (congrArg (fun a ↦ ↥(meromorphicGerms ℂ a))
      (by simp : chartAt ℂ ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) = 0))
      (toChartGerm ((0 : ℂ) : OnePoint ℂ) (ratFuncEquiv f)) = ofRatFunc 0 f := by
  let e := AlgEquiv.cast (R := ℂ) (A := fun a ↦ meromorphicGerms ℂ a)
    (by simp : chartAt ℂ ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) = 0)
  have h : e.toAlgHom.comp ((toChartGerm ((0 : ℂ) : OnePoint ℂ)).comp ratFuncEquiv.toAlgHom) =
      ofRatFunc (0 : ℂ) := by
    apply RatFunc.algHom_ext
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ratFuncEquiv_X, ofRatFunc_X, e,
      cast_toChartGerm]
    apply Subtype.ext
    simp [finitePart_coordinate, chartAt_coe, Function.comp_def]
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e, AlgEquiv.cast_apply] using
    DFunLike.congr_fun h f

/-- In the reciprocal chart at infinity, the chart germ of a rational function is the
rational germ obtained by inverting its variable. -/
@[simp]
theorem toChartGerm_infty_ratFuncEquiv (f : RatFunc ℂ) :
    cast (congrArg (fun a ↦ ↥(meromorphicGerms ℂ a))
      (by simp : chartAt ℂ (∞ : OnePoint ℂ) (∞ : OnePoint ℂ) = 0))
      (toChartGerm (∞ : OnePoint ℂ) (ratFuncEquiv f)) = ofRatFuncAtInfty f := by
  let e := AlgEquiv.cast (R := ℂ) (A := fun a ↦ meromorphicGerms ℂ a)
    (by simp : chartAt ℂ (∞ : OnePoint ℂ) (∞ : OnePoint ℂ) = 0)
  have h : e.toAlgHom.comp ((toChartGerm (∞ : OnePoint ℂ)).comp ratFuncEquiv.toAlgHom) =
      ofRatFuncAtInfty := by
    apply RatFunc.algHom_ext
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, ratFuncEquiv_X, ofRatFuncAtInfty_X, e,
      cast_toChartGerm]
    apply Subtype.ext
    rw [meromorphicGerms.coe_mk, meromorphicGerms.coe_inv, coe_coordinate, ← Germ.coe_inv]
    simp only [finitePart_coordinate, chartAt_infty, affineChart_comp_invChart_symm, sub_zero,
      Pi.inv_def]
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, e, AlgEquiv.cast_apply] using
    DFunLike.congr_fun h f

end TauCeti.RiemannSurface.MeromorphicFunction
