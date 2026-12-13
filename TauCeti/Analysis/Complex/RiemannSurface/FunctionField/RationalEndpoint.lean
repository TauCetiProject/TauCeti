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
meromorphic chart germ at infinity on the Riemann sphere. At a finite point, the affine chart
germ agrees with evaluation in the local coordinate translated back to the affine coordinate.
-/

public section

open Filter OnePoint

namespace TauCeti.RiemannSurface.MeromorphicFunction

open meromorphicGerms

private theorem cast_toChartGerm_ratFuncEquiv_of_X (x : OnePoint ℂ) {a : ℂ}
    (ha : chartAt ℂ x x = a) (φ : RatFunc ℂ →ₐ[ℂ] meromorphicGerms ℂ a)
    (hX : AlgEquiv.cast (R := ℂ) (A := fun b ↦ meromorphicGerms ℂ b) ha
      (toChartGerm x (ratFuncEquiv RatFunc.X)) = φ RatFunc.X) (f : RatFunc ℂ) :
    AlgEquiv.cast (R := ℂ) (A := fun b ↦ meromorphicGerms ℂ b) ha
      (toChartGerm x (ratFuncEquiv f)) = φ f :=
  DFunLike.congr_fun (RatFunc.algHom_ext
    (σ := (AlgEquiv.cast (R := ℂ) (A := fun b ↦ meromorphicGerms ℂ b) ha).toAlgHom.comp
      ((toChartGerm x).comp ratFuncEquiv.toAlgHom)) hX) f

/-- In the affine chart at a finite point `a`, the chart germ of a rational function evaluates
it in the centered coordinate `z - a` after substituting `X ↦ X + a`. -/
@[simp high] -- Apply before AlgEquiv.cast_apply reduces the cast to core cast.
theorem cast_toChartGerm_coe_ratFuncEquiv (a : ℂ) (f : RatFunc ℂ) :
    AlgEquiv.cast (R := ℂ) (A := fun b ↦ meromorphicGerms ℂ b)
      (by simp : chartAt ℂ (a : OnePoint ℂ) a = a)
      (toChartGerm (a : OnePoint ℂ) (ratFuncEquiv f)) =
      ofRatFunc a (TauCeti.RatFunc.translationAut a f) := by
  refine cast_toChartGerm_ratFuncEquiv_of_X _ _
    ((ofRatFunc a).comp (TauCeti.RatFunc.translationAut a).toAlgHom) ?_ f
  simp only [cast_toChartGerm, ratFuncEquiv_X, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
    TauCeti.RatFunc.translationAut_X, map_add, ofRatFunc_X, ofRatFunc_C]
  apply Subtype.ext
  simp [finitePart_coordinate, chartAt_coe, Function.comp_def, Germ.const, ← Germ.coe_add,
    Pi.add_def]

/-- In the reciprocal chart at infinity, the chart germ of a rational function is the
rational germ obtained by inverting its variable. -/
@[simp high] -- Apply before AlgEquiv.cast_apply reduces the cast to core cast.
theorem cast_toChartGerm_infty_ratFuncEquiv (f : RatFunc ℂ) :
    AlgEquiv.cast (R := ℂ) (A := fun b ↦ meromorphicGerms ℂ b)
      (by simp : chartAt ℂ (∞ : OnePoint ℂ) (∞ : OnePoint ℂ) = 0)
      (toChartGerm (∞ : OnePoint ℂ) (ratFuncEquiv f)) = ofRatFuncAtInfty f := by
  refine cast_toChartGerm_ratFuncEquiv_of_X _ _ ofRatFuncAtInfty ?_ f
  simp only [cast_toChartGerm, ratFuncEquiv_X, ofRatFuncAtInfty_X]
  apply Subtype.ext
  simp [finitePart_coordinate, chartAt_infty, affineChart_comp_invChart_symm, ← Germ.coe_inv,
    Pi.inv_def]

end TauCeti.RiemannSurface.MeromorphicFunction
