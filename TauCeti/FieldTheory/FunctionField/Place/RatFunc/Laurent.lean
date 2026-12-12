/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.LaurentSeries.RatFunc
public import TauCeti.FieldTheory.FunctionField.Place.Expansion.Laurent.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

/-!
# Laurent expansion of rational functions at infinity

The Laurent expansion at the rational place at infinity, with uniformizer `X⁻¹`,
carries a dilation to the reciprocal dilation.
-/

public noncomputable section

open scoped LaurentSeries RatFunc

namespace TauCeti.Place

variable {K : Type*} [Field K]

/-- Expansion at infinity in the uniformizer `X⁻¹` agrees with expansion at zero after
substitution of the reciprocal variable. -/
theorem laurentSeriesExpansion_infty_eq_algebraMap (f : RatFunc K) :
    (infty K).laurentSeriesExpansion (degree_infty K) ord_infty_inv_X f =
      algebraMap (RatFunc K) K⸨X⸩ (RatFunc.branchPointAut K (Equiv.swap 0 2) f) := by
  have h : (infty K).laurentSeriesExpansion (degree_infty K) ord_infty_inv_X =
      (IsScalarTower.toAlgHom K (RatFunc K) K⸨X⸩).comp
        (RatFunc.branchPointAut K (Equiv.swap 0 2)).toAlgHom := by
    apply RatFunc.algHom_ext
    apply inv_injective
    simp only [← map_inv₀, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      laurentSeriesExpansion_uniformizer]
    simp
  exact DFunLike.congr_fun h f

/-- Rational dilation by `q` becomes formal dilation by `q⁻¹` at infinity. -/
@[simp]
theorem laurentSeriesExpansion_infty_rescale (q : Kˣ) (f : RatFunc K) :
    (infty K).laurentSeriesExpansion (degree_infty K) ord_infty_inv_X (RatFunc.rescale q f) =
      LaurentSeries.rescale q⁻¹
        ((infty K).laurentSeriesExpansion (degree_infty K) ord_infty_inv_X f) := by
  simp only [laurentSeriesExpansion_infty_eq_algebraMap,
    _root_.RatFunc.branchPointAut_swap_zero_two_rescale, LaurentSeries.rescale_algebraMap_ratFunc]

end TauCeti.Place
