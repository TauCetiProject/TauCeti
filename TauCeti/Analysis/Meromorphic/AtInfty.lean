/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Meromorphic.RatFunc
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Laurent

/-!
# Meromorphic germs of rational functions at infinity

In the reciprocal coordinate `w`, a rational function `f` defines the germ of `f(1 / w)`
at zero. Its analytic Laurent expansion is the formal expansion at infinity, and the
dilation `z ↦ q z` acts on the germ by `w ↦ q⁻¹ w`.
-/

public noncomputable section

namespace TauCeti.meromorphicGerms

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- The meromorphic germ at infinity of a rational function, in the reciprocal coordinate. -/
def ofRatFuncAtInfty : RatFunc 𝕜 →ₐ[𝕜] meromorphicGerms 𝕜 0 :=
  (ofRatFunc 0).comp (TauCeti.RatFunc.branchPointAut 𝕜 (Equiv.swap 0 2)).toAlgHom

/-- The germ at infinity is the germ at zero after substitution of the reciprocal variable. -/
theorem ofRatFuncAtInfty_apply (f : RatFunc 𝕜) :
    ofRatFuncAtInfty f = ofRatFunc 0 (TauCeti.RatFunc.branchPointAut 𝕜 (Equiv.swap 0 2) f) :=
  (rfl)

/-- In the reciprocal coordinate, the rational indeterminate is the inverse coordinate germ. -/
@[simp]
theorem ofRatFuncAtInfty_X : ofRatFuncAtInfty (RatFunc.X : RatFunc 𝕜) = (coordinate 0)⁻¹ := by
  simp [ofRatFuncAtInfty_apply]

/-- Rational dilation by `q` becomes dilation by `q⁻¹` on germs at infinity. -/
@[simp]
theorem ofRatFuncAtInfty_rescale (q : 𝕜ˣ) (f : RatFunc 𝕜) :
    ofRatFuncAtInfty (TauCeti.RatFunc.rescale q f) = rescale q⁻¹ (ofRatFuncAtInfty f) := by
  simp only [ofRatFuncAtInfty_apply, _root_.RatFunc.branchPointAut_swap_zero_two_rescale,
    rescale_ofRatFunc]

/-- The local Laurent expansion of a rational germ at infinity is its formal expansion there. -/
@[simp]
theorem laurentSeries_ofRatFuncAtInfty (f : RatFunc 𝕜) :
    laurentSeries 0 (ofRatFuncAtInfty f) =
      (Place.infty 𝕜).laurentSeriesExpansion (Place.degree_infty 𝕜) Place.ord_infty_inv_X f := by
  simp [ofRatFuncAtInfty_apply, Place.laurentSeriesExpansion_infty_eq_algebraMap]

end TauCeti.meromorphicGerms
