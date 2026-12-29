/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
public import TauCeti.RingTheory.Valuation.Discrete.Order

/-!
# The order of vanishing at a point whose local ring is a discrete valuation ring

Let `X` be a locally Noetherian integral scheme and `x` a point whose local ring is a discrete
valuation ring. The order of vanishing `AlgebraicGeometry.Scheme.ord f x` of a rational function `f`
is its order for the normalized valuation of the local ring
(`AlgebraicGeometry.Scheme.ord_valuation_maximalIdeal_stalk`).
-/

public section

universe u

namespace AlgebraicGeometry.Scheme

/-- At a point whose local ring is a discrete valuation ring, the order for the normalized valuation
of the local ring is the scheme-theoretic order of vanishing. -/
@[simp]
theorem ord_valuation_maximalIdeal_stalk {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] (f : X.functionField) :
    ((IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk x)).valuation X.functionField).ord f =
      X.ord f x := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rw [Valuation.ord_eq_iff_valuation_eq_exp_neg _ (by simpa using hf)]
  have hord := (X.ord_eq_iff (coheight_eq_one_of_isDiscreteValuationRing (x := x)) hf).mp rfl
  simp only [ordHom, Ring.ordFrac_eq_valuation_inv] at hord
  rw [← inv_inj, hord, WithZero.exp_neg, inv_inv, WithZero.exp_eq_coe_ofAdd]

end AlgebraicGeometry.Scheme
