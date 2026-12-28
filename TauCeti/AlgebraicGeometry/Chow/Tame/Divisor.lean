/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import TauCeti.AlgebraicGeometry.IdealSheaf.Noetherian
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Order
public import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.Restriction

/-!
# The tame divisor of two rational functions

Let `X` be an integral locally Noetherian scheme and `x`, `y` nonzero rational functions on `X`. At
a point `w`, the function `y ^ ord_w(x) / x ^ ord_w(y)`
(`TauCeti.AlgebraicGeometry.Scheme.tameQuotient`) has order zero. On a normal scheme it is a unit at
a point `w` of codimension one, so it restricts to a nonzero rational function on the closure `W` of
`w`, up to a sign the inverse of the tame symbol of `x` and `y` at `w`. The tame divisor of `x` and
`y` at `w` is the pushforward to `X` of the divisor of this restriction. On a scheme that is not
normal, the restriction is the junk value `1` wherever `y ^ ord_w(x) / x ^ ord_w(y)` is not a unit
at `w`.

These cycles are the members of Kresch's rational equivalences
(`TauCeti.AlgebraicGeometry.Chow.RatEquivFamily.component_tame`). On a normal scheme locally of
finite type over a field they add up to zero over all `w`, by tame reciprocity
(`TauCeti.AlgebraicGeometry.Chow.finsum_tameDivisor_apply_eq_zero`).

## Main declarations

* `Chow.tameDivisor`: the cycle on `X` of the restriction of `y ^ ord_w(x) / x ^ ord_w(y)` to the
  closure of `w`;
* `Chow.support_tameDivisor_subset`: it is supported in the closure of `w`;
* `Chow.tameDivisor_swap`, `Chow.tameDivisor_self`: it is antisymmetric, and vanishes for `y = x`;
* `Chow.tameDivisor_mul_right`: it is additive in `y` at a point whose local ring is a discrete
  valuation ring, for instance at every point of codimension one of a normal scheme.

## References

* A. Kresch, *Canonical rational equivalence of intersections of divisors*, Invent. Math. 136
  (1999), 483–496, arXiv:alg-geom/9710011.
-/

public section

open AlgebraicGeometry Order TopologicalSpace
open AlgebraicGeometry.Scheme.IdealSheafData

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]

/-- The divisor of the tame quotient of `x` and `y` along the closure `W` of a point `w`: the
pushforward to `X` of the principal cycle of the restriction to `W` of the rational function
`y ^ ord_w(x) / x ^ ord_w(y)` (`TauCeti.AlgebraicGeometry.Scheme.tameQuotient`). At a
point `w` of codimension one of a normal scheme that function is a unit, and its restriction is the
inverse of the tame symbol of `x` and `y` at `w`, up to a sign. At a point whose codimension is not
one the tame divisor vanishes
(`TauCeti.AlgebraicGeometry.Chow.tameDivisor_eq_zero_of_coheight_ne_one`). -/
noncomputable def tameDivisor (x y : X.functionFieldˣ) (w : X) : AlgebraicCycle X ℤ :=
  AlgebraicCycle.map (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι height height
    (AlgebraicCycle.div
      ((vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι.restrictFunction
        (Scheme.tameQuotient x y w)))

variable (x y : X.functionFieldˣ)

/-- The tame divisor is a pushforward of a principal cycle, by definition. -/
theorem tameDivisor_def (w : X) : tameDivisor x y w =
    AlgebraicCycle.map (vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι height height
      (AlgebraicCycle.div
        ((vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι.restrictFunction
          (Scheme.tameQuotient x y w))) :=
  (rfl)

/-- The tame divisor of `x` and `y` at `w` is supported in the closure of `w`. -/
theorem support_tameDivisor_subset (w : X) : (tameDivisor x y w).support ⊆ closure {w} :=
  AlgebraicCycle.support_map_subschemeι_vanishingIdeal_subset _ _ _ _

variable {x y} in
/-- The tame divisor vanishes at a point where both functions have order zero. -/
theorem tameDivisor_eq_zero_of_ord_eq_zero {w : X} (hx : X.ord (x : X.functionField) w = 0)
    (hy : X.ord (y : X.functionField) w = 0) : tameDivisor x y w = 0 := by
  rw [tameDivisor, Scheme.tameQuotient_def, hx, hy, zpow_zero, zpow_zero, div_one,
    Scheme.Hom.restrictFunction_one, AlgebraicCycle.div_one, AlgebraicCycle.map_zero]

/-- The tame divisor vanishes at a point whose codimension is not one. -/
theorem tameDivisor_eq_zero_of_coheight_ne_one {w : X} (hw : coheight w ≠ 1) :
    tameDivisor x y w = 0 :=
  tameDivisor_eq_zero_of_ord_eq_zero (Scheme.ord_eq_zero_of_coheight_neq_one hw _)
    (Scheme.ord_eq_zero_of_coheight_neq_one hw _)

/-- The tame divisor changes sign when the two functions are exchanged. -/
theorem tameDivisor_swap (w : X) : tameDivisor y x w = -tameDivisor x y w := by
  rw [tameDivisor, tameDivisor, Scheme.tameQuotient_swap, Scheme.Hom.restrictFunction_inv,
    AlgebraicCycle.div_inv, AlgebraicCycle.map_neg]

/-- The tame divisor of `x` with itself vanishes. -/
@[simp]
theorem tameDivisor_self (w : X) : tameDivisor x x w = 0 := by
  rw [tameDivisor, Scheme.tameQuotient_self, Scheme.Hom.restrictFunction_one,
    AlgebraicCycle.div_one, AlgebraicCycle.map_zero]

/-- The tame divisor at `w` is additive in the second function if, in case `w` has codimension one,
its local ring is a discrete valuation ring. On a normal scheme this holds for every `w`, by
`TauCeti.AlgebraicGeometry.IsNormalScheme.isDiscreteValuationRing_stalk`. -/
theorem tameDivisor_mul_right (y₁ y₂ : X.functionFieldˣ) {w : X}
    (hdvr : coheight w = 1 → IsDiscreteValuationRing (X.presheaf.stalk w)) :
    tameDivisor x (y₁ * y₂) w = tameDivisor x y₁ w + tameDivisor x y₂ w := by
  by_cases hw : coheight w = 1
  swap
  · simp only [tameDivisor_eq_zero_of_coheight_ne_one _ _ hw, add_zero]
  -- The image of the generic point of the closure of `w` is `w`, a codimension-one point.
  have hη := subschemeι_genericPoint_vanishingIdeal_closure_singleton w
  have : IsDiscreteValuationRing (X.presheaf.stalk
      ((vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι (genericPoint _))) :=
    hη.symm ▸ hdvr hw
  have h (y : X.functionFieldˣ) : X.ord (Scheme.tameQuotient x y w : X.functionField)
      ((vanishingIdeal ⟨closure {w}, isClosed_closure⟩).subschemeι (genericPoint _)) = 0 := by
    rw [hη, Scheme.ord_tameQuotient]
  rw [tameDivisor, tameDivisor, tameDivisor, Scheme.tameQuotient_mul_right,
    Scheme.Hom.restrictFunction_mul _ (h y₁) (h y₂), AlgebraicCycle.div_mul,
    AlgebraicCycle.map_add]

end TauCeti.AlgebraicGeometry.Chow
