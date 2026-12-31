/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.Singular

import TauCeti.Algebra.Polynomial.Smooth
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.XYIdealMaximal
import TauCeti.RingTheory.RegularLocalRing.Hypersurface

/-!
# Regular points of a Weierstrass equation

Let `W` be a Weierstrass curve over a commutative ring `R`, with affine coordinate ring `R[W]`, and
let `P` be a prime ideal of `R[W]` containing the classes of both partial derivatives of the
Weierstrass polynomial `F`. Then `P` is a singular point of the fibre of `W` over `p = P ∩ R`, and
the discriminant of `W` lies in `p`
(`TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRing.Singular`).

If the local ring `R_p` is regular and the singular point is the reduction of a pair `(x, y)` of
elements of `R`, the scheme `Spec R[W]` is nevertheless regular at `P` as soon as `F(x, y)` does not
lie in the square of the maximal ideal of `R_p`: evaluation at `(x, y)` shows that `F` does not lie
in the square of the maximal ideal of the local ring of the plane at `P`, so `F = 0` is a regular
hypersurface there (`Ideal.isRegularLocalRing_localization_of_algHom_notMem_sq`). If `p` is maximal,
the condition is `F(x, y) ∉ p²`, and it holds in particular when `p²` does not contain the
discriminant (`WeierstrassCurve.Affine.evalEval_notMem_sq_of_Δ_notMem_sq`).

## Main results

* `WeierstrassCurve.Affine.CoordinateRing.isRegularLocalRing_atPrime_of_evalEval_notMem_sq`: the
  local ring at a point `(x, y)` of the fibre over `p` is regular if `R_p` is regular and `F(x, y)`
  is not in the square of its maximal ideal.

## References

* J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, GTM 151, IV.9, Step 3 of
  Tate's algorithm.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, 10.2.
-/

public section

open Polynomial IsLocalRing TauCeti
open scoped Polynomial.Bivariate

namespace WeierstrassCurve.Affine.CoordinateRing

variable {R : Type*} [CommRing R] {W : Affine R} {P : Ideal W.CoordinateRing}

/-- **Regularity of a Weierstrass equation at a point of a fibre.** Let `W` be a Weierstrass curve
over `R` with Weierstrass polynomial `F`, let `P` be a prime ideal of the coordinate ring containing
`X - x` and `Y - y` for some `x, y ∈ R`, and let `p = P ∩ R`. If `R_p` is a regular local ring and
`F(x, y)` does not lie in the square of its maximal ideal, then the local ring at `P` is regular.
The point may be singular in its fibre. -/
theorem isRegularLocalRing_atPrime_of_evalEval_notMem_sq [P.IsPrime]
    [IsRegularLocalRing (Localization.AtPrime (P.under R))] {x y : R}
    (hP : XYIdeal W x (C y) ≤ P)
    (hxy : algebraMap R (Localization.AtPrime (P.under R)) (W.polynomial.evalEval x y) ∉
      maximalIdeal (Localization.AtPrime (P.under R)) ^ 2) :
    IsRegularLocalRing (Localization.AtPrime P) := by
  -- the coordinate ring is by definition the quotient of `R[X, Y]` by `(F)`
  let P' : Ideal (R[X][Y] ⧸ Ideal.span {W.polynomial}) := P
  have : P'.IsPrime := ‹P.IsPrime›
  have : IsRegularLocalRing (Localization.AtPrime (P'.under R)) :=
    ‹IsRegularLocalRing (Localization.AtPrime (P.under R))›
  have : Algebra.Smooth R R[X][Y] := .comp R R[X] R[X][Y]
  refine Ideal.isRegularLocalRing_localization_of_algHom_notMem_sq (aevalAeval x y) P'
    (fun q hq ↦ ?_) (by rw [coe_aevalAeval_eq_evalEval]; exact hxy)
  rw [RingHom.mem_ker, RingHom.coe_coe, coe_aevalAeval_eq_evalEval] at hq
  -- `CoordinateRing.mk W` is by definition the quotient map `R[X, Y] → R[X, Y] ⧸ (F)`
  have h := hP (mk_sub_algebraMap_evalEval_mem_XYIdeal x y q)
  rwa [hq, map_zero, sub_zero] at h

end WeierstrassCurve.Affine.CoordinateRing
