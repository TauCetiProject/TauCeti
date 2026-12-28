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
import TauCeti.RingTheory.Smooth.Regular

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
hypersurface there. If `p` is maximal, the condition is `F(x, y) ∉ p²`, and it holds in particular
when `p²` does not contain the discriminant
(`WeierstrassCurve.Affine.evalEval_notMem_sq_of_Δ_notMem_sq`).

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
  -- the prime of `R[X, Y]` below `P` is the preimage of `p` under evaluation at `(x, y)`
  have hQ : P'.comap (Ideal.Quotient.mk (Ideal.span {W.polynomial})) =
      (P.under R).comap (evalEvalRingHom x y) := by
    ext q
    have h := P.add_mem_iff_right (b := algebraMap R W.CoordinateRing (q.evalEval x y))
      (hP (mk_sub_algebraMap_evalEval_mem_XYIdeal x y q))
    rw [sub_add_cancel] at h
    rw [Ideal.mem_comap, Ideal.under_def, Ideal.mem_comap, Ideal.mem_comap, coe_evalEvalRingHom]
    -- `CoordinateRing.mk W` is by definition the quotient map `R[X, Y] → R[X, Y] ⧸ (F)`
    exact h
  -- the plane over `R` is smooth, so it is regular at this prime, as `R` is regular at `p`
  have : IsRegularLocalRing (Localization.AtPrime
      (P'.comap (Ideal.Quotient.mk (Ideal.span {W.polynomial})))) := by
    have : Algebra.Smooth R R[X][Y] := .comp R R[X] R[X][Y]
    let q : PrimeSpectrum R[X][Y] :=
      ⟨P'.comap (Ideal.Quotient.mk (Ideal.span {W.polynomial})), inferInstance⟩
    have hq : PrimeSpectrum.comap (algebraMap R R[X][Y]) q = ⟨P.under R, inferInstance⟩ := by
      ext r
      simp [q, hQ, Polynomial.algebraMap_apply]
    refine Excellence.mem_regularLocus.mp
      (Excellence.mem_regularLocus_of_mem_smoothLocus (R := R) (q := q) ?_ ?_)
    · rw [hq]
      exact Excellence.mem_regularLocus.mpr ‹_›
    · rw [Algebra.smoothLocus_eq_univ]
      exact Set.mem_univ q
  -- so evaluation induces a local homomorphism of the local rings, which sends `F` to `F(x, y)`
  let φ := Localization.localRingHom _ _ (evalEvalRingHom x y) hQ
  refine Ideal.isRegularLocalRing_localization_of_notMem_sq (f := W.polynomial) P' fun hF ↦ hxy ?_
  have h := Ideal.mem_map_of_mem φ hF
  rw [Ideal.map_pow, Localization.localRingHom_to_map, coe_evalEvalRingHom] at h
  have : IsLocalHom φ := Localization.isLocalHom_localRingHom ..
  exact Ideal.pow_right_mono (map_maximalIdeal_le φ) 2 h

end WeierstrassCurve.Affine.CoordinateRing
