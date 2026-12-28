/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRingMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular

import TauCeti.Algebra.Polynomial.Smooth
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.XYIdealMaximal
import TauCeti.RingTheory.RegularLocalRing.Hypersurface
import TauCeti.RingTheory.Smooth.Regular

/-!
# Regular points of a Weierstrass equation

Let `W` be a Weierstrass curve over a commutative ring `R`, with affine coordinate ring `R[W]`, and
let `P` be a prime ideal of `R[W]` containing the classes of both partial derivatives of the
Weierstrass polynomial `F`. Then `P` is a singular point of the fibre of `W` over `p = P ∩ R`, and
the discriminant of `W` lies in `p`.

If the local ring `R_p` is regular and the singular point is the reduction of a pair `(x, y)` of
elements of `R`, the scheme `Spec R[W]` is nevertheless regular at `P` as soon as `F(x, y)` does not
lie in the square of the maximal ideal of `R_p`: evaluation at `(x, y)` shows that `F` does not lie
in the square of the maximal ideal of the local ring of the plane at `P`, so `F = 0` is a regular
hypersurface there. If `p` is maximal, the condition is `F(x, y) ∉ p²`, and it holds in particular
when `p²` does not contain the discriminant
(`WeierstrassCurve.Affine.evalEval_notMem_sq_of_Δ_notMem_sq`).

## Main results

* `WeierstrassCurve.Affine.CoordinateRing.isSingular_mk_iff`: the tautological point of `W` over
  `R[W] ⧸ I` is singular exactly when `I` contains the classes of the two partial derivatives.
* `WeierstrassCurve.Affine.CoordinateRing.Δ_mem_under`: the discriminant vanishes below a singular
  point.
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

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] (W : Affine R)

namespace CoordinateRing

/-- **The tautological point over a quotient of the coordinate ring.** The point of `W` over
`R[W] ⧸ I` given by the classes of the two coordinate functions is singular exactly when `I`
contains the classes of both partial derivatives of the Weierstrass polynomial. -/
theorem isSingular_mk_iff (I : Ideal W.CoordinateRing) :
    (W.map (algebraMap R (W.CoordinateRing ⧸ I))).toAffine.IsSingular
        (Ideal.Quotient.mk I (AdjoinRoot.of W.polynomial X))
        (Ideal.Quotient.mk I (AdjoinRoot.root W.polynomial)) ↔
      mk W W.polynomialX ∈ I ∧ mk W W.polynomialY ∈ I := by
  have h (p : R[X][Y]) := algHom_mk_eq_evalEval (Ideal.Quotient.mkₐ R I) p
  simp only [Ideal.Quotient.mkₐ_eq_mk] at h
  rw [isSingular_iff', ← evalEval_polynomialX, ← evalEval_polynomialY]
  simp only [Equation, map_polynomial, map_polynomialX, map_polynomialY, ← h,
    Ideal.Quotient.eq_zero_iff_mem, AdjoinRoot.mk_self, zero_mem, true_and]

variable {W} {P : Ideal W.CoordinateRing}

/-- **The discriminant vanishes below a singular point**: if an ideal `P` of the coordinate ring
contains the classes of both partial derivatives of the Weierstrass polynomial, then `P ∩ R`
contains the discriminant. -/
theorem Δ_mem_under (hX : mk W W.polynomialX ∈ P) (hY : mk W W.polynomialY ∈ P) :
    W.Δ ∈ P.under R := by
  have h := ((isSingular_mk_iff W P).mpr ⟨hX, hY⟩).Δ_eq_zero
  rwa [map_Δ, IsScalarTower.algebraMap_apply R W.CoordinateRing, Ideal.Quotient.algebraMap_eq,
    Ideal.Quotient.eq_zero_iff_mem] at h

/-- **A fibre has at most one singular point.** If a radical ideal `P` of the coordinate ring
contains the classes of both partial derivatives of the Weierstrass polynomial, and `(x, y)` reduces
to a singular point modulo `P ∩ R`, then `P` contains the ideal of `(x, y)`. -/
theorem XYIdeal_le_of_isSingular (hP : P.IsRadical) (hX : mk W W.polynomialX ∈ P)
    (hY : mk W W.polynomialY ∈ P) {x y : R}
    (h : (W.map (Ideal.Quotient.mk (P.under R))).toAffine.IsSingular (Ideal.Quotient.mk _ x)
      (Ideal.Quotient.mk _ y)) : XYIdeal W x (C y) ≤ P := by
  have := (Ideal.isRadical_iff_quotient_reduced P).mp hP
  obtain ⟨hx, hy⟩ := eq_of_isSingular_of_isSingular ((isSingular_mk_iff W P).mpr ⟨hX, hY⟩)
    (h.map (algebraMap (R ⧸ P.under R) (W.CoordinateRing ⧸ P)))
  have hmap (r : R) : algebraMap (R ⧸ P.under R) (W.CoordinateRing ⧸ P) (Ideal.Quotient.mk _ r) =
      Ideal.Quotient.mk P (AdjoinRoot.of W.polynomial (C r)) := by
    simp [AdjoinRoot.algebraMap_eq']
  rw [hmap] at hx hy
  refine Ideal.span_le.mpr ?_
  rintro _ (rfl | rfl) <;> rw [SetLike.mem_coe, ← Ideal.Quotient.eq_zero_iff_mem]
  · simpa [XClass, sub_eq_zero] using hx
  · simpa [YClass, sub_eq_zero] using hy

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

end CoordinateRing

end WeierstrassCurve.Affine
