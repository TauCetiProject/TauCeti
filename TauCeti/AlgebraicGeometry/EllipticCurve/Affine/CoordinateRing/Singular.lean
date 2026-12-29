/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.CoordinateRingMap
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Singular

import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval

/-!
# Singular points as ideals of the affine coordinate ring

Let `W` be a Weierstrass curve over a commutative ring `R`, with affine coordinate ring `R[W]`. The
singular points of the fibres of `W` are the prime ideals of `R[W]` that contain the classes of both
partial derivatives of the Weierstrass polynomial. The discriminant of `W` vanishes below such a
point. If a fibre has a singular point that is the reduction of a pair `(x, y)` of elements of `R`,
every singular point of the fibre contains the ideal of `(x, y)`.

## Main results

* `WeierstrassCurve.Affine.CoordinateRing.isSingular_mk_iff`: the tautological point of `W` over
  `R[W] ⧸ I` is singular exactly when `I` contains the classes of the two partial derivatives.
* `WeierstrassCurve.Affine.CoordinateRing.Δ_mem_under`: the discriminant vanishes below a singular
  point.
* `WeierstrassCurve.Affine.CoordinateRing.XYIdeal_le_of_isSingular`: if `(x, y)` reduces
  to a singular point of the fibre over `p`, every singular point of that fibre contains the ideal
  of `(x, y)`.
-/

public section

open Polynomial
open scoped Polynomial.Bivariate

namespace WeierstrassCurve.Affine.CoordinateRing

variable {R : Type*} [CommRing R] (W : Affine R)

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

/-- **The singular points of a fibre with a rational singular point.** If a radical ideal `P` of the
coordinate ring contains the classes of both partial derivatives of the Weierstrass polynomial, and
`(x, y)` reduces to a singular point modulo `P ∩ R`, then `P` contains the ideal of `(x, y)`. -/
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

end WeierstrassCurve.Affine.CoordinateRing
