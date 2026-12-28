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

import Mathlib.RingTheory.RegularLocalRing.Polynomial
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Eval
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.XYIdealMaximal
import TauCeti.RingTheory.RegularLocalRing.Hypersurface

/-!
# Regular points of a Weierstrass equation over a regular ring

Let `W` be a Weierstrass curve over a commutative ring `R`, with affine coordinate ring `R[W]`, and
let `P` be a prime ideal of `R[W]` containing the classes of both partial derivatives of the
Weierstrass polynomial `F`. Then `P` is a singular point of the fibre of `W` over `p = P ∩ R`, and
the discriminant of `W` lies in `p`.

If `R` is a regular ring and the singular point is the reduction of a pair `(x, y)` of elements of
`R`, the scheme `Spec R[W]` is nevertheless regular at `P` as soon as `F(x, y)` does not lie in the
square of the maximal ideal of `R_p`: evaluation at `(x, y)` shows that `F` does not lie in the
square of the maximal ideal of the local ring of the plane at `P`, so `F = 0` is a regular
hypersurface there. If `p` is maximal, the condition is `F(x, y) ∉ p²`, and it holds in particular
when `p²` does not contain the discriminant.

## Main results

* `WeierstrassCurve.Affine.CoordinateRing.isSingular_mk_iff`: the tautological point of `W` over
  `R[W] ⧸ I` is singular exactly when `I` contains the classes of the two partial derivatives.
* `WeierstrassCurve.Affine.CoordinateRing.Δ_mem_under`: the discriminant vanishes below a singular
  point.
* `WeierstrassCurve.Affine.CoordinateRing.isRegularLocalRing_atPrime_of_evalEval_notMem_sq`: the
  local ring at a point `(x, y)` of the fibre over `p` is regular if `F(x, y)` is not in the square
  of the maximal ideal of `R_p`.
* `WeierstrassCurve.Affine.evalEval_notMem_sq_of_Δ_notMem_sq`: at a singular point `(x, y)` of the
  reduction modulo `I`, the value `F(x, y)` does not lie in `I²` if `I²` does not contain the
  discriminant.
* `WeierstrassCurve.Affine.exists_isSingular_of_Δ_notMem_sq`: if a maximal ideal `p` contains the
  discriminant but `p²` does not, the reduction modulo `p` has a rational singular point.

## References

* [J. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*][silverman1994], IV.9,
  Step 1 of Tate's algorithm.
* Q. Liu, *Algebraic Geometry and Arithmetic Curves*, Oxford University Press, 2002, 10.2.
-/

public section

open Polynomial IsLocalRing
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
over a regular ring `R` with Weierstrass polynomial `F`, let `P` be a prime ideal of the coordinate
ring containing `X - x` and `Y - y` for some `x, y ∈ R`, and let `p = P ∩ R`. If `F(x, y)` does not
lie in the square of the maximal ideal of `R_p`, then the local ring at `P` is regular. The point
may be singular in its fibre. -/
theorem isRegularLocalRing_atPrime_of_evalEval_notMem_sq [IsRegularRing R] [P.IsPrime] {x y : R}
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
  -- so evaluation induces a local homomorphism of the local rings, which sends `F` to `F(x, y)`
  let φ := Localization.localRingHom _ _ (evalEvalRingHom x y) hQ
  refine Ideal.isRegularLocalRing_localization_of_notMem_sq (f := W.polynomial) P' fun hF ↦ hxy ?_
  have h := Ideal.mem_map_of_mem φ hF
  rw [Ideal.map_pow, Localization.localRingHom_to_map, coe_evalEvalRingHom] at h
  have hφ : IsLocalHom φ := Localization.isLocalHom_localRingHom ..
  exact Ideal.pow_right_mono (((local_hom_tfae φ).out 1 3).mp hφ) 2 h

end CoordinateRing

variable {W}

/-- **The discriminant detects regularity.** If `(x, y)` reduces to a singular point modulo an ideal
`I` whose square does not contain the discriminant, then `I²` does not contain the value `F(x, y)`
of the Weierstrass polynomial. -/
theorem evalEval_notMem_sq_of_Δ_notMem_sq {I : Ideal R} {x y : R}
    (h : (W.map (Ideal.Quotient.mk I)).toAffine.IsSingular (Ideal.Quotient.mk I x)
      (Ideal.Quotient.mk I y)) (hΔ : W.Δ ∉ I ^ 2) : W.polynomial.evalEval x y ∉ I ^ 2 := by
  -- otherwise `(x, y)` solves the equation modulo `I ^ 2`, with partial derivatives in `I`
  refine fun hF ↦ hΔ ?_
  obtain ⟨-, hX, hY⟩ := (isSingular_iff' _ _ _).mp h
  rw [← evalEval_polynomialX] at hX
  rw [← evalEval_polynomialY] at hY
  rw [map_polynomialX, map_mapRingHom_evalEval, Ideal.Quotient.eq_zero_iff_mem] at hX
  rw [map_polynomialY, map_mapRingHom_evalEval, Ideal.Quotient.eq_zero_iff_mem] at hY
  have := Δ_mem_sq_of_equation (W.map (Ideal.Quotient.mk (I ^ 2)))
    (I := I.map (Ideal.Quotient.mk (I ^ 2))) (x := Ideal.Quotient.mk _ x)
    (y := Ideal.Quotient.mk _ y)
    (by rwa [Equation, map_polynomial, map_mapRingHom_evalEval, Ideal.Quotient.eq_zero_iff_mem])
    (by rw [map_polynomialX, map_mapRingHom_evalEval]; exact Ideal.mem_map_of_mem _ hX)
    (by rw [map_polynomialY, map_mapRingHom_evalEval]; exact Ideal.mem_map_of_mem _ hY)
  rwa [← Ideal.map_pow, Ideal.map_quotient_self, Ideal.mem_bot, map_Δ,
    Ideal.Quotient.eq_zero_iff_mem] at this

/-- **A simple zero of the discriminant is a node, whose reduction is rational.** If a maximal ideal
`p` contains the discriminant and `p²` does not, then the reduction of `W` modulo `p` has a singular
point with coordinates in the residue field `R ⧸ p`, which need not be perfect. -/
theorem exists_isSingular_of_Δ_notMem_sq {p : Ideal R} [p.IsMaximal] (hΔ : W.Δ ∈ p)
    (hΔ2 : W.Δ ∉ p ^ 2) : ∃ x y : R, (W.map (Ideal.Quotient.mk p)).toAffine.IsSingular
      (Ideal.Quotient.mk p x) (Ideal.Quotient.mk p y) := by
  have hc₄ : W.c₄ ∉ p := fun hc₄ ↦ by
    obtain ⟨s, hs, hsΔ⟩ := W.exists_notMem_mul_Δ_mem_sq_of_c₄_mem hc₄ hΔ
    -- `s` is invertible modulo `p ^ 2`
    obtain ⟨t, i, hi, hti⟩ := Ideal.IsMaximal.exists_inv_pow p hs 2
    refine hΔ2 ?_
    rw [show W.Δ = t * (s * W.Δ) + W.Δ * i by linear_combination -W.Δ * hti]
    exact add_mem (Ideal.mul_mem_left _ _ hsΔ) (Ideal.mul_mem_left _ _ hi)
  let := Ideal.Quotient.field p
  obtain ⟨x, y, h⟩ := exists_isSingular_of_Δ_eq_zero_of_c₄_ne_zero (W.map (Ideal.Quotient.mk p))
    (by rwa [map_Δ, Ideal.Quotient.eq_zero_iff_mem])
    (by rwa [map_c₄, Ne, Ideal.Quotient.eq_zero_iff_mem])
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨x, y, h⟩

end WeierstrassCurve.Affine
