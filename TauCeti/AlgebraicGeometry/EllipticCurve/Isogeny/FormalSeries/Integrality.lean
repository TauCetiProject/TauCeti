/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree

/-!
# Integrality of the differential scalar of an endomorphism

The degree and dual-isogeny relation imply that the scalar by which an elliptic-curve
endomorphism acts on the invariant differential is integral over the integers
(`WeierstrassCurve.isIntegral_differentialScalar`).

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.6.
-/

public section

open TauCeti.Isogeny

namespace WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- The differential scalar of any endomorphism is integral over `ℤ`. In characteristic zero
it is an algebraic integer. -/
theorem isIntegral_differentialScalar (f : Hom W.toAffine W.toAffine) :
    IsIntegral ℤ f.differentialScalar := by
  let t := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) f 1
  refine ⟨Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + Polynomial.C (f.degree : ℤ),
    by monicity!, ?_⟩
  have h := congrArg (endDifferentialRingHom W) (Hom.mul_self_eq_polar_smul_sub_degree f)
  rw [_root_.map_mul, _root_.map_sub, _root_.map_zsmul, _root_.map_zsmul, _root_.map_one] at h
  simp only [WeierstrassCurve.endDifferentialRingHom_apply, zsmul_eq_mul, mul_one] at h
  dsimp only [t]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
  simp only [algebraMap_int_eq, Int.coe_castRingHom]
  linear_combination h

end WeierstrassCurve
