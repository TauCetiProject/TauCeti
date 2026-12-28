/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.QuadraticAlgebra.Basic
public import TauCeti.Algebra.Ring.Semireal
public import TauCeti.AlgebraicGeometry.EllipticCurve.CurveX3SubX
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.RationalEndomorphism

/-!
# Examples of differential scalars of endomorphisms

Checks on differential scalars of endomorphisms:

* For any elliptic curve over `ℚ`, the differential scalars of `0`, `1` and `-2` are the
  expected integers, and `-2` has degree `4`.

For the curve `y² = x³ - x`:

* Over `ℚ(i)`, the Gaussian endomorphism has differential scalar `i`, so it is not
  multiplication by an integer.
* The Gaussian endomorphism over `ℚ(i)` is not the base change of an endomorphism over `ℚ`.
* The curve `y² = x³ - x` has geometric complex multiplication, but every endomorphism defined
  over `ℚ` is an integer.
-/

public section

namespace TauCeti.Examples.RationalEndomorphism

section Examples

open TauCeti.CurveX3SubX TauCeti.Isogeny
open TauCeti.Isogeny.Hom

variable (W : WeierstrassCurve.Affine ℚ) [W.IsElliptic]

example : (0 : Hom W W).differentialScalar = 0 := by simp

example : (1 : Hom W W).differentialScalar = 1 := by simp

example : ((-2 : ℤ) : Hom W W).differentialScalar = -2 := by
  rw [W.differentialScalar_intCast]
  norm_num

example : ((-2 : ℤ) : Hom W W).degree = 4 := by
  rw [W.degree_intCast]
  norm_num

/-- Over `ℚ(i)`, the Gaussian endomorphism of `y² = x³ - x` has differential scalar `i`. -/
example :
    ((CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine.gaussianIntCMAction (by simp)
        (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-1) 0)
        QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero Zsqrtd.sqrtd :
      Hom (CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine
        (CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine).differentialScalar =
      (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-1) 0) :=
  (CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine
    |>.differentialScalar_gaussianIntCMAction_sqrtd (by simp)
      QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero

/-- Over `ℚ(i)`, the Gaussian endomorphism of `y² = x³ - x` is not multiplication by an
integer. -/
example :
    ((CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine.gaussianIntCMAction (by simp)
        (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-1) 0)
        QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero Zsqrtd.sqrtd :
      Hom (CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine
        (CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine) ∉
      Set.range (Int.cast :
        ℤ → Hom (CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine
          (CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine) := by
  rintro ⟨n, hn⟩
  have hscalar := congrArg (differentialScalar :
    Hom (CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine
        (CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine →
      QuadraticAlgebra ℚ (-1) 0) hn
  rw [(CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine
      |>.differentialScalar_gaussianIntCMAction_sqrtd (by simp)
        QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero,
    (CurveX3SubX.curve (QuadraticAlgebra ℚ (-1) 0)).toAffine.differentialScalar_intCast]
    at hscalar
  exact QuadraticAlgebra.omega_notMem_range_algebraMap (R := ℚ) (-1) 0
    ⟨(n : ℚ), by simpa using hscalar⟩

/-- The Gaussian endomorphism of `y² = x³ - x` over `ℚ(i)` is not the base change of an
endomorphism over `ℚ`. -/
example :
    ¬ ∃ f : Hom (CurveX3SubX.curve ℚ).toAffine (CurveX3SubX.curve ℚ).toAffine,
      f.map (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0)) =
        ((((CurveX3SubX.curve ℚ).map
            (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0))).toAffine.gaussianIntCMAction (by simp)
          (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-1) 0)
          QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero Zsqrtd.sqrtd :
            Hom (((CurveX3SubX.curve ℚ).map
              (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0))).toAffine)
              (((CurveX3SubX.curve ℚ).map
              (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0))).toAffine))) := by
  rintro ⟨f, hf⟩
  let curveQI := ((CurveX3SubX.curve ℚ).map
    (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0))).toAffine
  change f.map (algebraMap ℚ (QuadraticAlgebra ℚ (-1) 0)) =
    (curveQI.gaussianIntCMAction (by simp [curveQI])
      (QuadraticAlgebra.omega : QuadraticAlgebra ℚ (-1) 0)
      QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero Zsqrtd.sqrtd :
        Hom curveQI curveQI) at hf
  have hscalar := congrArg (differentialScalar :
    Hom curveQI curveQI → QuadraticAlgebra ℚ (-1) 0) hf
  rw [differentialScalar_map,
    curveQI.differentialScalar_gaussianIntCMAction_sqrtd (by simp [curveQI])
      QuadraticAlgebra.omega_sq_eq_neg_one_neg_one_zero] at hscalar
  exact QuadraticAlgebra.omega_notMem_range_algebraMap (R := ℚ) (-1) 0
    ⟨f.differentialScalar, hscalar⟩

/-- `y² = x³ - x` has geometric complex multiplication, but every endomorphism defined over `ℚ`
is an integer. -/
example :
    (CurveX3SubX.curve ℚ).HasGeometricCM ∧
      Function.Bijective (Int.castRingHom (Hom (CurveX3SubX.curve ℚ).toAffine
        (CurveX3SubX.curve ℚ).toAffine)) := by
  constructor
  · exact (CurveX3SubX.curve ℚ).hasGeometricCM_of_a₆_eq_zero (CurveX3SubX.curve_a₆ ℚ)
  · exact WeierstrassCurve.intCastRingHom_bijective_of_isFormallyReal _

end Examples

end TauCeti.Examples.RationalEndomorphism

end
