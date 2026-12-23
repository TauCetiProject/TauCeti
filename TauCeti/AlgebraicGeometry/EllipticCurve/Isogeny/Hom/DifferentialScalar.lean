/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.FormalSeries.Differential
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree

/-!
# The differential scalar of an endomorphism

The differential scalar of a morphism was introduced in `Isogeny/InvariantDifferential.lean` as the
constant by which it acts on the invariant differential. This file records its compatibility with
base change, the ring structure on endomorphisms, integer multiplication and integrality, without
any hypothesis that the base field is `ℚ`.

Over a characteristic-zero field, an endomorphism is multiplication by an integer exactly when its
differential scalar is that integer
(`WeierstrassCurve.Affine.differentialScalar_eq_intCast_iff`), and the differential scalar of an
endomorphism is integral over `ℤ` because its characteristic polynomial `f² = t f - deg f` has
integer coefficients (Silverman III.6.2).

## Main definitions

* `WeierstrassCurve.Affine.differentialScalarRingHom`: the action of the endomorphism ring on the
  invariant differential line by the differential scalar.

## Main results

* `TauCeti.Isogeny.Hom.differentialScalar_map`: base change commutes with the differential scalar.
* `WeierstrassCurve.Affine.differentialScalarRingHom_apply`: the underlying function of
  `differentialScalarRingHom` is `differentialScalar`.
* `WeierstrassCurve.Affine.differentialScalar_intCast`: multiplication by `n` has differential
  scalar `n`.
* `WeierstrassCurve.Affine.isIntegral_differentialScalar`: the differential scalar of an
  endomorphism is integral over `ℤ`.
* `WeierstrassCurve.Affine.differentialScalar_eq_intCast_iff`: over a characteristic-zero field,
  the differential scalar of an endomorphism is `n` exactly when the endomorphism is `n`.

## References

* [J. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.5 and III.6.2.
-/

public section

open WeierstrassCurve.Affine

namespace TauCeti.Isogeny

namespace Hom

variable {F : Type*} [Field F] {W₁ W₂ : WeierstrassCurve.Affine F}

/-- Base change along a field homomorphism commutes with the differential scalar. -/
@[simp]
theorem differentialScalar_map [W₁.IsElliptic] [W₂.IsElliptic] {K : Type*} [Field K]
    (f : Hom W₁ W₂) (g : F →+* K) :
    (f.map g).differentialScalar = g f.differentialScalar := by
  calc
    (f.map g).differentialScalar
        = PowerSeries.coeff 1 (f.map g).formalSeries :=
          differentialScalar_eq_coeff_one_formalSeries (f.map g)
    _ = PowerSeries.coeff 1 (PowerSeries.map g f.formalSeries) := by
          rw [formalSeries_map]
    _ = g (PowerSeries.coeff 1 f.formalSeries) :=
          PowerSeries.coeff_map g 1 f.formalSeries
    _ = g f.differentialScalar := by
          rw [differentialScalar_eq_coeff_one_formalSeries]

end Hom

end TauCeti.Isogeny

namespace WeierstrassCurve.Affine

open TauCeti.Isogeny

variable {F : Type*} [Field F]

/-- The endomorphism ring acts on the invariant differential line by the differential scalar. -/
noncomputable def differentialScalarRingHom (W : WeierstrassCurve.Affine F) [W.IsElliptic] :
    TauCeti.Isogeny.Hom W W →+* F where
  toFun := TauCeti.Isogeny.Hom.differentialScalar
  map_zero' := TauCeti.Isogeny.Hom.differentialScalar_zero
  map_one' := by simp [TauCeti.Isogeny.Hom.one_def]
  map_add' := TauCeti.Isogeny.Hom.differentialScalar_add
  map_mul' f g := by
    rw [TauCeti.Isogeny.Hom.mul_def, TauCeti.Isogeny.Hom.differentialScalar_comp, mul_comm]

/-- The underlying function of `differentialScalarRingHom` is `differentialScalar`. -/
@[simp]
theorem differentialScalarRingHom_apply (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (f : TauCeti.Isogeny.Hom W W) :
    differentialScalarRingHom W f = f.differentialScalar :=
  (rfl)

/-- The differential scalar of multiplication by an integer is that integer. -/
@[simp]
theorem differentialScalar_intCast (W : WeierstrassCurve.Affine F) [W.IsElliptic] (n : ℤ) :
    ((n : TauCeti.Isogeny.Hom W W)).differentialScalar = (n : F) := by
  rw [← differentialScalarRingHom_apply W (n : TauCeti.Isogeny.Hom W W)]
  exact map_intCast (differentialScalarRingHom W) n

/-- **The differential scalar of an endomorphism is integral over `ℤ`**: the characteristic
polynomial `f² = t f - deg f` has integer coefficients. -/
theorem isIntegral_differentialScalar (W : WeierstrassCurve.Affine F) [W.IsElliptic]
    (f : TauCeti.Isogeny.Hom W W) : IsIntegral ℤ f.differentialScalar := by
  set t : ℤ := QuadraticMap.polar
    (fun h : TauCeti.Isogeny.Hom W W ↦ (h.degree : ℤ)) f 1
  set d : ℤ := (f.degree : ℤ)
  have hrel : f * f = t • f - d • (1 : TauCeti.Isogeny.Hom W W) :=
    TauCeti.Isogeny.Hom.mul_self_eq_polar_smul_sub_degree f
  have hring : f.differentialScalar * f.differentialScalar =
      (t : F) * f.differentialScalar - (d : F) := by
    have h := congrArg (differentialScalarRingHom W) hrel
    simp only [RingHom.map_mul, RingHom.map_sub, zsmul_eq_mul, mul_one,
      map_intCast] at h
    exact h
  refine _root_.IsIntegral.of_sq_add_mul_add_eq_zero (b := -(t : F)) (c := (d : F))
    (isIntegral_intCast t).neg (isIntegral_intCast d) (Commute.all _ _) ?_
  linear_combination hring

/-- Over a characteristic-zero field, an endomorphism has differential scalar `n` if and only if
it is multiplication by `n`. -/
theorem differentialScalar_eq_intCast_iff [CharZero F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (f : TauCeti.Isogeny.Hom W W) (n : ℤ) :
    f.differentialScalar = (n : F) ↔ f = (n : TauCeti.Isogeny.Hom W W) :=
  (TauCeti.Isogeny.Hom.differentialScalar_injective (W₁ := W) (W₂ := W)).eq_iff'
    (differentialScalar_intCast W n)

end WeierstrassCurve.Affine

end
