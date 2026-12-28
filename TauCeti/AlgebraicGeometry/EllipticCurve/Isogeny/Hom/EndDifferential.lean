/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.InvariantDifferential

/-!
# The endomorphism ring acting on the invariant differential

An endomorphism `f` of an elliptic curve over a field acts on the invariant differential line by
the scalar `f.differentialScalar`. This file bundles that scalar as a ring homomorphism
`WeierstrassCurve.endDifferentialRingHom` and records its values on integer and natural-number
endomorphisms.

## Main definitions

* `WeierstrassCurve.endDifferentialRingHom`: the differential scalar as a ring homomorphism.

## Main results

* `WeierstrassCurve.endDifferentialRingHom_apply`: its underlying function is `differentialScalar`.
* `WeierstrassCurve.Affine.differentialScalar_intCast` and
  `WeierstrassCurve.Affine.differentialScalar_natCast`: multiplication by an integer or a natural
  number has differential scalar that number.
* `WeierstrassCurve.Affine.differentialScalar_eq_intCast_iff`: over a characteristic-zero field,
  an endomorphism has differential scalar `n` exactly when it is multiplication by `n`.

## References

* [J. H. Silverman, *The Arithmetic of Elliptic Curves*][silverman2009], III.5 and III.6.2.
-/

public section

open TauCeti.Isogeny WeierstrassCurve.Affine

namespace WeierstrassCurve

variable {F : Type*} [Field F] (W : WeierstrassCurve F) [W.IsElliptic]

/-- The action of an elliptic-curve endomorphism on the invariant differential line, as a
ring homomorphism to the ground field. Its underlying function is `differentialScalar`, which
equals the linear coefficient of the induced formal series
(`Hom.differentialScalar_eq_coeff_one_formalSeries`). -/
noncomputable def endDifferentialRingHom : Hom W.toAffine W.toAffine →+* F where
  toFun := Hom.differentialScalar
  map_zero' := Hom.differentialScalar_zero
  map_one' := by simp
  map_add' := Hom.differentialScalar_add
  map_mul' f g := by
    rw [Hom.mul_def, Hom.differentialScalar_comp]

/-- The underlying function of `endDifferentialRingHom` is `differentialScalar`. -/
@[simp]
theorem endDifferentialRingHom_apply (f : Hom W.toAffine W.toAffine) :
    endDifferentialRingHom W f = f.differentialScalar := (rfl)

end WeierstrassCurve

namespace WeierstrassCurve.Affine

variable {F : Type*} [Field F]

/-- The differential scalar of multiplication by an integer is that integer. -/
@[simp]
theorem differentialScalar_intCast (W : WeierstrassCurve.Affine F) [W.IsElliptic] (n : ℤ) :
    ((n : TauCeti.Isogeny.Hom W W)).differentialScalar = (n : F) := by
  rw [← WeierstrassCurve.endDifferentialRingHom_apply W (n : TauCeti.Isogeny.Hom W W)]
  exact _root_.map_intCast (WeierstrassCurve.endDifferentialRingHom W) n

/-- The differential scalar of multiplication by a natural number is that natural number. -/
@[simp]
theorem differentialScalar_natCast (W : WeierstrassCurve.Affine F) [W.IsElliptic] (n : ℕ) :
    (((n : ℕ) : TauCeti.Isogeny.Hom W W)).differentialScalar = (n : F) := by
  rw [← WeierstrassCurve.endDifferentialRingHom_apply W ((n : ℕ) : TauCeti.Isogeny.Hom W W)]
  exact _root_.map_natCast (WeierstrassCurve.endDifferentialRingHom W) n

/-- Over a characteristic-zero field, an endomorphism has differential scalar `n` if and only if
it is multiplication by `n`. -/
theorem differentialScalar_eq_intCast_iff [CharZero F] (W : WeierstrassCurve.Affine F)
    [W.IsElliptic] (f : TauCeti.Isogeny.Hom W W) (n : ℤ) :
    f.differentialScalar = (n : F) ↔ f = (n : TauCeti.Isogeny.Hom W W) := by
  rw [← W.differentialScalar_intCast n]
  exact (TauCeti.Isogeny.Hom.differentialScalar_injective (W₁ := W) (W₂ := W)).eq_iff

end WeierstrassCurve.Affine
