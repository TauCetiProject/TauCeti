/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.BaseChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Trace
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Rational

/-!
# Heights of traces and of normalised averages of Galois orbits

Let `W` be an elliptic curve, `K` a field with admissible absolute values over which `W` is
defined, and `L/K` a finite Galois extension of degree `h = [L : K]`. A point `P ∈ W(L)` has a
trace `Tr_{L/K}(P) ∈ W(K)` and a normalised average `Av(P) = (1 / h) ⊗ Tr_{L/K}(P)` in the
rational Mordell–Weil space `ℚ ⊗[ℤ] W(K)`. Since the canonical height on that space is quadratic,

`canonicalHeightRat (Av(P)) = canonicalHeight (Tr_{L/K}(P)) / h ^ 2`,

and the Néron–Tate pairing of two averages is that of the two traces divided by `h ^ 2`. A height
formula written with averages, as for averaged Heegner points, and one written with traces thus
differ by `h ^ 2`.

## Main results

* `WeierstrassCurve.Affine.canonicalHeightRat_average`: the height of `Av(P)` is that of
  `Tr_{L/K}(P)` divided by `h ^ 2`.
* `WeierstrassCurve.Affine.neronTatePairingRat_average`: the same factor relates the pairing of
  two averages to the pairing of their traces.

## References

* L. Cai, J. Shu, Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra Number
  Theory 8 (2014), no. 10, 2523–2572, §1.
-/

public section

open scoped TensorProduct WeierstrassCurve.Affine

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] {W : WeierstrassCurve R} [W.IsElliptic] {K L : Type*} [Field K]
  [Field L] [DecidableEq K] [DecidableEq L] [Algebra R K] [Algebra R L] [Algebra K L]
  [IsScalarTower R K L] [FiniteDimensional K L] [IsGalois K L] [Height.AdmissibleAbsValues K]

/-- **The height of the normalised average of a Galois orbit** is the height of its trace divided
by the square of the degree `[L : K]`. -/
theorem canonicalHeightRat_average (P : (W⁄L).toAffine.Point) :
    canonicalHeightRat (W⁄K).toAffine (Point.average K L P) =
      (Point.trace K L P).canonicalHeight / Module.finrank K L ^ 2 := by
  rw [Point.average_apply, canonicalHeightRat_tmul]
  push_cast
  ring

/-- **The pairing of two normalised averages** is the pairing of their traces divided by the
square of the degree. -/
theorem neronTatePairingRat_average (P Q : (W⁄L).toAffine.Point) :
    neronTatePairingRat (W⁄K).toAffine (Point.average K L P) (Point.average K L Q) =
      neronTatePairing (W⁄K).toAffine (Point.trace K L P) (Point.trace K L Q) /
        Module.finrank K L ^ 2 := by
  rw [Point.average_apply, Point.average_apply, neronTatePairingRat_tmul]
  push_cast
  ring

end WeierstrassCurve.Affine
