/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Trace
public import TauCeti.AlgebraicGeometry.EllipticCurve.CanonicalHeight.Rational

/-!
# Heights of Galois traces and averages

Let `L/K` be a finite Galois extension of degree `h`, and `P` a point of an elliptic curve over
`L`. The Galois trace `Tr(P)` is a point of `W(K)`, and the normalised average
`Av(P) = (1 / h) ⊗ Tr(P)` lies in the rational Mordell–Weil space `ℚ ⊗[ℤ] W(K)`. Since the
canonical height `h_x` on `ℚ ⊗[ℤ] W(K)` is quadratic in the rational scalar,

`h_x(Av(P)) = h_x(Tr(P)) / h²`,

and the Néron–Tate pairing of two averages is the pairing of the two traces divided by `h²`. Both
sides are heights over `K`. So a height formula written with traces, such as the explicit
Gross–Zagier formula of Cai–Shu–Tian for `P_K(f) = Tr_{H/K} f(P)`, and the same formula written
with averages differ by the factor `h²`.

## Main results

* `WeierstrassCurve.Affine.neronTatePairingRat_average`: `⟨Av(P), Av(Q)⟩ = ⟨Tr(P), Tr(Q)⟩ / h²`.
* `WeierstrassCurve.Affine.canonicalHeightRat_average`: `h_x(Av(P)) = h_x(Tr(P)) / h²`.

## References

* L. Cai, J. Shu, Y. Tian, *Explicit Gross–Zagier and Waldspurger formulae*, Algebra Number
  Theory 8 (2014), no. 10, 2523–2572, §1.
-/

public section

open scoped WeierstrassCurve.Affine
open Module

namespace WeierstrassCurve.Affine

variable {R : Type*} [CommRing R] (K L : Type*) [Field K] [Field L] [Algebra R K] [Algebra R L]
  [Algebra K L] [IsScalarTower R K L] [DecidableEq K] [DecidableEq L] [FiniteDimensional K L]
  [IsGalois K L] [Height.AdmissibleAbsValues K] {W : WeierstrassCurve R} [(W⁄K).IsElliptic]

/-- **The pairing of two Galois averages is the pairing of their traces divided by `[L : K]²`.** -/
theorem neronTatePairingRat_average (P Q : (W⁄L).toAffine.Point) :
    neronTatePairingRat (W⁄K).toAffine (Point.average K L P) (Point.average K L Q) =
      neronTatePairing (W⁄K).toAffine (Point.trace K L P) (Point.trace K L Q) /
        finrank K L ^ 2 := by
  rw [Point.average_apply, Point.average_apply, neronTatePairingRat_tmul]
  push_cast
  ring

/-- **The height of a Galois average is the height of the trace divided by `[L : K]²`.** -/
theorem canonicalHeightRat_average (P : (W⁄L).toAffine.Point) :
    canonicalHeightRat (W⁄K).toAffine (Point.average K L P) =
      (Point.trace K L P).canonicalHeight / finrank K L ^ 2 := by
  rw [← neronTatePairingRat_self, neronTatePairingRat_average, neronTatePairing_self]

end WeierstrassCurve.Affine

end
