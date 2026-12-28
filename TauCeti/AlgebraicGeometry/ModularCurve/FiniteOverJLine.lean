/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.YFull
public import TauCeti.AlgebraicGeometry.ModularCurve.YMu
public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
public import TauCeti.AlgebraicGeometry.ModularCurve.JLine
import TauCeti.AlgebraicGeometry.ModularCurve.CoarseModuli.FiniteOverJLine

/-!
# Modular curves are finite over the `j`-line

Let `R` be a ring in which `N` is invertible. The modular curves `Y₁(N)` and `Y_μ(N)`, for `N ≥ 4`,
and `Y_full(N)`, for `N ≥ 3`, carry a universal elliptic curve, whose `j`-invariant is a morphism to
the affine line `Spec R[X]`. This morphism is finite: each of the curves is a fine moduli scheme for
a moduli problem which is finite over `Ell/R`, so that
`TauCeti.AlgebraicGeometry.ModuliProblem.isFinite_toJLine_of_representableBy` applies. For example,
the affine modular curves over `ℤ[1/N]` are finite over `Spec ℤ[1/N][j]`.

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.isFinite_toJLine_yOne`,
  `TauCeti.AlgebraicGeometry.EllObj.isFinite_toJLine_yFull` and
  `TauCeti.AlgebraicGeometry.EllObj.isFinite_toJLine_yMu`: the modular curves `Y₁(N)`, `Y_full(N)`
  and `Y_μ(N)` are finite over the `j`-line.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, 8.2.2.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.EllObj

open ModuliProblem

variable {R : Type u} [CommRing R] {N : ℕ} [NeZero N]
  (hN : ∀ b : Spec (.of R), (N : (Spec (.of R)).residueField b) ≠ 0)

include hN

/-- **`Y₁(N)` is finite over the `j`-line**, for `N ≥ 4` invertible in `R`. -/
theorem isFinite_toJLine_yOne (h4 : 4 ≤ N) :
    IsFinite ((yOne (Spec (.of R)) N).curve.toJLine (yOne (Spec (.of R)) N).structureMap) :=
  isFinite_toJLine_of_representableBy (gammaOneNaiveRepresentableBy h4) _
    (hasProperty_isFinite_gammaOneNaiveRelRepData hN)

/-- **`Y_full(N)` is finite over the `j`-line**, for `N ≥ 3` invertible in `R`. -/
theorem isFinite_toJLine_yFull (h3 : 3 ≤ N) :
    IsFinite ((yFull (Spec (.of R)) N h3).curve.toJLine (yFull (Spec (.of R)) N h3).structureMap) :=
  isFinite_toJLine_of_representableBy (gammaNaiveRepresentableBy _ h3) _
    (hasProperty_isFinite_gammaNaiveRelRepData hN)

/-- **`Y_μ(N)` is finite over the `j`-line**, for `N ≥ 4` invertible in `R`. -/
theorem isFinite_toJLine_yMu (h4 : 4 ≤ N) :
    IsFinite ((yMu hN h4).curve.toJLine (yMu hN h4).structureMap) :=
  isFinite_toJLine_of_representableBy (multiplicativeLevelRepresentableByYMu hN h4) _
    (hasProperty_isFinite_multiplicativeLevel hN (multiplicativeLevelRelRepData hN))

end TauCeti.AlgebraicGeometry.EllObj
