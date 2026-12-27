/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.ModularCurve.YOne.Basic
import TauCeti.AlgebraicGeometry.ModularCurve.ModuliProblem.Smooth

/-!
# `Y₁(N)` is a smooth curve over a base on which `N ≥ 4` is invertible

Let `N ≥ 4` be invertible on a scheme `B`. The naive moduli problem `[Γ₁(N)]` over `Ell/B` is then
relatively representable and étale, and it is represented by an elliptic curve over the scheme
`Y₁(N)` (`EllObj.yOne B N`). Hence `Y₁(N)` is smooth of relative dimension one over `B`, by the
theorem for every étale moduli problem
(`ModuliProblem.RelRepData.smoothOfRelativeDimension_one_structureMap`).

## Main results

* `TauCeti.AlgebraicGeometry.EllObj.smoothOfRelativeDimension_one_yOne_structureMap`: for `N ≥ 4`
  invertible on `B`, `Y₁(N)` is smooth of relative dimension one over `B`.
* `TauCeti.AlgebraicGeometry.EllObj.smooth_yOne_structureMap`: for `N ≥ 4` invertible on `B`,
  `Y₁(N)` is smooth over `B`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapter 4.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

namespace EllObj

variable (B : Scheme.{u}) (N : ℕ) [NeZero N]

/-- **`Y₁(N)` is a relative curve.** For `N ≥ 4` invertible on `B`, the structure morphism of the
fine moduli scheme `Y₁(N)` to `B` is smooth of relative dimension one: every fibre of `Y₁(N)` over
`B` is a smooth scheme of pure dimension one. For example `Y₁(N)` is a smooth affine curve over
`ℤ[1/N]`. -/
theorem smoothOfRelativeDimension_one_yOne_structureMap
    (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    SmoothOfRelativeDimension 1 (yOne B N).structureMap :=
  ModuliProblem.gammaOneNaiveRelRepData.smoothOfRelativeDimension_one_structureMap
    (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData hN)
    (ModuliProblem.gammaOneNaiveRepresentableBy h4)

/-- **`Y₁(N)` is smooth over `B`.** For `N ≥ 4` invertible on `B`, the structure morphism of the
fine moduli scheme `Y₁(N)` to `B` is smooth; for example `Y₁(N)` is smooth over `ℤ[1/N]`. -/
theorem smooth_yOne_structureMap (hN : ∀ b : B, (N : B.residueField b) ≠ 0) (h4 : 4 ≤ N) :
    Smooth (yOne B N).structureMap :=
  have := smoothOfRelativeDimension_one_yOne_structureMap B N hN h4
  SmoothOfRelativeDimension.smooth 1 _

end EllObj

end TauCeti.AlgebraicGeometry
