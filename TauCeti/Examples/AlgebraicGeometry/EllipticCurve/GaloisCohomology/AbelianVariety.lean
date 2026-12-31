/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.AbelianVariety

/-!
# Examples: an elliptic curve and its abelian variety

* The point at infinity of an elliptic curve is the zero of its abelian variety.
* `Sha(E/K)` is finite exactly when the classical Tate–Shafarevich group of the abelian variety is.
* A class of `H¹(K, E)` with nonzero restriction to an infinite place, such as that of a curve of
  genus one without points over that completion, does not give a class of the Tate–Shafarevich group
  of the abelian variety.
-/

public section

open TauCeti TauCeti.ContCohomology
open scoped CategoryTheory.MonObj

universe u

namespace TauCeti.Examples.EllipticCurveAbelianVariety

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [W.IsElliptic]

/-- The point at infinity is the zero of the abelian variety. -/
example (L : Type u) [Field L] [Algebra K L] [DecidableEq L] :
    W.toAbelianVarietyPointsEquiv L .zero = 0 :=
  map_zero (W.toAbelianVarietyPointsEquiv L)

variable [NumberField K]

/-- Finiteness of the two Shafarevich–Tate groups is the same statement. -/
example : Finite W.sha ↔ Finite W.toAbelianVariety.classicalSha :=
  W.toAbelianVarietyShaEquiv.toEquiv.finite_iff

/-- A class with nonzero restriction to an infinite place is not in the Tate–Shafarevich group of
the abelian variety. -/
example (w : NumberField.InfinitePlace K)
    (τ : ∀ v : GlobalNumberFields.Place K,
      SeparableClosure K →ₐ[K] SeparableClosure v.Completion)
    {x : H1 (AbsoluteGaloisGroup K) W.PointCoeff} (hx : W.pointRes (τ (.inr w)) x ≠ 0) :
    W.toAbelianVarietyH1Equiv x ∉ W.toAbelianVariety.classicalSha :=
  fun h ↦ hx ((W.mem_sha_iff τ).1 (W.toAbelianVarietyH1Equiv_mem_classicalSha_iff.1 h) _)

end TauCeti.Examples.EllipticCurveAbelianVariety
