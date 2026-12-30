/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
public import TauCeti.RingTheory.Valuation.Center.Basic
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
import TauCeti.RingTheory.Valuation.Discrete.LocalizationAtCenter

/-!
# The centre of the valuation of a local ring at a specialization

Let `v` be a point of an integral scheme `X` whose local ring `𝒪_{X,v}` is a discrete valuation
ring, for instance a point of codimension one of a normal locally Noetherian scheme. At a
specialization `z` of `v`, the valuation of `𝒪_{X,v}` on the function field is centred at the prime
of `𝒪_{X,z}` corresponding to `v`.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.isCenteredAt_valuationSubring_stalk`: the centre of that
  valuation on `𝒪_{X,z}`.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} [IsIntegral X]

/-- For a generization `v` of `z` whose local ring is a discrete valuation ring, the valuation of
`𝒪_{X,v}` on the function field is centred at the prime of `𝒪_{X,z}` corresponding to `v`. -/
theorem isCenteredAt_valuationSubring_stalk {v z : X} (h : v ⤳ z)
    [IsDiscreteValuationRing (X.presheaf.stalk v)] {P : Ideal (X.presheaf.stalk z)}
    (hP : (IsLocalRing.maximalIdeal (X.presheaf.stalk v)).comap
      (X.presheaf.stalkSpecializes h).hom = P) :
    ((IsDiscreteValuationRing.maximalIdeal (X.presheaf.stalk v)).valuation
      X.functionField).valuationSubring.IsCenteredAt P := by
  subst hP
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have : IsScalarTower (X.presheaf.stalk z) (X.presheaf.stalk v) X.functionField :=
    .of_algebraMap_eq fun a ↦ (algebraMap_stalkSpecializes h a).symm
  have := isLocalization_stalkSpecializes h
  exact IsDiscreteValuationRing.isCenteredAt_valuationSubring_valuation_maximalIdeal
    X.functionField _ (X.presheaf.stalk v)

end TauCeti.AlgebraicGeometry.Scheme
