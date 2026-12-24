/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.Smooth

/-!
# The relative dimension of the affine line

The affine line `𝔸(σ; X) ⟶ X`, for a type `σ` with one element, has pure relative dimension one
(`TauCeti.AlgebraicGeometry.pureRelativeDimension_one_affineSpace`), being smooth of that relative
dimension. The relative dimension is stated as `1` rather than `Nat.card σ`, so that instance
search finds it for the affine line.
-/

public section

open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- The affine line over `X` has pure relative dimension one. -/
instance pureRelativeDimension_one_affineSpace (σ : Type u) [Unique σ] (X : Scheme.{u}) :
    PureRelativeDimension 1 (𝔸(σ; X) ↘ X) :=
  haveI := AffineSpace.smoothOfRelativeDimension_of_card_eq X (by simp : Nat.card σ = 1)
  inferInstance

end TauCeti.AlgebraicGeometry
