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
# Relative dimension and affine spaces

The affine line `𝔸(σ; X) ⟶ X`, for a type `σ` with one element, has pure relative dimension one
(`TauCeti.AlgebraicGeometry.pureRelativeDimension_one_affineSpace`), being smooth of that relative
dimension. The relative dimension is stated as `1` rather than `Nat.card σ`, so that instance
search finds it for the affine line.

The map `𝔸(σ; X) ⟶ 𝔸(σ; Y)` induced by a morphism `f : X ⟶ Y` locally of finite type is a base
change of `f`, so it inherits a bound on the relative dimension, and pure relative dimension.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry

/-- The affine line over `X` has pure relative dimension one. -/
instance pureRelativeDimension_one_affineSpace (σ : Type u) [Unique σ] (X : Scheme.{u}) :
    PureRelativeDimension 1 (𝔸(σ; X) ↘ X) :=
  haveI := AffineSpace.smoothOfRelativeDimension_of_card_eq X (by simp : Nat.card σ = 1)
  inferInstance

variable {d : ℕ} (σ : Type u) {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyOfFiniteType f]

/-- A morphism of relative dimension at most `d` induces such a morphism of affine spaces. -/
instance relativeDimensionLE_affineSpaceMap [RelativeDimensionLE d f] :
    RelativeDimensionLE d (AffineSpace.map σ f) :=
  .of_isPullback (AffineSpace.isPullback_map f).flip

/-- A morphism of pure relative dimension `d` induces such a morphism of affine spaces. -/
instance pureRelativeDimension_affineSpaceMap [PureRelativeDimension d f] :
    PureRelativeDimension d (AffineSpace.map σ f) :=
  .of_isPullback (AffineSpace.isPullback_map f).flip

end TauCeti.AlgebraicGeometry
