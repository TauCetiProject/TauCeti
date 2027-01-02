/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.KrullDimension

/-!
# Heights of primes and Krull dimension on an affine chart

On an affine open `U` of a scheme `X`, a point `x ∈ U` corresponds to the prime
`hU.primeIdealOf x` of `Γ(X, U)`. Its height is the coheight of `x` in `X`
(`AlgebraicGeometry.IsAffineOpen.height_primeIdealOf`): the open immersion `Spec Γ(X, U) ⟶ X`
preserves coheights, and on a spectrum the coheight of a point is the height of its prime. This is
how a statement about the codimension of points of a scheme is reduced to a statement about
heights of primes on an affine chart.

In the same way, `Γ(X, U)` has Krull dimension at most that of `X`
(`AlgebraicGeometry.IsAffineOpen.ringKrullDim_le_topologicalKrullDim`).
-/

public section

open Order

universe u

namespace AlgebraicGeometry.IsAffineOpen

/-- The height of the prime of `Γ(X, U)` corresponding to a point `x` of an affine open `U` is the
coheight of `x` in `X`. -/
theorem height_primeIdealOf {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) (x : U) :
    (hU.primeIdealOf x).asIdeal.height = coheight (x : X) := by
  rw [idealHeight_eq_coheight Γ(X, U) (hU.primeIdealOf x)]
  exact (coheight_eq_of_isOpenImmersion hU.fromSpec).symm.trans
    (congrArg coheight (hU.fromSpec_primeIdealOf x))

/-- The ring of functions on an affine open of a scheme `X` has Krull dimension at most the
dimension of `X`. -/
theorem ringKrullDim_le_topologicalKrullDim {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) :
    ringKrullDim Γ(X, U) ≤ topologicalKrullDim X := by
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  -- The underlying space of `Spec R` is `PrimeSpectrum R` by definition.
  exact hU.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le

end AlgebraicGeometry.IsAffineOpen
