/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Star.StarProjection
public import Mathlib.Algebra.Star.Subalgebra

/-!
# Minimal and minimal central projections in `⋆`-subalgebras

In any `⋆`-subalgebra `𝒜` of a `⋆`-algebra `A` over a commutative star semiring `R`:

* a nonzero star projection `f ∈ 𝒜` is *minimal* (`StarSubalgebra.IsMinimalProjection`) when its
  only star subprojections in `𝒜` are `0` and `f`;
* a nonzero central star projection `e ∈ 𝒜` is *minimal central*
  (`StarSubalgebra.IsMinimalCentralProjection`) when its only central star subprojections in `𝒜`
  are `0` and `e`.

## Main definitions

* `StarSubalgebra.IsMinimalProjection`: minimal nonzero star projection in a `⋆`-subalgebra.
* `StarSubalgebra.IsMinimalCentralProjection`: minimal nonzero central star projection in a
  `⋆`-subalgebra.
-/

public section

namespace StarSubalgebra

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A]
  [Algebra R A] [StarModule R A]

/-- A nonzero star projection `f ∈ 𝒜` is **minimal** if its only star subprojections in `𝒜` are
`0` and `f`. -/
structure IsMinimalProjection (𝒜 : StarSubalgebra R A) (f : A) : Prop where
  /-- `f` belongs to `𝒜`. -/
  mem : f ∈ 𝒜
  /-- `f` is a star projection. -/
  isStarProjection : IsStarProjection f
  /-- `f` is nonzero. -/
  ne_zero : f ≠ 0
  /-- Every star subprojection of `f` in `𝒜` is `0` or `f`. -/
  eq_zero_or_eq : ∀ q ∈ 𝒜, IsStarProjection q → q * f = q → q = 0 ∨ q = f

/-- A nonzero central star projection `e ∈ 𝒜` is **minimal central** if its only central star
subprojections in `𝒜` are `0` and `e`. -/
structure IsMinimalCentralProjection (𝒜 : StarSubalgebra R A) (e : A) : Prop where
  /-- `e` belongs to `𝒜`. -/
  mem : e ∈ 𝒜
  /-- `e` is a star projection. -/
  isStarProjection : IsStarProjection e
  /-- `e` is nonzero. -/
  ne_zero : e ≠ 0
  /-- `e` commutes with every element of `𝒜`. -/
  commute : ∀ a ∈ 𝒜, Commute e a
  /-- Every central star subprojection of `e` in `𝒜` is `0` or `e`. -/
  eq_zero_or_eq :
    ∀ q ∈ 𝒜, IsStarProjection q → (∀ a ∈ 𝒜, Commute q a) → q * e = q → q = 0 ∨ q = e

end StarSubalgebra
