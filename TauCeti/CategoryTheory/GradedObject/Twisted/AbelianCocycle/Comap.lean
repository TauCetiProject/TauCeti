/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.GradedObject.Twisted.AbelianCocycle
public import TauCeti.CategoryTheory.GradedObject.Twisted.Comap

/-!
# Pullback of abelian cocycles

Pulling back both the associator and the braiding along an additive homomorphism
preserves the two hexagons. This is the scalar restriction used by subgroup-supported
braided pointed categories, with no assumption on the associator.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15],
  §8.4, Exercises 8.4.5 and 8.4.6.
-/

public section

namespace TauCeti.GradedObject.AbelianCocycle

variable {I J R : Type*} [AddCommMonoid I] [AddCommMonoid J] [Monoid R]

/-- Pull back the associator and braiding together along an additive homomorphism. -/
@[expose]
def comap (σ : AbelianCocycle J R) (f : I →+ J) : AbelianCocycle I R where
  toTwistingCocycle := σ.toTwistingCocycle.comap f
  c i j := σ.c (f i) (f j)
  hexagon_forward i j l := by
    simpa only [TwistingCocycle.comap_ω, map_add] using σ.hexagon_forward (f i) (f j) (f l)
  hexagon_reverse i j l := by
    simpa only [TwistingCocycle.comap_ω, map_add] using σ.hexagon_reverse (f i) (f j) (f l)

/-- Pulling back an abelian cocycle pulls back its underlying associator cocycle. -/
@[simp]
theorem comap_toTwistingCocycle (σ : AbelianCocycle J R) (f : I →+ J) :
    (σ.comap f).toTwistingCocycle = σ.toTwistingCocycle.comap f := rfl

/-- The braiding of the pullback is the original braiding on the image degrees. -/
@[simp]
theorem comap_c (σ : AbelianCocycle J R) (f : I →+ J) (i j : I) :
    (σ.comap f).c i j = σ.c (f i) (f j) := rfl


end TauCeti.GradedObject.AbelianCocycle
