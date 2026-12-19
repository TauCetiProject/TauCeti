/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.LocalCoefficient
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

/-!
# Pullback of local systems is exact

Pulling back local coefficient systems along a continuous map `f : X → Y` precomposes with the
induced functor of fundamental groupoids. Precomposition is computed objectwise, so it is additive
(`TauCeti.LocalCoefficientSystem.pullback_additive`) and preserves short exact sequences
(`CategoryTheory.ShortComplex.ShortExact.map_pullback`). This lets one compare the coefficient
long exact sequence of a short exact sequence of local systems on `Y` with that of its pullback
to `X`.

## Main results

* `TauCeti.LocalCoefficientSystem.pullback_additive`: pullback of local systems is additive.
* `CategoryTheory.ShortComplex.ShortExact.map_pullback`: pullback preserves short exact sequences
  of local systems.
-/

public section

open CategoryTheory

universe u w v₁ v₂

namespace TauCeti.LocalCoefficientSystem

variable {R : Type u} [Ring R] {X : TopCat.{v₁}} {Y : TopCat.{v₂}}

/-- Pulling back local systems along a continuous map is additive: it precomposes with the induced
functor of fundamental groupoids. -/
instance pullback_additive (f : C(Y, X)) :
    (pullback.{u, w} (R := R) f).Additive :=
  inferInstanceAs
    ((Functor.whiskeringLeft _ _ (ModuleCat.{w} R)).obj (FundamentalGroupoid.map f)).Additive

/-- Pulling back along a continuous map preserves short exact sequences of local systems: it
precomposes with the induced functor of fundamental groupoids, which is exact. -/
lemma _root_.CategoryTheory.ShortComplex.ShortExact.map_pullback (f : C(Y, X))
    {S : ShortComplex (LocalCoefficientSystem.{u, v₁, w} R X)} (hS : S.ShortExact) :
    (S.map (pullback f)).ShortExact :=
  -- `pullback f` is this whiskering functor by definition; the exactness instances are found for
  -- the whiskering, so it is named explicitly rather than inferred from the goal.
  have h := hS.map_of_exact ((Functor.whiskeringLeft _ _ _).obj (FundamentalGroupoid.map f))
  h

end TauCeti.LocalCoefficientSystem
