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
(`TauCeti.LocalCoefficientSystem.pullback_additive`), preserves finite limits and colimits
(`TauCeti.LocalCoefficientSystem.pullback_preservesFiniteLimits`,
`TauCeti.LocalCoefficientSystem.pullback_preservesFiniteColimits`), and hence preserves
short exact sequences (`CategoryTheory.ShortComplex.ShortExact.map_pullback`). This lets one
compare the coefficient long exact sequence of a short exact sequence of local systems on `Y` with
that of its pullback to `X`.

## Main results

* `TauCeti.LocalCoefficientSystem.pullback_additive`: pullback of local systems is additive.
* `TauCeti.LocalCoefficientSystem.pullback_preservesFiniteLimits`,
  `TauCeti.LocalCoefficientSystem.pullback_preservesFiniteColimits`: pullback of local systems is
  exact.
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

/-- Pulling back local systems along a continuous map preserves finite limits: it precomposes
with the induced functor of fundamental groupoids, and limits of functors are computed
objectwise. -/
instance pullback_preservesFiniteLimits (f : C(Y, X)) :
    Limits.PreservesFiniteLimits (pullback.{u, w} (R := R) f) :=
  inferInstanceAs <| Limits.PreservesFiniteLimits
    ((Functor.whiskeringLeft _ _ (ModuleCat.{w} R)).obj (FundamentalGroupoid.map f))

/-- Pulling back local systems along a continuous map preserves finite colimits: it precomposes
with the induced functor of fundamental groupoids, and colimits of functors are computed
objectwise. -/
instance pullback_preservesFiniteColimits (f : C(Y, X)) :
    Limits.PreservesFiniteColimits (pullback.{u, w} (R := R) f) :=
  inferInstanceAs <| Limits.PreservesFiniteColimits
    ((Functor.whiskeringLeft _ _ (ModuleCat.{w} R)).obj (FundamentalGroupoid.map f))

/-- Pulling back along a continuous map preserves short exact sequences of local systems, since
it is exact. -/
lemma _root_.CategoryTheory.ShortComplex.ShortExact.map_pullback (f : C(Y, X))
    {S : ShortComplex (LocalCoefficientSystem.{u, v₁, w} R X)} (hS : S.ShortExact) :
    (S.map (pullback f)).ShortExact :=
  hS.map_of_exact (pullback f)

end TauCeti.LocalCoefficientSystem
