/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-!
# Quasi-separated morphisms

Pulling back a quasi-separated morphism along a map from a quasi-separated scheme
gives a quasi-separated total space.
-/

public section

open CategoryTheory Limits

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- The pullback of a quasi-separated morphism `f` along a morphism from a quasi-separated
scheme `T` is quasi-separated. -/
instance quasiSeparatedSpace_pullback {T X S : Scheme.{u}}
    (g : T ⟶ S) (f : X ⟶ S) [QuasiSeparatedSpace T] [QuasiSeparated f] :
    QuasiSeparatedSpace ↥(pullback g f) :=
  quasiSeparatedSpace_of_quasiSeparated (pullback.fst g f)

end TauCeti.AlgebraicGeometry
