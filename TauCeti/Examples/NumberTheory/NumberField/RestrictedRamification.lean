/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.RestrictedRamification.Basic

/-!
# Checks for the maximal extension unramified outside `S`

* For `S` the set of all finite places, `K_S` is the algebraic closure of `K` in `Ω`
  (`TauCeti.RestrictedRamification.maxUnramifiedOutside_univ`), so `K_S = Ω` for `Ω` algebraic
  over `K`. At the other extreme, `ℚ_∅ = ℚ` by Minkowski's theorem
  (`TauCeti.RestrictedRamification.maxUnramifiedOutside_rat_empty`): a definition of `K_S` that
  ignored ramification would give the algebraic closure of `ℚ` in `Ω` there as well.
-/

public section

open IntermediateField

open scoped NumberField

namespace TauCeti.Examples.RestrictedRamification

open TauCeti.RestrictedRamification

/-- For `S` the set of all finite places of `ℚ`, `K_S` is all of an algebraic closure. -/
example : maxUnramifiedOutside ℚ (AlgebraicClosure ℚ) Set.univ = ⊤ :=
  maxUnramifiedOutside_univ.trans ((algebraicClosure.eq_top_iff _ _).2 inferInstance)

end TauCeti.Examples.RestrictedRamification
