/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Coalgebra.Subcomodule.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.SimpleModule.Rank

/-!
# The dimension of a subcomodule

A bundled subcomodule and its carrier submodule `TauCeti.Subcomodule.toSubmodule` have the same
underlying type, so they have the same `Module.finrank`. Dimension counts over subcomodules pass
through this definitional equality to reach linear-algebra dimension lemmas stated for `Submodule`.

## Main results

* `TauCeti.Subcomodule.finrank_toSubmodule`: a subcomodule has the `Module.finrank` of its carrier
  submodule.
* `TauCeti.Subcomodule.isAtom_of_finrank_eq_one`: over a field, a one-dimensional subcomodule is
  minimal among the nonzero subcomodules.
* `TauCeti.Subcomodule.isSimpleOrder_of_finrank_eq_one`: a one-dimensional comodule over a field is
  simple.
-/

public section

namespace TauCeti.Subcomodule

variable {R C M : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M]

/-- The type underlying a bundled subcomodule is the type underlying its carrier submodule, so the
two have the same `Module.finrank`. -/
@[simp]
theorem finrank_toSubmodule (N : Subcomodule R C M) :
    Module.finrank R N.toSubmodule = Module.finrank R N :=
  rfl

/-- Over a field, a one-dimensional subcomodule is minimal among the nonzero subcomodules. -/
theorem isAtom_of_finrank_eq_one {k C M : Type*} [Field k] [AddCommMonoid C] [Module k C]
    [Coalgebra k C] [AddCommGroup M] [Module k M] [Comodule k C M] {N : Subcomodule k C M}
    (h : Module.finrank k N = 1) : IsAtom N :=
  isAtom_of_isAtom_toSubmodule (Submodule.isAtom_iff_finrank_eq_one.mpr h)

/-- A one-dimensional comodule over a field is simple, whatever the coalgebra and the coaction. -/
theorem isSimpleOrder_of_finrank_eq_one {k C M : Type*} [Field k] [AddCommMonoid C] [Module k C]
    [Coalgebra k C] [AddCommGroup M] [Module k M] [Comodule k C M]
    (h : Module.finrank k M = 1) : IsSimpleOrder (Subcomodule k C M) := by
  have : IsSimpleModule k M := isSimpleModule_iff_finrank_eq_one.mpr h
  have : Nontrivial (Subcomodule k C M) := nontrivial_iff.mpr (IsSimpleModule.nontrivial k M)
  exact ⟨fun N ↦ (eq_bot_or_eq_top N.toSubmodule).imp toSubmodule_eq_bot.mp toSubmodule_eq_top.mp⟩

end TauCeti.Subcomodule
