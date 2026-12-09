/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.PadicInt.Basic
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.RepresentationTheory.Induction.TrivialSubgroup

/-!
# Checks for continuous induction from open subgroups

`Ind 1` is the permutation representation on `H\Γ`, of rank `[Γ : H]` for `H` of finite index:
see `TauCeti.ContinuousRep.indTrivialEquiv_ind` and `TauCeti.ContinuousRep.finrank_indV_trivial`.
The checks here show that the construction needs `H` open.

* For the closed subgroup `{0}` of `ℤ_p` (written multiplicatively), every function `ℤ_p → K` is
  `{0}`-equivariant: by `Rep.coindV_bot_eq_top`, Mathlib's algebraic coinduced module
  `Representation.coindV` of the trivial representation is the module of all functions
  `ℤ_p → K`. That module is not finitely generated over a field `K`.
* With values in a discrete nontrivial ring, the indicator of `{0}` on `ℤ_p` is not continuous,
  although equivariance for the trivial subgroup `{0}` holds for every function.
-/

public section

namespace TauCeti.Examples.ContinuousRep

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

/-- For the closed subgroup `{0}` of `ℤ_p`, every function is equivariant: Mathlib's algebraic
coinduced module of the trivial representation is the whole space of functions `ℤ_p → K`. -/
example :
    Representation.coindV (⊥ : Subgroup (Multiplicative ℤ_[p])).subtype
      (Representation.trivial K (⊥ : Subgroup (Multiplicative ℤ_[p])) K) = ⊤ :=
  Rep.coindV_bot_eq_top K (Multiplicative ℤ_[p]) K

/-- The space of functions `ℤ_p → K` is not finitely generated. By `Rep.coindV_bot_eq_top` it is
the module of all `{0}`-equivariant functions. -/
theorem not_finite_pi : ¬Module.Finite K (Multiplicative ℤ_[p] → K) := fun _ ↦ by
  classical
  exact Module.Finite.not_linearIndependent_of_infinite _
    (Pi.linearIndependent_single_one (Multiplicative ℤ_[p]) K)

/-- With values in a discrete nontrivial ring, the indicator of `{0}` on `ℤ_p` is not continuous,
although, as for every function, it is equivariant for the trivial subgroup `{0}`. -/
theorem not_continuous_indicator_zero (R : Type*) [Ring R] [Nontrivial R] [TopologicalSpace R]
    [DiscreteTopology R] : ¬Continuous (({0} : Set ℤ_[p]).indicator (1 : ℤ_[p] → R)) := by
  intro h
  refine PadicInt.not_isOpen_singleton_zero (p := p) ?_
  convert (isOpen_discrete ({1} : Set R)).preimage h using 1
  ext x
  by_cases hx : x = 0 <;> simp [hx]

end TauCeti.Examples.ContinuousRep
