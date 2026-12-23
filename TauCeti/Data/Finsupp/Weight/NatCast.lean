/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Finsupp.Weight
import TauCeti.Data.Finsupp.Weight

/-!
# Unit weights in a different degree type

For natural exponents, assigning weight one to each variable recovers the total degree
in the target additive monoid. This lets integer gradings use the same monomial degrees
as natural gradings.

This import opts into simplifying unit weights to degrees. In the other direction,
`Finsupp.degree_eq_weight_one` together with `← Pi.one_def` rewrites natural degrees to
unit weights, so those rewrites should not be used in the same simp set.
-/

public section

namespace Finsupp

/-- With all variable weights equal to one, the weight is the cast of the total degree. -/
@[simp]
theorem weight_one_eq_natCast_degree {σ M : Type*} [AddCommMonoidWithOne M] (d : σ →₀ ℕ) :
    weight (1 : σ → M) d = (d.degree : M) := by
  simpa [Function.comp_def, Pi.one_def, degree_eq_weight_one] using
    weight_comp (Nat.castAddMonoidHom M) (fun _ ↦ 1) d

end Finsupp
