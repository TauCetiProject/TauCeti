/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.RingTheory.Ideal.Order.Basic

/-!
# Ideal order on the dual numbers

Over a field `k`, the maximal ideal `𝔪` of the dual numbers `k[ε]` has local order `1`
(`DualNumber.localOrder_maximalIdeal`), while its square `𝔪² = ⊥` has local order `∞`.
-/

public section

namespace DualNumber

open IsLocalRing

/-- On the dual numbers `k[ε] / (ε²)` over a field `k`, the maximal ideal has local order `1`. -/
@[simp]
theorem localOrder_maximalIdeal {k : Type*} [Field k] :
    (maximalIdeal (DualNumber k)).localOrder = 1 := by
  let := IsNoetherianRing.of_finite k (DualNumber k)
  exact Ideal.localOrder_maximalIdeal_eq_one_of_not_isField
    (IsNoetherian.noetherian _) DualNumber.not_isField

end DualNumber
