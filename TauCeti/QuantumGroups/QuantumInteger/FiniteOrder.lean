/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.QuantumGroups.QuantumInteger.Basic

/-!
# Generic quantum parameters and elements of finite order

In a monoid with zero, an element is a generic quantum parameter exactly when it is nonzero and not
a root of unity, that is, not of finite order
(`TauCeti.isGenericQuantumParameter_iff_ne_zero_and_not_isOfFinOrder`).
-/

public section

namespace TauCeti

/-- An element is a generic quantum parameter exactly when it is nonzero and not a root of unity. -/
theorem isGenericQuantumParameter_iff_ne_zero_and_not_isOfFinOrder {M₀ : Type*} [MonoidWithZero M₀]
    {q : M₀} : IsGenericQuantumParameter q ↔ q ≠ 0 ∧ ¬IsOfFinOrder q := by
  simp [isGenericQuantumParameter_iff, isOfFinOrder_iff_pow_eq_one]

end TauCeti
