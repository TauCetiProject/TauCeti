/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Comma.Over.OverClass

/-!
# Extensionality for `OverClass`

Two `OverClass` instances on the same pair of objects agree whenever their structure morphisms
`X ↘ S` are equal.
-/

public section

namespace CategoryTheory.OverClass

/-- Two `OverClass` instances on the same objects are equal when their structure morphisms
agree. -/
@[ext]
theorem ext {C : Type*} [Category* C] {X S : C} {h₁ h₂ : OverClass X S}
    (h : @over C _ X S h₁ = @over C _ X S h₂) : h₁ = h₂ := by
  cases h₁
  cases h₂
  cases h
  rfl

end CategoryTheory.OverClass
