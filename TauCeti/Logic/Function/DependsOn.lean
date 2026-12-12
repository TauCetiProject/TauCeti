/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Logic.Function.DependsOn

/-!
# Algebraic operations on functions depending on some variables

Mathlib's `DependsOn f s` says that `f x` only depends on the coordinates of `x` in `s`. This file
records that the predicate is preserved by pointwise operations: a pointwise product (or sum) of a
function depending on `s` and one depending on `t` depends on `s ∪ t` (`DependsOn.mul`,
`DependsOn.add`), and a scalar multiple of a function depending on `s` depends on `s`
(`DependsOn.smul`, `DependsOn.vadd`).
-/

public section

variable {ι : Type*} {α : ι → Type*} {β : Type*} {f g : (Π i, α i) → β} {s t : Set ι}

namespace DependsOn

/-- The pointwise product of a function depending on `s` and one depending on `t` depends on
`s ∪ t`. -/
@[to_additive /-- The pointwise sum of a function depending on `s` and one depending on `t`
depends on `s ∪ t`. -/]
theorem mul [Mul β] (hf : DependsOn f s) (hg : DependsOn g t) : DependsOn (f * g) (s ∪ t) :=
  fun _ _ h ↦ congrArg₂ (· * ·) (hf fun i hi ↦ h i (.inl hi)) (hg fun i hi ↦ h i (.inr hi))

/-- A pointwise scalar multiple of a function depending on `s` depends on `s`. -/
@[to_additive /-- A pointwise additive translate of a function depending on `s` depends on
`s`. -/]
theorem smul {M : Type*} [SMul M β] (c : M) (hf : DependsOn f s) : DependsOn (c • f) s :=
  fun _ _ h ↦ congrArg (c • ·) (hf h)

end DependsOn
