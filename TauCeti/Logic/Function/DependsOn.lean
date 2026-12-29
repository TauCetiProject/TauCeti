/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Data.Finset.Update
public import Mathlib.Logic.Function.DependsOn

/-!
# Functions depending on some variables

Mathlib's `DependsOn f s` says that `f x` only depends on the coordinates of `x` in `s`. This file
records that the predicate is preserved by pointwise operations: a pointwise product (or sum) of a
function depending on `s` and one depending on `t` depends on `s ∪ t` (`DependsOn.mul`,
`DependsOn.add`), and a scalar multiple of a function depending on `s` depends on `s`
(`DependsOn.smul`, `DependsOn.vadd`). Restricting a function depending on `s` to a set,
membership in which only depends on the coordinates in `s`, gives a function depending on `s`
(`DependsOn.indicator`). It also records that the indicator of the set of points agreeing with a
fixed point on `s` depends on `s` (`TauCeti.dependsOn_setOf_eqOn_indicator_const`),
and that a function depending on a finite set `s` can be evaluated at `x` from the restriction of
`x` to `s`, by filling in the other coordinates arbitrarily
(`DependsOn.apply_updateFinset_restrict`).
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

/-- Restricting a function depending on `s` to a set `T`, membership in which only depends on the
coordinates in `s`, gives a function depending on `s`. -/
theorem indicator [Zero β] {T : Set (Π i, α i)} (hf : DependsOn f s)
    (hT : ∀ ⦃x y⦄, (∀ i ∈ s, x i = y i) → (x ∈ T ↔ y ∈ T)) : DependsOn (T.indicator f) s :=
  fun _ _ h ↦ Set.indicator_eq_indicator (hT h) (hf h)

/-- The value at `x` of a function depending on a finite set `s` is unchanged when the coordinates
of `x` outside `s` are replaced by those of any point `x₀`. So `y ↦ f (updateFinset x₀ s y)` is a
function on the coordinates in `s` through which `f` factors; it has the bounds of `f`. -/
theorem apply_updateFinset_restrict [DecidableEq ι] {s : Finset ι} (hf : DependsOn f s)
    (x₀ x : Π i, α i) : f (Function.updateFinset x₀ s (s.restrict x)) = f x :=
  hf fun _ hi ↦ dite_eq_left (Finset.mem_coe.1 hi)

end DependsOn

namespace TauCeti

/-- The indicator, with constant value `c`, of the set of points agreeing with `u` on `S` depends
only on the coordinates in `S`. -/
theorem dependsOn_setOf_eqOn_indicator_const {M : Type*} [Zero M] (S : Set ι) (u : Π i, α i)
    (c : M) : DependsOn ({x : Π i, α i | ∀ i ∈ S, x i = u i}.indicator fun _ ↦ c) S :=
  fun _ _ hxy ↦ Set.indicator_const_eq_indicator_const (forall₂_congr fun i hi ↦ by rw [hxy i hi])

end TauCeti
