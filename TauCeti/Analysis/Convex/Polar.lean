/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Concept

/-!
# One-sided convex polars

For a real bilinear pairing `B`, `convexPolar B C` consists of points `y` satisfying
`B x y ≤ 1` for all `x ∈ C`, with no absolute value. The module gives membership, empty-set,
and inclusion rules for this specialization of `upperPolar`. The input need not satisfy
`Convex ℝ C`.
-/

public section

namespace TauCeti

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The one-sided polar of `C` under `B` consists of all `y` for which `B x y ≤ 1`
for every `x ∈ C` (Borwein–Lewis, §4.1). -/
def convexPolar (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : Set E) : Set F :=
  upperPolar (fun x y ↦ B x y ≤ 1) C

variable {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {C : Set E} {y : F}

/-- Membership in `convexPolar B C` is the pointwise upper bound on the pairing over `C`. -/
@[simp]
theorem mem_convexPolar : y ∈ convexPolar B C ↔ ∀ x ∈ C, B x y ≤ 1 :=
  mem_upperPolar_iff

/-- The one-sided polar of the empty set is the whole space. -/
@[simp]
theorem convexPolar_empty (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) : convexPolar B ∅ = Set.univ :=
  upperPolar_empty _

/-- Taking the one-sided polar reverses set inclusion. -/
theorem convexPolar_antitone : Antitone (convexPolar B) :=
  upperPolar_anti _

end TauCeti
