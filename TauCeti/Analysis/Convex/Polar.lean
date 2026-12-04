/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic

/-!
# One-sided convex polars

For a real bilinear pairing `B`, `convexPolar B C` consists of points `y` satisfying
`B x y ≤ 1` for all `x ∈ C`, with no absolute value. The module gives membership, empty-set,
and inclusion rules for this polar. The input need not satisfy `Convex ℝ C`.
-/

public section

namespace TauCeti

variable {E F : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]

/-- The one-sided polar of `C` under `B` consists of all `y` for which `B x y ≤ 1`
for every `x ∈ C` (Borwein–Lewis, §4.1). -/
def convexPolar (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : Set E) : Set F :=
  {y | ∀ x ∈ C, B x y ≤ 1}

variable {B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ} {C D : Set E} {y : F}

/-- Membership in `convexPolar B C` is the pointwise upper bound on the pairing over `C`. -/
@[simp]
theorem mem_convexPolar : y ∈ convexPolar B C ↔ ∀ x ∈ C, B x y ≤ 1 :=
  Iff.rfl

/-- The one-sided polar of the empty set is the whole space. -/
@[simp]
theorem convexPolar_empty (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) : convexPolar B ∅ = Set.univ := by
  ext y
  simp

/-- Taking the one-sided polar reverses set inclusion. -/
theorem convexPolar_antitone (h : C ⊆ D) : convexPolar B D ⊆ convexPolar B C := by
  intro y hy
  have hD : ∀ x ∈ D, B x y ≤ 1 := mem_convexPolar.mp hy
  exact mem_convexPolar.mpr fun x hx ↦ hD x (h hx)

end TauCeti
