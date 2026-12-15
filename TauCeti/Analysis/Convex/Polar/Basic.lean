/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Concept
public import Mathlib.Analysis.Convex.Topology

/-!
# One-sided convex polars

For a real bilinear pairing `B`, `convexPolar B C` consists of points `y` satisfying
`B x y ≤ 1` for all `x ∈ C`, with no absolute value. Polars are convex and contain zero;
they are closed when the pairing functionals are continuous. Adjoining zero, taking the
convex hull, and, for a continuous pairing, taking the closure do not change the polar.
The input need not satisfy `Convex ℝ C`.
-/

public section

namespace TauCeti

open Set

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

/-- A one-sided polar is the intersection of the half-spaces defined by its pairing. -/
theorem convexPolar_eq_biInter (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : Set E) :
    convexPolar B C = ⋂ x ∈ C, {y | B x y ≤ 1} := by
  ext
  simp

/-- Every one-sided polar contains zero. -/
theorem zero_mem_convexPolar (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : Set E) :
    (0 : F) ∈ convexPolar B C := by
  simp

/-- The one-sided polar of the empty set is the whole space. -/
@[simp]
theorem convexPolar_empty (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) : convexPolar B ∅ = Set.univ :=
  upperPolar_empty _

/-- Taking the one-sided polar reverses set inclusion. -/
theorem convexPolar_antitone : Antitone (convexPolar B) :=
  upperPolar_anti _

/-- Adjoining zero does not change the one-sided polar. -/
@[simp]
theorem convexPolar_insert_zero (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : Set E) :
    convexPolar B (insert 0 C) = convexPolar B C := by
  ext y
  simp

/-- A one-sided polar is convex, even if the original set is not. -/
theorem convex_convexPolar (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : Set E) :
    Convex ℝ (convexPolar B C) := by
  rw [convexPolar_eq_biInter]
  exact convex_iInter₂ fun x (_ : x ∈ C) ↦ convex_halfSpace_le (B x).isLinear 1

/-- Taking the convex hull does not change the one-sided polar. -/
@[simp]
theorem convexPolar_convexHull (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ) (C : Set E) :
    convexPolar B (convexHull ℝ C) = convexPolar B C := by
  refine Set.Subset.antisymm (convexPolar_antitone (subset_convexHull ℝ C)) ?_
  intro y hy
  exact convexHull_min hy (convex_halfSpace_le (B.flip y).isLinear 1)

/-- A one-sided polar is closed whenever the functionals defining it are continuous. -/
theorem isClosed_convexPolar [TopologicalSpace F] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hB : ∀ x, Continuous (B x)) (C : Set E) : IsClosed (convexPolar B C) := by
  rw [convexPolar_eq_biInter]
  exact isClosed_biInter fun x _ ↦ isClosed_le (hB x) continuous_const

/-- Closing the original set does not change its polar when the pairing is continuous in
that variable. -/
@[simp]
theorem convexPolar_closure [TopologicalSpace E] (B : E →ₗ[ℝ] F →ₗ[ℝ] ℝ)
    (hB : ∀ y, Continuous fun x ↦ B x y) (C : Set E) :
    convexPolar B (closure C) = convexPolar B C := by
  refine Set.Subset.antisymm (convexPolar_antitone subset_closure) ?_
  intro y hy
  exact closure_minimal hy (isClosed_le (hB y) continuous_const)

end TauCeti
