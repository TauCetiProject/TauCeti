/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Multivector.Schouten

/-!
# The opposite of a Poisson bivector field

The opposite of a Poisson manifold `(M, π)` is `(M, -π)`. On a Hausdorff manifold a bivector field
`π` is Poisson if and only if `-π` is (`TauCeti.MultivectorField.isPoisson_neg_iff`), since the
iterated brackets `{f, {g, h}}` in the Jacobi identity are quadratic in the bivector field.
-/

public section

open Manifold
open scoped ContDiff

namespace TauCeti.MultivectorField

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {π : MultivectorField I M 2}

/-- A bivector field is Poisson if and only if its negative is. -/
@[simp]
theorem isPoisson_neg_iff : (-π).IsPoisson ↔ π.IsPoisson := by
  simp only [isPoisson_iff_jacobi, neg_poissonBracket, poissonBracket_neg_right, neg_neg]

/-- The negative of a Poisson bivector field is Poisson. -/
theorem IsPoisson.neg (hπ : π.IsPoisson) : (-π).IsPoisson :=
  isPoisson_neg_iff.2 hπ

end TauCeti.MultivectorField
