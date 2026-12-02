/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.Stationary
import TauCeti.Analysis.Distribution.TestFunction.SmoothDensity

/-!
# Stationarity tested on smooth vector fields

A varifold on an open subset of a finite-dimensional Euclidean space is stationary if its first
variation vanishes on all smooth compactly supported test fields. Localization reduces the
extension to the density of smooth functions with support in a fixed convex compact ball.
The open set itself may be arbitrary.
-/

public section

open MeasureTheory Metric Set TestFunction TopologicalSpace
open scoped Distributions

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {k : ℕ} {W : Opens E}
  {V : Measure (W × grassmannian ℝ E k)}

/-- Stationarity is equivalent to vanishing of the first variation on smooth compactly supported
test fields. The inclusion `monoCLM` regards each smooth field as a `C¹` field. -/
theorem isStationary_iff_forall_smooth_test :
    IsStationary V ↔ ∀ X : 𝓓(W, E), firstVariation V (monoCLM ℝ X) = 0 := by
  rw [isStationary_iff]
  refine ⟨fun h X ↦ h _, fun h X ↦ ?_⟩
  have hzero := Distribution.eq_zero_of_forall_monoCLM_apply_eq_zero (firstVariation V) le_top h
  rw [hzero, zero_apply]

end Euclidean
