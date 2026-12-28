/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.Rectifiable.Basic
public import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Plane.Field
public import TauCeti.Topology.Grassmannian.StarProjection.Basic
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.MeasureTheory.Rectifiable.Subspace
import TauCeti.Geometry.MeasureTheory.Rectifiable.Tangent.Submodule

/-!
# Rectifiability of the planes of the Grassmannian

A point `T ∈ G(E, k)` is the orthogonal projection onto a `k`-dimensional subspace, its range.
This file states the basic rectifiability and measure facts of finite-dimensional subspaces for
that range, in dimension `k` rather than in the dimension of the range.

## Main results

* `Euclidean.grassmannian.countablyRectifiable_range`: the range is countably `k`-rectifiable.
* `Euclidean.grassmannian.nullMeasurableSet_range`: the range is `μHE[k]`-null-measurable.
* `Euclidean.grassmannian.isLocallyFiniteMeasure_restrict_range`: `μHE[k]` is locally finite on the
  range, for a finite-dimensional `E`.
* `Euclidean.grassmannian.isTangentPlaneField_range`: the range has the constant tangent plane
  field given by itself, for a finite-dimensional `E`.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §11 (countably rectifiable sets) and §38 (the
  Grassmannian in projection form).
-/

public section

open MeasureTheory Measure Module TauCeti

namespace Euclidean.grassmannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {k : ℕ}

section CompleteSpace

variable [CompleteSpace E]

/-- The range of a `k`-plane `T ∈ G(E, k)` is countably `k`-rectifiable. -/
theorem countablyRectifiable_range (T : grassmannian ℝ E k) :
    CountablyRectifiable k ((T : E →L[ℝ] E).range : Set E) := by
  have := finiteDimensional_range T.property
  simpa [finrank_range T.property] using (T : E →L[ℝ] E).range.countablyRectifiable

/-- The range of a `k`-plane `T ∈ G(E, k)` is `μHE[k]`-null-measurable. -/
theorem nullMeasurableSet_range (T : grassmannian ℝ E k) :
    NullMeasurableSet ((T : E →L[ℝ] E).range : Set E) μHE[k] :=
  have := finiteDimensional_range T.property
  (T : E →L[ℝ] E).range.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet

end CompleteSpace

/-- The measure `μHE[k]` is locally finite on the range of a `k`-plane `T ∈ G(E, k)`. -/
instance isLocallyFiniteMeasure_restrict_range [FiniteDimensional ℝ E] (T : grassmannian ℝ E k) :
    IsLocallyFiniteMeasure (μHE[k].restrict ((T : E →L[ℝ] E).range : Set E)) := by
  have h : IsLocallyFiniteMeasure (μHE[finrank ℝ (T : E →L[ℝ] E).range].restrict
    ((T : E →L[ℝ] E).range : Set E)) := inferInstance
  rwa [finrank_range T.property] at h

/-- The range of a `k`-plane `T ∈ G(E, k)` has the constant tangent plane field given by itself. -/
theorem isTangentPlaneField_range [FiniteDimensional ℝ E] (T : grassmannian ℝ E k) :
    IsTangentPlaneField k ((T : E →L[ℝ] E).range : Set E)
      fun _ ↦ (T : E →L[ℝ] E).range := by
  simpa [finrank_range T.property] using (T : E →L[ℝ] E).range.isTangentPlaneField

end Euclidean.grassmannian
