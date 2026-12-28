/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Euclidean.Inversion.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Borel measurability of inversion

Inversion in a sphere is continuous away from its centre, and hence Borel measurable for every
centre and radius.

## Main results

* `EuclideanGeometry.measurable_inversion`: inversion in a sphere is Borel measurable.
-/

public section

namespace EuclideanGeometry

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

/-- Inversion in a sphere is Borel measurable. -/
@[fun_prop]
theorem measurable_inversion [MeasurableSpace P] [BorelSpace P] (c : P) (R : ℝ) :
    Measurable (inversion c R) := by
  refine measurable_of_continuousOn_compl_singleton c ?_
  exact continuousOn_const.inversion continuousOn_const continuousOn_id fun _ hy ↦ hy

end EuclideanGeometry
