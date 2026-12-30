/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.Analysis.InnerProductSpace.PiL2
import TauCeti.Topology.MetricSpace.AsymptoticDimension.CoarseEmbedding
import TauCeti.Topology.MetricSpace.AsymptoticDimension.NormedSpace

/-!
# The asymptotic dimension of the plane

The planar lattice has asymptotic dimension `2`, and the Euclidean plane is not quasi-isometric to
the line.
-/

open Metric

-- The planar lattice has asymptotic dimension `2`.
example : asdim (ℤ × ℤ) = 2 := by
  rw [← (IsometryEquiv.piFinTwo fun _ ↦ ℤ).asdim_eq, asdim_pi_int]
  simp

-- The Euclidean plane is not quasi-isometric to the line.
example : ¬ QuasiIsometric (EuclideanSpace ℝ (Fin 2)) ℝ := by
  simp [quasiIsometric_iff_finrank_eq]
