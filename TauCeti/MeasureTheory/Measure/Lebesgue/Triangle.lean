/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Join
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import TauCeti.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.MeasureTheory.Measure.Lebesgue.SimplexVolume.ConvexHull

/-!
# The area of a triangle in the plane

The triangle with vertices `a`, `b` and `c` in `ℝ²`, written as the convex join
`convexJoin ℝ {a} (segment ℝ b c)`, has Lebesgue measure `|det (b - a, c - a)| / 2`
(`TauCeti.volume_convexJoin_singleton_segment`). This is the case of the plane in the formula
`MeasureTheory.Measure.addHaar_convexHull_insert_range` for the volume of a simplex.
-/

public section

noncomputable section

open MeasureTheory Set

namespace TauCeti

/-- **The area of a triangle.** The triangle with vertices `a`, `b` and `c` in `ℝ²` has Lebesgue
measure `|det (b - a, c - a)| / 2`. -/
theorem volume_convexJoin_singleton_segment (a b c : Fin 2 → ℝ) :
    volume (convexJoin ℝ {a} (segment ℝ b c)) =
      ENNReal.ofReal (|(b 0 - a 0) * (c 1 - a 1) - (c 0 - a 0) * (b 1 - a 1)| / 2) := by
  rw [convexJoin_singleton_segment, ← Matrix.range_cons_cons_empty b c ![],
    volume.addHaar_convexHull_insert_range (Pi.basisFun ℝ (Fin 2)), ← Module.Basis.addHaar_basisFun,
    Module.Basis.addHaar_self, mul_one, ENNReal.ofReal_div_of_pos two_pos, Pi.basisFun_det_apply,
    Matrix.det_fin_two]
  simp [mul_comm]

end TauCeti
