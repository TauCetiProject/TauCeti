/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.LowerBounds
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space.Scaling
import TauCeti.Topology.UnitInterval.Distance

/-!
# Examples for scaling in the Gromov–Hausdorff–Prokhorov space

The unit interval with the Dirac mass at `0`, scaled by `a ≥ 0`, is the interval `[0, a]` with the
Dirac mass at `0`. Scaled by `1` and by `0`, it gives two classes at distance `1`, so scaling does
not collapse every class to a point.
-/

open MeasureTheory TauCeti
open scoped unitInterval

/-- Scaling `([0, 1], δ₀)` by `a ≥ 0` gives `([0, a], δ₀)`. For `a = 0` this is a point. -/
example {a : ℝ} (ha : 0 ≤ a) :
    let x : Set.Icc 0 a := ⟨0, le_rfl, ha⟩
    letI : Nonempty (Set.Icc 0 a) := ⟨x⟩
    (toGHPSpace I (diracProba 0)).scale a = toGHPSpace (Set.Icc 0 a) (diracProba x) := by
  intro x
  have : Nonempty (Set.Icc 0 a) := ⟨x⟩
  let g (t : I) : Set.Icc 0 a := ⟨a * t, mul_nonneg ha t.property.1,
    mul_le_of_le_one_right ha t.property.2⟩
  have hg : Function.Surjective g := by
    rintro ⟨y, hy0, hya⟩
    refine ⟨⟨y / a, div_nonneg hy0 ha, div_le_one_of_le₀ hya ha⟩, Subtype.ext ?_⟩
    exact mul_div_cancel_of_imp' fun h ↦ le_antisymm (hya.trans_eq h) hy0
  have hgd (s t : I) : dist (g s) (g t) = |a| * dist s t := by
    simp [g, Subtype.dist_eq, Real.dist_eq, abs_of_nonneg ha]
  have hgm : Measurable g := by fun_prop
  have hg0 : g 0 = x := Subtype.ext (by simp [g, x])
  rw [ProbabilityMeasure.scale_toGHPSpace _ hg hgd, ProbabilityMeasure.map_diracProba hgm, hg0]

/-- Scaling `([0, 1], δ₀)` by `1` and by `0` gives classes at distance `1`. In particular, scaling
by `1` does not send every class to that of a point. -/
example : dist ((toGHPSpace I (diracProba 0)).scale 1) ((toGHPSpace I (diracProba 0)).scale 0) =
    1 := by
  have h : ghpEDist (Measure.dirac (0 : I)) (Measure.dirac ()) = 1 := by
    rw [ghpEDist_dirac_dirac_of_subsingleton, unitInterval.iSup_edist_zero, min_eq_left le_add_self]
  simp [ghpDist_def, h]
