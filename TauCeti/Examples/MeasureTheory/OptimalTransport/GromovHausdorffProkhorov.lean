/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Space
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovProkhorov
import TauCeti.Topology.MetricSpace.GromovHausdorff.Diameter

/-!
# Examples for the Gromov–Hausdorff–Prokhorov space

The class of a compact metric probability space does not depend on its universe or on the
Kuratowski copy used to define it. It remembers the whole carrier: a point and the unit interval
with the Dirac mass at `0` are at Gromov–Prokhorov distance `0`, but have different classes. It
depends on the measure only up to an isometry of the carrier: the unit interval with the Dirac mass
at `0` or at `1` gives one class, by reflection.
-/

open MeasureTheory TauCeti
open scoped unitInterval

universe u w

section Universe

variable (X : Type u) [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
  [BorelSpace X] (μ : ProbabilityMeasure X)

/-- The Kuratowski map carries `μ` to its image on the copy of `X` in `ℓ^∞(ℕ, ℝ)`. -/
example [MeasurableSpace (NonemptyCompacts.kuratowskiEmbedding X)]
    [BorelSpace (NonemptyCompacts.kuratowskiEmbedding X)] :
    AreMeasuredIsometric (μ : Measure X) ((μ : Measure X).map (kuratowskiMap X)) :=
  (kuratowskiMap X).areMeasuredIsometric_map _

/-- Lifting a space to a higher universe does not change its class. -/
example : toGHPSpace (ULift.{w} X) (μ.map ULift.up) = toGHPSpace X μ :=
  let e : X ≃ᵢ ULift.{w} X := ⟨Equiv.ulift.symm, fun _ _ ↦ rfl⟩
  (toGHPSpace_eq_toGHPSpace_iff.2 (e.areMeasuredIsometric_map (μ : Measure X))).symm

end Universe

/-- A point and the unit interval with the Dirac mass at `0` have different Gromov–Hausdorff
classes, hence different Gromov–Hausdorff–Prokhorov classes. -/
example :
    (toGHPSpace Unit (diracProba ())).toGHSpace ≠ (toGHPSpace I (diracProba 0)).toGHSpace ∧
      toGHPSpace Unit (diracProba ()) ≠ toGHPSpace I (diracProba 0) := by
  suffices h : (toGHPSpace Unit (diracProba ())).toGHSpace ≠
      (toGHPSpace I (diracProba 0)).toGHSpace from ⟨h, ne_of_apply_ne _ h⟩
  intro h
  rw [GHPSpace.toGHSpace_toGHPSpace, GHPSpace.toGHSpace_toGHPSpace] at h
  have h0 : GromovHausdorff.ghDist I Unit = 0 := dist_eq_zero.2 h.symm
  norm_num at h0

/-- The Gromov–Prokhorov distance does not separate these two spaces. -/
example :
    gromovProkhorovEDist (diracProba () : Measure Unit) (diracProba (0 : I) : Measure I) = 0 :=
  gromovProkhorovEDist_dirac_dirac _ _

/-- The unit interval with the Dirac mass at `0` or at `1` gives one class, by reflection. -/
example : toGHPSpace I (diracProba 0) = toGHPSpace I (diracProba 1) := by
  let e : I ≃ᵢ I := ⟨unitInterval.symmHomeomorph.toEquiv, Isometry.of_dist_eq fun x y ↦ by
    simpa [Subtype.dist_eq] using dist_sub_left (1 : ℝ) x y⟩
  have h := e.areMeasuredIsometric_map (Measure.dirac (0 : I))
  rw [Measure.map_dirac' e.continuous.measurable] at h
  have he : e 0 = 1 := unitInterval.symm_zero
  exact toGHPSpace_eq_toGHPSpace_iff.2 (he ▸ h)
