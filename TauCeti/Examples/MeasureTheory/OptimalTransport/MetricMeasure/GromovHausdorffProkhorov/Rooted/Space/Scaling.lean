/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Dirac
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Space.Scaling
import TauCeti.Topology.UnitInterval.Distance

/-!
# Examples for scaling in the rooted Gromov–Hausdorff–Prokhorov space

The unit interval, rooted at `0` and with a unit mass at `1`, scaled by `a ≥ 0`, is the interval
`[0, a]` rooted at `0` and with a unit mass at `a`. The other examples are about the two Lipschitz
bounds and continuity.

* This rooted interval scaled by `1` and by `0` gives two classes at distance exactly `3 / 2`. So
  the constant `3 / 2` of `TauCeti.RootedGHPSpace.dist_scale_scale_le` cannot be lowered. Without
  roots the constant is `1`.
* On a compact space with two points at distance `1`, rooted at the first one, the point mass at the
  root and the measure that moves a mass `t` to the other point, with `0 < t ≤ 1 / 2`, have classes
  at distance `t`, before and after scaling by a factor `a` with `|a| ≥ 2 * t`. So the constant
  `max |a| 1` of `TauCeti.RootedGHPSpace.dist_scale_le` cannot be lowered for `0 < |a| ≤ 1`.
* A random rooted class scaled by a random factor is a random rooted class.
-/

open MeasureTheory TauCeti
open scoped ENNReal unitInterval

/-- Scaling `([0, 1], 0, δ₁)` by `a ≥ 0` gives `([0, a], 0, δ_a)`. For `a = 0` this is a point. -/
example {a : ℝ} (ha : 0 ≤ a) :
    (toRootedGHPSpace I 0 (diracProba 1)).scale a =
      toRootedGHPSpace (Set.Icc 0 a) ⟨0, le_rfl, ha⟩ (diracProba ⟨a, ha, le_rfl⟩) := by
  have hmaps : Set.MapsTo (a * ·) (Set.Icc 0 1) (Set.Icc 0 a) := fun x hx ↦
    ⟨mul_nonneg ha hx.1, mul_le_of_le_one_right ha hx.2⟩
  have hsurj : Function.Surjective hmaps.restrict := hmaps.restrict_surjective_iff.2
    (by rw [Set.SurjOn, Set.image_mul_left_Icc ha zero_le_one, mul_zero, mul_one])
  have hmeas : Measurable hmaps.restrict :=
    ((continuous_const_mul a).restrict hmaps).measurable
  rw [RootedGHPSpace.scale_toRootedGHPSpace _ _ hsurj (by simp [Subtype.dist_eq]),
    ProbabilityMeasure.map_diracProba hmeas]
  congr 2 <;> exact Subtype.ext (by simp)

/-- Scaling the class of `([0, 1], 0, δ₁)` by `1` and by `0` gives classes at distance `3 / 2`, the
bound `3 / 2 * |1 - 0|` times the diameter `1` of the interval. -/
example : dist ((toRootedGHPSpace I 0 (diracProba 1)).scale 1)
    ((toRootedGHPSpace I 0 (diracProba 1)).scale 0) = 3 / 2 := by
  apply le_antisymm
  · obtain ⟨e, -⟩ := exists_isometryEquiv_rep_toRootedGHPSpace (0 : I) (diracProba 1)
    simpa [e.diam_univ, unitInterval.diam_univ] using
      (toRootedGHPSpace I 0 (diracProba 1)).dist_scale_scale_le 1 0
  · have h := edist_add_min_le_rootedGHPEDist_dirac_dirac_of_subsingleton () () (1 : I) 0
    have h01 : edist (0 : I) 1 = 1 := by simp [edist_dist, Subtype.dist_eq]
    rw [h01, min_eq_left ENNReal.half_le_self,
      ← ENNReal.toReal_le_toReal (by finiteness) (rootedGHPEDist_ne_top (by simp) _ _),
      ENNReal.toReal_add (by finiteness) (by finiteness)] at h
    norm_num at h
    simpa [dist_comm, rootedGHPDist_def] using h

/-- On a compact space with two points `x` and `y` at distance `1`, rooted at `x`, let `s + t = 1`
with `t ≤ s`. The classes with the measures `δ_x` and `s δ_x + t δ_y`, scaled by `a`, are at
distance `t` whenever `2 * t ≤ |a|`. For instance, `t = 1/4` gives distance `1/4` for the factors
`1` and `1/2`. -/
example {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {x y : X}
    (hxy : dist x y = 1) {s t : ℝ≥0∞} (hst : s + t = 1) (hts : t ≤ s) {a : ℝ}
    (ha : 2 * t ≤ ENNReal.ofReal |a|) :
    dist ((toRootedGHPSpace X x (diracProba x)).scale a)
      ((toRootedGHPSpace X x (.convexComb hst (diracProba x) (diracProba y))).scale a) =
        t.toReal := by
  -- Some map `g` onto a rooted space multiplies all distances by `|a|`.
  obtain ⟨e, -⟩ := exists_isometryEquiv_rep_toRootedGHPSpace x (diracProba x)
  obtain ⟨f, hf, hfd, -⟩ :=
    (toRootedGHPSpace X x (diracProba x)).exists_surjective_measurePreserving_scale a
  obtain ⟨g, hg, hgd⟩ : ∃ g : X → ((toRootedGHPSpace X x (diracProba x)).scale a).Rep,
      Function.Surjective g ∧ ∀ u v, dist (g u) (g v) = |a| * dist u v :=
    ⟨f ∘ e.symm, hf.comp e.symm.surjective, fun u v ↦ (hfd _ _).trans (by rw [e.symm.dist_eq])⟩
  have hgm : Measurable g :=
    (LipschitzWith.of_dist_le' fun u v ↦ (hgd u v).le).continuous.measurable
  have hgxy : 2 * t ≤ edist (g x) (g y) := by rwa [edist_dist, hgd, hxy, mul_one]
  refine (congrArg₂ dist (RootedGHPSpace.scale_toRootedGHPSpace _ _ hg hgd)
    (RootedGHPSpace.scale_toRootedGHPSpace _ _ hg hgd)).trans ?_
  simp [hgm, rootedGHPDist_def, rootedGHPEDist_dirac_smul_dirac_add_smul_dirac hst hts hgxy]

/-- A random rooted class scaled by a random factor is a random rooted class. -/
example {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℝ} {R : Ω → RootedGHPSpace} (ha : Measurable a)
    (hR : Measurable R) : Measurable fun ω ↦ (R ω).scale (a ω) :=
  RootedGHPSpace.continuous_scale.measurable2 ha hR
