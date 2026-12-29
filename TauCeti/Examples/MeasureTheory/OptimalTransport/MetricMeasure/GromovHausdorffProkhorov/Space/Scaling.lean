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

The other examples are about the two Lipschitz bounds and continuity.

* On two points at distance `1`, the point mass at one of them and the measure that moves a mass
  `1/4` to the other have classes at distance `1/4`, before and after scaling by `1/2`. So the
  constant `max |a| 1` of `TauCeti.GHPSpace.dist_scale_le` cannot be replaced by `|a|`.
* The classes of `([0, 1], δ₀)` scaled by `a` and by `b` are at distance at most `|a - b|`. For
  `a, b ≥ 0` they are the classes of `[0, a]` and `[0, b]` with the point mass at `0`.
* The two Lipschitz bounds do not determine scaling: the constant map to the class of a point
  satisfies both.
* A random class scaled by a random factor is a random class.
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

/-- On two points at distance `1`, the measures `δ₀` and `(3/4) δ₀ + (1/4) δ₁` have classes at
distance `1/4`, before and after scaling by `1/2`. -/
example :
    have hw : ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    let x : ({0, 1} : Set ℝ) := ⟨0, by simp⟩
    let y : ({0, 1} : Set ℝ) := ⟨1, by simp⟩
    let p := toGHPSpace _ (diracProba x)
    let q := toGHPSpace _ (.convexComb hw (diracProba x) (diracProba y))
    dist p q = 1 / 4 ∧ dist (p.scale (1 / 2)) (q.scale (1 / 2)) = 1 / 4 := by
  intro hw x y p q
  -- The scaled carrier is `{0, a}`; for `a ≥ 1/2` its two points are far enough apart.
  have key {a : ℝ} (ha : 1 / 2 ≤ a) : dist (p.scale a) (q.scale a) = 1 / 4 := by
    let g (t : ({0, 1} : Set ℝ)) : ({0, a} : Set ℝ) :=
      ⟨a * t, by obtain ⟨t, rfl | rfl⟩ := t <;> simp⟩
    have hg : Function.Surjective g := by
      rintro ⟨t, rfl | rfl⟩
      · exact ⟨x, Subtype.ext (mul_zero a)⟩
      · exact ⟨y, Subtype.ext (mul_one t)⟩
    have hgd (s t : ({0, 1} : Set ℝ)) : dist (g s) (g t) = |a| * dist s t := by
      simp [g, Subtype.dist_eq]
    have hgm : Measurable g := by fun_prop
    have hp : p.scale a = toGHPSpace _ (diracProba (g x)) := by
      rw [ProbabilityMeasure.scale_toGHPSpace _ hg hgd, ProbabilityMeasure.map_diracProba hgm]
    have hq : q.scale a =
        toGHPSpace _ (.convexComb hw (diracProba (g x)) (diracProba (g y))) := by
      rw [ProbabilityMeasure.scale_toGHPSpace _ hg hgd, ProbabilityMeasure.map_convexComb hgm,
        ProbabilityMeasure.map_diracProba hgm, ProbabilityMeasure.map_diracProba hgm]
    have hxy : 2 * ENNReal.ofReal (1 / 4) ≤ edist (g x) (g y) := by
      have hd : dist (g x) (g y) = |a| := by simp [hgd, x, y, Subtype.dist_eq]
      rw [edist_dist, hd, two_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by linarith [le_abs_self a])
    have h := ghpEDist_dirac_smul_dirac_add_smul_dirac hw
      (ENNReal.ofReal_le_ofReal (by norm_num)) hxy
    have hdist : dist (p.scale a) (q.scale a) = ghpDist (Measure.dirac (g x))
        (ENNReal.ofReal (3 / 4) • Measure.dirac (g x) +
          ENNReal.ofReal (1 / 4) • Measure.dirac (g y)) := by
      rw [hp, hq, ProbabilityMeasure.dist_toGHPSpace, ProbabilityMeasure.toMeasure_convexComb,
        diracProba_toMeasure, diracProba_toMeasure]
    rw [hdist, ghpDist_def, h]
    norm_num
  exact ⟨by simpa using key (a := 1) (by norm_num), key le_rfl⟩

/-- The classes of `([0, 1], δ₀)` scaled by `a` and by `b` are at distance at most `|a - b|`. For
`a, b ≥ 0` they are the classes of `([0, a], δ₀)` and `([0, b], δ₀)`. -/
example (a b : ℝ) : dist ((toGHPSpace I (diracProba 0)).scale a)
    ((toGHPSpace I (diracProba 0)).scale b) ≤ |a - b| := by
  have h := (toGHPSpace I (diracProba 0)).dist_scale_scale_le a b
  rwa [(diracProba (0 : I)).areMeasuredIsometric_measure_toGHPSpace.diam_univ,
    unitInterval.diam_univ, mul_one] at h

/-- The map that sends every class to that of a point satisfies the two Lipschitz bounds of scaling,
and is not scaling. -/
example : let F : ℝ → GHPSpace → GHPSpace := fun _ _ ↦ toGHPSpace Unit (diracProba ())
    (∀ a p q, dist (F a p) (F a q) ≤ max |a| 1 * dist p q) ∧
      (∀ a b p, dist (F a p) (F b p) ≤ |a - b| * Metric.diam (Set.univ : Set p.Rep)) ∧
        F ≠ GHPSpace.scale := by
  refine ⟨fun a p q ↦ by rw [dist_self]; positivity,
    fun a b p ↦ by rw [dist_self]; positivity, fun h ↦ ?_⟩
  have h1 := congr_fun₂ h 1 (toGHPSpace I (diracProba 0))
  have hd : dist (toGHPSpace I (diracProba 0)) (toGHPSpace Unit (diracProba ())) = 1 := by
    simp [ghpDist_def]
  rw [GHPSpace.scale_one] at h1
  exact dist_ne_zero.1 (hd.trans_ne one_ne_zero) h1.symm

/-- A random class scaled by a random factor is a random class. -/
example {Ω : Type*} [MeasurableSpace Ω] {a : Ω → ℝ} {P : Ω → GHPSpace} (ha : Measurable a)
    (hP : Measurable P) : Measurable fun ω ↦ (P ω).scale (a ω) :=
  GHPSpace.continuous_scale.measurable2 ha hP
