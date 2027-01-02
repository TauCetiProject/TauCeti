/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Group.WordMetric.Prod
public import TauCeti.Topology.MetricSpace.Coarse.QuasiGeodesic
import Mathlib.Tactic.NormNum
import TauCeti.Geometry.Group.WordMetric.Free
import TauCeti.Topology.MetricSpace.Coarse.Discretization
import TauCeti.Topology.MetricSpace.Coarse.Sine

/-!
# Examples of quasi-geodesics

* The word metric of the standard basis of `ℤ²` is the `ℓ¹` distance, and the coordinate axis
  `n ↦ (n, 0)` is a discrete geodesic line in it.
* A geodesic segment between points at distance `2`, parametrized on `[0, 1]`, is a
  `(2, 0)`-quasi-geodesic but not a geodesic.
* The curve `t ↦ t + sin t` is a `(2, 2)`-quasi-geodesic line, but it is not an
  `(L, 0)`-quasi-geodesic for any `L`.
* The piecewise constant curve `t ↦ ⌊t⌋` is a `(1, 1)`-quasi-geodesic line in `ℤ`.
-/

public section

open AddGroup.Generators Metric Set

namespace TauCeti

/-! ### The coordinate axis of `ℤ²` -/

/-- The standard basis of `ℤ²` as a generating family: the generator `1` of `ℤ` in each of the two
coordinates. -/
noncomputable abbrev intProdIntGenerators :=
  (ofSet Int.addSubgroupClosure_one).prod (ofSet Int.addSubgroupClosure_one)

/-- The members of the family are `(1, 0)` and `(0, 1)`. -/
theorem range_intProdIntGenerators_val :
    range intProdIntGenerators.val = {(1, 0), (0, 1)} := by
  ext; simp [Sum.exists, eq_comm]

/-- The word metric of the standard basis of `ℤ²` is the `ℓ¹` distance. -/
theorem dist_toWithWordMetric_intProdIntGenerators (x y : ℤ × ℤ) :
    dist (intProdIntGenerators.toWithWordMetric x) (intProdIntGenerators.toWithWordMetric y) =
      dist x.1 y.1 + dist x.2 y.2 := by
  simp [dist_toWithWordMetric, Int.dist_eq', neg_add_eq_sub, abs_sub_comm]

/-- The coordinate axis `n ↦ (n, 0)` is a discrete geodesic line in the word metric of the standard
basis of `ℤ²`. -/
theorem quasiGeodesicOnWith_intProdIntGenerators_axis :
    QuasiGeodesicOnWith 1 0 (fun n : ℤ ↦ intProdIntGenerators.toWithWordMetric (n, 0)) univ := by
  rw [quasiGeodesicOnWith_univ, quasiIsometricEmbeddingWith_one_zero_iff]
  exact .of_dist_eq fun m n ↦ by
    rw [dist_toWithWordMetric_intProdIntGenerators, dist_self, add_zero]

/-! ### Geodesic segments and other curves -/

/-- Division of the times by the distance `d > 0` of the endpoints turns a geodesic segment from `x`
to `y`, parametrized on `[0, 1]`, into a geodesic on `[0, d]` from `x` to `y`. -/
example {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {x y : X} (h : IsGeodesicSegment γ x y)
    (hd : 0 < dist x y) :
    QuasiGeodesicOnWith 1 0 (fun t ↦ γ (t / dist x y)) (Icc 0 (dist x y)) ∧
      γ (0 / dist x y) = x ∧ γ (dist x y / dist x y) = y :=
  ⟨h.quasiGeodesicOnWith_comp_div, by rw [zero_div, h.source], by rw [div_self hd.ne', h.target]⟩

/-- A geodesic segment between points at distance `2`, parametrized on `[0, 1]`, is a
`(2, 0)`-quasi-geodesic but not a geodesic. -/
example {X : Type*} [PseudoMetricSpace X] {γ : ℝ → X} {x y : X} (h : IsGeodesicSegment γ x y)
    (hd : dist x y = 2) :
    QuasiGeodesicOnWith 2 0 γ (Icc 0 1) ∧ ¬ QuasiGeodesicOnWith 1 0 γ (Icc 0 1) := by
  rw [h.quasiGeodesicOnWith_Icc_iff, h.quasiGeodesicOnWith_Icc_iff, hd]
  norm_num

/-- The curve `t ↦ t + sin t` is a `(2, 2)`-quasi-geodesic line. No multiplicative constant makes
the additive constant superfluous. -/
example : QuasiGeodesicOnWith 2 2 (fun t : ℝ ↦ t + Real.sin t) univ ∧
    ∀ L, ¬ QuasiGeodesicOnWith L 0 (fun t : ℝ ↦ t + Real.sin t) univ := by
  simp only [quasiGeodesicOnWith_univ]
  exact ⟨(quasiIsometricEmbeddingWith_one_id_add_sin_iff.2 le_rfl).weaken one_le_two le_rfl,
    not_quasiIsometricEmbeddingWith_zero_id_add_sin⟩

/-- The piecewise constant extension of the discrete geodesic line `n ↦ n` of `ℤ` is a
`(1, 1)`-quasi-geodesic line. -/
example : QuasiGeodesicOnWith 1 1 (fun t : ℝ ↦ ⌊t⌋) univ := by
  simpa using (quasiGeodesicOnWith_univ.2
    (isometry_id (X := ℤ)).quasiIsometricEmbeddingWith).comp_floor

end TauCeti
