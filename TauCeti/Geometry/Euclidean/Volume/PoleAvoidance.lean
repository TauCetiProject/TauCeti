/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import TauCeti.Topology.MetricSpace.HausdorffDimension

/-!
# Sphere points outside Hausdorff-null sets

In ambient real dimension `n + 1`, a set of zero `n`-dimensional Hausdorff measure misses a point
of every sphere of positive radius. A Hausdorff dimension strictly less than `n` supplies the
same nullity. Closedness gives a uniformly positive distance from the whole set.
-/

public section

open Set Metric MeasureTheory Module TauCeti
open MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section MeasureZero

variable [MeasurableSpace E] [BorelSpace E]

/-- A set of zero `n`-dimensional Hausdorff measure in ambient dimension `n + 1` misses a
point of every sphere of positive radius. Closedness is not required. -/
theorem exists_mem_sphere_notMem_of_hausdorffMeasure_eq_zero {n : ℕ}
    (s : Set E) (hE : finrank ℝ E = n + 1) (c : E) {r : ℝ} (hr : 0 < r)
    (hs0 : μH[n] s = 0) :
    ∃ p ∈ sphere c r, p ∉ s := by
  let : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  apply not_subset.mp
  intro hsub
  have hnull : μH[n] (sphere c r) = 0 := measure_mono_null hsub hs0
  have hbad : ENNReal.ofReal (r ^ n * roundSphereVolume n) = 0 := by
    rw [← euclideanHausdorffMeasure_sphere_eq_ofReal_pow_mul_roundSphereVolume hE c hr]
    exact euclideanHausdorffMeasure_eq_zero_iff.mpr hnull
  exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hr n) (roundSphereVolume_pos n))).ne' hbad

/-- A closed set of zero `n`-dimensional Hausdorff measure in ambient dimension `n + 1`
admits a sphere point at uniformly positive distance from the whole set. -/
theorem exists_mem_sphere_exists_pos_forall_le_dist_of_isClosed_of_hausdorffMeasure_eq_zero
    {n : ℕ} (s : Set E) (hs : IsClosed s) (hE : finrank ℝ E = n + 1)
    (c : E) {r : ℝ} (hr : 0 < r) (hs0 : μH[n] s = 0) :
    ∃ p ∈ sphere c r, ∃ ε > 0, ∀ y ∈ s, ε ≤ dist p y := by
  obtain ⟨p, hp, hps⟩ := s.exists_mem_sphere_notMem_of_hausdorffMeasure_eq_zero hE c hr hs0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs.isOpen_compl p hps
  refine ⟨p, hp, ε, hε, fun y hy => ?_⟩
  exact not_lt.mp fun h => hball
    (Metric.mem_ball.mpr (by simpa only [dist_comm] using h)) hy

end MeasureZero

/-- A set of Hausdorff dimension strictly less than `n` in ambient dimension `n + 1`
misses a point of every sphere of positive radius. -/
theorem exists_mem_sphere_notMem_of_dimH_lt {n : ℕ}
    (s : Set E) (hE : finrank ℝ E = n + 1) (c : E) {r : ℝ} (hr : 0 < r)
    (hdim : dimH s < n) :
    ∃ p ∈ sphere c r, p ∉ s := by
  borelize E
  exact s.exists_mem_sphere_notMem_of_hausdorffMeasure_eq_zero hE c hr
    (s.hausdorffMeasure_eq_zero_of_dimH_lt hdim)

/-- A closed set of Hausdorff dimension strictly less than `n` in ambient dimension `n + 1`
admits a sphere point at uniformly positive distance from the whole set. -/
theorem exists_mem_sphere_exists_pos_forall_le_dist_of_isClosed_of_dimH_lt {n : ℕ}
    (s : Set E) (hs : IsClosed s) (hE : finrank ℝ E = n + 1)
    (c : E) {r : ℝ} (hr : 0 < r) (hdim : dimH s < n) :
    ∃ p ∈ sphere c r, ∃ ε > 0, ∀ y ∈ s, ε ≤ dist p y := by
  borelize E
  exact s.exists_mem_sphere_exists_pos_forall_le_dist_of_isClosed_of_hausdorffMeasure_eq_zero
    hs hE c hr (s.hausdorffMeasure_eq_zero_of_dimH_lt hdim)

end Set
