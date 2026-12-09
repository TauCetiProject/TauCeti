/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Euclidean.Volume.Sphere
public import TauCeti.Geometry.Euclidean.Volume.Measure
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Sphere points outside Hausdorff-null sets

In a positive finite-dimensional real inner-product space, Hausdorff nullity at any real index
at most the sphere dimension gives a point outside the set on every sphere of positive radius.
A Hausdorff dimension strictly below the sphere dimension supplies that nullity directly.
Closedness gives a uniformly positive distance from the whole set.
-/

public section

open Set Metric MeasureTheory Module TauCeti
open MeasureTheory.Measure
open scoped NNReal ENNReal

namespace Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section MeasureZero

variable [MeasurableSpace E] [BorelSpace E]

/-- In a positive finite-dimensional real inner-product space, a set of zero Hausdorff measure
at a real index at most the sphere dimension misses a point on every sphere of positive radius.
Closedness is not required. -/
theorem exists_mem_sphere_notMem_of_hausdorffMeasure_eq_zero {d : ℝ}
    (s : Set E) (hE : 0 < finrank ℝ E) (hd : d ≤ ((finrank ℝ E - 1 : ℕ) : ℝ))
    (c : E) {r : ℝ} (hr : 0 < r) (hs0 : μH[d] s = 0) :
    ∃ p ∈ sphere c r, p ∉ s := by
  let : FiniteDimensional ℝ E := Module.finite_of_finrank_pos hE
  let m := finrank ℝ E - 1
  have hm : finrank ℝ E = m + 1 := by
    dsimp [m]
    omega
  have hs0m : μH[m] s = 0 :=
    bot_unique ((hausdorffMeasure_mono hd s).trans_eq hs0)
  apply not_subset.mp
  intro hsub
  have hnull : μH[m] (sphere c r) = 0 := measure_mono_null hsub hs0m
  have hbad : ENNReal.ofReal (r ^ m * roundSphereVolume m) = 0 := by
    rw [← euclideanHausdorffMeasure_sphere_eq_ofReal_pow_mul_roundSphereVolume hm c hr]
    exact euclideanHausdorffMeasure_eq_zero_iff.mpr hnull
  exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hr m) (roundSphereVolume_pos m))).ne' hbad

/-- In a positive finite-dimensional real inner-product space, a closed set of zero Hausdorff
measure at a real index at most the sphere dimension admits a point on every sphere of positive
radius at uniformly positive distance from the whole set. -/
theorem exists_mem_sphere_exists_pos_forall_le_dist_of_isClosed_of_hausdorffMeasure_eq_zero
    {d : ℝ} (s : Set E) (hs : IsClosed s) (hE : 0 < finrank ℝ E)
    (hd : d ≤ ((finrank ℝ E - 1 : ℕ) : ℝ)) (c : E) {r : ℝ} (hr : 0 < r)
    (hs0 : μH[d] s = 0) :
    ∃ p ∈ sphere c r, ∃ ε > 0, ∀ y ∈ s, ε ≤ dist p y := by
  obtain ⟨p, hp, hps⟩ := s.exists_mem_sphere_notMem_of_hausdorffMeasure_eq_zero hE hd c hr hs0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hs.isOpen_compl p hps
  refine ⟨p, hp, ε, hε, fun y hy => ?_⟩
  exact not_lt.mp fun h => hball
    (Metric.mem_ball.mpr (by simpa only [dist_comm] using h)) hy

end MeasureZero

private lemma finrank_pos_and_hausdorffMeasure_eq_zero_of_dimH_lt
    [MeasurableSpace E] [BorelSpace E] (s : Set E)
    (hdim : dimH s < ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞)) :
    0 < finrank ℝ E ∧ μH[(finrank ℝ E - 1 : ℕ)] s = 0 := by
  have hE : 0 < finrank ℝ E := by
    by_contra h
    have hzero := Nat.eq_zero_of_not_pos h
    simp [hzero] at hdim
  have h := hausdorffMeasure_of_dimH_lt (s := s) (d := ((finrank ℝ E - 1 : ℕ) : ℝ≥0))
    (by simpa using hdim)
  rw [NNReal.coe_natCast] at h
  exact ⟨hE, h⟩

/-- In a finite-dimensional real inner-product space, a set of Hausdorff dimension strictly below
that of the ambient sphere misses a point on every sphere of positive radius. -/
theorem exists_mem_sphere_notMem_of_dimH_lt
    (s : Set E) (c : E) {r : ℝ} (hr : 0 < r)
    (hdim : dimH s < ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞)) :
    ∃ p ∈ sphere c r, p ∉ s := by
  borelize E
  obtain ⟨hE, h⟩ := s.finrank_pos_and_hausdorffMeasure_eq_zero_of_dimH_lt hdim
  exact s.exists_mem_sphere_notMem_of_hausdorffMeasure_eq_zero hE le_rfl c hr h

/-- In a finite-dimensional real inner-product space, a closed set of Hausdorff dimension strictly
below that of the ambient sphere admits a point on every sphere of positive radius at uniformly
positive distance from the whole set. -/
theorem exists_mem_sphere_exists_pos_forall_le_dist_of_isClosed_of_dimH_lt
    (s : Set E) (hs : IsClosed s) (c : E) {r : ℝ} (hr : 0 < r)
    (hdim : dimH s < ((finrank ℝ E - 1 : ℕ) : ℝ≥0∞)) :
    ∃ p ∈ sphere c r, ∃ ε > 0, ∀ y ∈ s, ε ≤ dist p y := by
  borelize E
  obtain ⟨hE, h⟩ := s.finrank_pos_and_hausdorffMeasure_eq_zero_of_dimH_lt hdim
  exact s.exists_mem_sphere_exists_pos_forall_le_dist_of_isClosed_of_hausdorffMeasure_eq_zero
    hs hE le_rfl c hr h

end Set
