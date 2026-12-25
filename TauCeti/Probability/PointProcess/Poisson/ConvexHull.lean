/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Probability.PointProcess.Poisson.Laplace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Hull

/-!
# The convex hull of the points of a stationary Poisson process

Let `N` be a Poisson random measure on a nontrivial finite-dimensional real normed space whose
intensity `Λ` is an additive Haar measure, for instance `γ` times Lebesgue measure with `γ > 0`.
Almost surely, the convex hull of its atoms is the whole space. This is the hypothesis on the
points under which their Voronoi cells are bounded. Together with the atoms being closed and
discrete (`TauCeti.Probability.IsPoissonRandomMeasure.ae_isClosed_positiveSingletons` and
`TauCeti.Probability.IsPoissonRandomMeasure.ae_isDiscrete_positiveSingletons`), it makes the
cells a tessellation (`TauCeti.isTessellation_voronoiTess`).

By `TauCeti.convexHull_eq_univ_iff` it suffices that every nonzero continuous linear functional
`f` is unbounded above on the atoms. Fix a countable dense set `D`. For `v ∈ D` and `n ∈ ℕ` the
union `R(v, n)` of the balls of centre `k • v` and radius `k` over the integers `k ≥ n` has
infinite intensity, since it contains translates of arbitrarily large balls, so by the void
probability it almost surely contains an atom. Almost surely this holds for all of the countably
many pairs `(v, n)`. Given `f` and a bound `c`, choose `v ∈ D` with `f v > ‖f‖ + 1` and an integer
`n ≥ c`; on `R(v, n)` the functional exceeds `n`, so an atom of `R(v, n)` lies above `c`.

## Main results

* `TauCeti.Probability.IsPoissonRandomMeasure.ae_convexHull_positiveSingletons_eq_univ`: for an
  additive Haar intensity, the atoms almost surely have the whole space as convex hull.

## References

* R. Schneider and W. Weil, *Stochastic and Integral Geometry*, Springer, 2008, Theorem 10.2.2,
  p. 472.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti.Probability

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {N : Ω → Measure E} {Λ : Measure E} [Λ.IsAddHaarMeasure]

/-- The region `R(v, n)`: the union of the balls of centre `k • v` and radius `k` over the integers
`k ≥ n`. -/
private def region (v : E) (n : ℕ) : Set E :=
  ⋃ k ≥ n, ball ((k : ℝ) • v) k

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A point lies in `R(v, n)` exactly when it lies in one of the balls of the union. -/
private theorem mem_region {v a : E} {n : ℕ} :
    a ∈ region v n ↔ ∃ k ≥ n, a ∈ ball ((k : ℝ) • v) k := by
  simp only [region, mem_iUnion, exists_prop]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The region `R(v, n)` is open. -/
private theorem isOpen_region (v : E) (n : ℕ) : IsOpen (region v n) :=
  isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_ball

/-- The region `R(v, n)` has infinite Haar measure in a nontrivial space: it contains translates of
arbitrarily large balls. -/
private theorem measure_region_eq_top [Nontrivial E] (v : E) (n : ℕ) : Λ (region v n) = ∞ := by
  refine top_unique ?_
  rw [← measure_univ_of_isAddLeftInvariant Λ, ← iUnion_ball_nat (0 : E),
    Monotone.measure_iUnion fun m m' hm ↦ ball_subset_ball (by exact_mod_cast hm)]
  refine iSup_le fun m ↦ ?_
  calc Λ (ball 0 m) ≤ Λ (ball 0 (n + m : ℕ)) := measure_mono (ball_subset_ball (by simp))
    _ = Λ (ball (((n + m : ℕ) : ℝ) • v) (n + m : ℕ)) := (Λ.addHaar_ball_center _ _).symm
    _ ≤ Λ (region v n) := measure_mono fun _ ha ↦ mem_region.2 ⟨n + m, n.le_add_right m, ha⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On the ball of centre `k • v` and radius `k`, a continuous linear functional `f` with
`f v > ‖f‖ + 1` exceeds `k`. -/
private theorem lt_apply_of_mem_ball_smul {f : StrongDual ℝ E} {v a : E} {k : ℝ}
    (hv : ‖f‖ + 1 < f v) (ha : a ∈ ball (k • v) k) : k < f a := by
  have hk : 0 < k := pos_of_mem_ball ha
  have hle : |f (a - k • v)| ≤ ‖f‖ * k := by
    rw [← Real.norm_eq_abs]
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (mem_ball_iff_norm.1 ha).le
      (norm_nonneg f))
  have heq : f a = k * f v + f (a - k • v) := by
    rw [map_sub, map_smul, smul_eq_mul]
    ring
  nlinarith [abs_le.1 hle, mul_lt_mul_of_pos_left hv hk]

/-- **The points of a stationary Poisson process have full convex hull.** For a Poisson random
measure on a nontrivial finite-dimensional real normed space whose intensity is an additive Haar
measure, for instance `γ` times Lebesgue measure with `γ > 0`, the convex hull of the atoms is
almost surely the whole space. -/
theorem IsPoissonRandomMeasure.ae_convexHull_positiveSingletons_eq_univ [Nontrivial E]
    (h : IsPoissonRandomMeasure P N Λ) :
    ∀ᵐ ω ∂P, convexHull ℝ (N ω).positiveSingletons = univ := by
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense E
  have : Countable D := hDc.to_subtype
  -- For each `v ∈ D` and `n`, the region `R(v, n)` has infinite intensity, so it almost surely
  -- contains an atom.
  have hocc (v : D) (n : ℕ) : ∀ᵐ ω ∂P,
      ¬ Disjoint (region (v : E) n) (N ω).positiveSingletons := by
    have hvoid :=
      h.measure_setOf_disjoint_positiveSingletons (isOpen_region (v : E) n).measurableSet
    rw [measure_region_eq_top, ENNReal.expNeg_top, ENNReal.coe_zero] at hvoid
    exact measure_eq_zero_iff_ae_notMem.1 hvoid
  filter_upwards [ae_all_iff.2 fun v ↦ ae_all_iff.2 (hocc v)] with ω hω
  refine TauCeti.convexHull_eq_univ_iff.2 fun f hf c ↦ ?_
  -- A point `v ∈ D` with `f v > ‖f‖ + 1`, from the nonempty open set where this holds.
  obtain ⟨w, hw⟩ := ContinuousLinearMap.exists_ne_zero hf
  have hw' : ‖f‖ + 1 < f (((‖f‖ + 2) / f w) • w) := by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hw]
    linarith
  obtain ⟨v, hvD, hv⟩ := hD.exists_mem_open
    (isOpen_lt (continuous_const (y := ‖f‖ + 1)) f.continuous) ⟨_, hw'⟩
  obtain ⟨n, hn⟩ := exists_nat_ge c
  obtain ⟨a, haR, ha⟩ := not_disjoint_iff.1 (hω ⟨v, hvD⟩ n)
  obtain ⟨k, hnk, hk⟩ := mem_region.1 haR
  exact ⟨a, ha, (hn.trans (Nat.cast_le.2 hnk)).trans_lt (lt_apply_of_mem_ball_smul hv hk)⟩

end TauCeti.Probability
