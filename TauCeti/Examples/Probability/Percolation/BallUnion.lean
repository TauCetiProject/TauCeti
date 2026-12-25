/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Cluster
public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
# Worked examples: unions of balls and percolation

Two configurations of unit balls, one that does not connect and one that percolates, and a
negative control for the superposition of Boolean models.

* `TauCeti.two_notMem_originCluster`: in `ℝ`, the balls of radius `1` centred at `0` and `2` are
  tangent. They are open, so they do not meet, and `2` is not in the cluster of the origin. With
  closed balls the union would be an interval.
* `TauCeti.percolates_sum_dirac_zsmul`: in a real normed space, unit balls centred at the integer
  multiples of a unit vector cover a line, so they percolate.
* `TauCeti.map_add_self_booleanLaw_ne`: adding a sample of the Boolean model to itself doubles
  every mass, which is not the model at twice the intensity: every count of the doubled
  configuration is even, while at intensity `2 * γ > 0` the cylinder over the unit ball carries
  exactly one point with positive probability. Superposition (`TauCeti.booleanLaw_add`) needs
  independent summands.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set Metric TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

/-- The open unit balls of `ℝ` centred at `0` and `2` are tangent, and `2` is not in the cluster of
the origin. -/
theorem two_notMem_originCluster :
    (2 : ℝ) ∉ (dirac ((0 : ℝ), (1 : ℝ)) + dirac ((2 : ℝ), (1 : ℝ))).originCluster := by
  intro h
  rw [originCluster_def] at h
  have h0 := connectedComponentIn_nonempty_iff.1 ⟨_, h⟩
  -- The component is an interval containing `0` and `2`, hence the uncovered point `1`.
  have h1 := connectedComponentIn_subset _ _ (isPreconnected_connectedComponentIn.Icc_subset
    (mem_connectedComponentIn h0) h (show (1 : ℝ) ∈ Icc 0 2 by norm_num))
  norm_num [ballUnion_add, Real.dist_eq] at h1

/-- Unit balls centred at the integer multiples of a unit vector percolate. -/
theorem percolates_sum_dirac_zsmul {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {v : E} (hv : ‖v‖ = 1) :
    (sum fun k : ℤ ↦ dirac ((k : ℝ) • v, (1 : ℝ))).Percolates := by
  have hline : range (fun t : ℝ ↦ t • v) ⊆
      (sum fun k : ℤ ↦ dirac ((k : ℝ) • v, (1 : ℝ))).originCluster := by
    rw [originCluster_def]
    refine (isPreconnected_range (by fun_prop)).subset_connectedComponentIn ⟨0, zero_smul ℝ v⟩ ?_
    rintro _ ⟨t, rfl⟩
    rw [ballUnion_sum]
    refine mem_iUnion.2 ⟨round t, ?_⟩
    rw [mem_ballUnion_iff, dirac_apply_of_mem]
    · exact one_ne_zero
    · simp only [mem_ofPred_eq, dist_eq_norm, ← sub_smul, norm_smul, hv, mul_one, Real.norm_eq_abs]
      exact (abs_sub_round t).trans_lt (by norm_num)
  rw [percolates_iff]
  intro hb
  obtain ⟨C, hC⟩ := (hb.subset hline).exists_norm_le
  have := hC _ ⟨|C| + 1, rfl⟩
  rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
  linarith [le_abs_self C]

/-- The measurability of the percolation event applies to Euclidean space. -/
example (d : ℕ) : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) | μ.Percolates} :=
  measurableSet_setOf_percolates

/-- The Boolean model at intensity `0` does not percolate. -/
example (d : ℕ) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    booleanLaw d 0 ν {μ | μ.Percolates} = 0 :=
  booleanLaw_zero_setOf_percolates d ν

/-- Negative control for superposition: adding a sample of the Boolean model to itself is not
the model at twice the intensity. -/
theorem map_add_self_booleanLaw_ne {d : ℕ} {γ : ℝ≥0} (hγ : γ ≠ 0) (ν : Measure ℝ)
    [IsProbabilityMeasure ν] :
    (booleanLaw d γ ν).map (fun μ ↦ μ + μ) ≠ booleanLaw d (2 * γ) ν := by
  set A : Set (EuclideanSpace ℝ (Fin d) × ℝ) := ball 0 1 ×ˢ univ
  have hA : MeasurableSet A := measurableSet_ball.prod MeasurableSet.univ
  have hvol (c : ℝ≥0) : (c • (volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν) A =
      c * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
    simp [A, prod_prod]
  have hfin (c : ℝ≥0) : (c • (volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν) A < ∞ := by
    rw [hvol]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top
  have hB : MeasurableSet {μ : Measure (EuclideanSpace ℝ (Fin d) × ℝ) | μ A = 1} :=
    measurable_coe hA (measurableSet_singleton 1)
  -- In the doubled configuration the count of `A` is twice a natural number, never `1`.
  have h1 : (booleanLaw d γ ν).map (fun μ ↦ μ + μ) {μ | μ A = 1} = 0 := by
    rw [map_apply (by fun_prop) hB, measure_eq_zero_iff_ae_notMem]
    filter_upwards [(isPoissonRandomMeasure_booleanLaw d γ ν).ae_exists_eq_natCast hA (hfin γ)]
      with μ ⟨n, hn⟩ hμ
    simp only [mem_preimage, mem_ofPred_eq, add_apply, id_eq] at hn hμ
    rw [hn] at hμ
    norm_cast at hμ
    omega
  -- At intensity `2 * γ` the count of `A` is Poisson with a positive rate.
  have h2 : booleanLaw d (2 * γ) ν {μ | μ A = 1} ≠ 0 := by
    have hlaw := (isPoissonRandomMeasure_booleanLaw d (2 * γ) ν).hasLaw hA (hfin _)
    have hrate : (((2 * γ : ℝ≥0) • (volume : Measure (EuclideanSpace ℝ (Fin d))).prod ν)
        A).toNNReal ≠ 0 := by
      rw [hvol, ENNReal.toNNReal_ne_zero]
      exact ⟨mul_ne_zero (by simpa using hγ) (measure_ball_pos _ _ one_pos).ne',
        (ENNReal.mul_lt_top ENNReal.coe_lt_top measure_ball_lt_top).ne⟩
    have := hlaw.measure_eq (p := fun x ↦ x = 1) (measurableSet_singleton 1)
    simp only [id_eq] at this
    rw [this, show {x : ℝ≥0∞ | x = 1} = {1} from rfl,
      map_apply Measurable.of_discrete (measurableSet_singleton 1)]
    rw [show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {1} = {1} by ext n; simp]
    exact (poissonMeasure_singleton_ne_zero_iff _ 1).2 (Or.inl hrate)
  exact fun h ↦ h2 (h ▸ h1)

end TauCeti
