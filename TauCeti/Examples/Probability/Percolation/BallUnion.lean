/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Percolation.BallUnion.Cluster
public import TauCeti.Probability.Percolation.BallUnion.BooleanLaw
public import TauCeti.Probability.Percolation.BallUnion.VolumeFraction
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.SpecialFunctions.Exp.Negative
import TauCeti.Probability.Percolation.BallUnion.Covering
import TauCeti.Probability.Percolation.BallUnion.Subcritical
import TauCeti.Probability.PointProcess.Poisson.Laplace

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
* `TauCeti.booleanCriticalIntensity_twoPowRadiusLaw`: on the line, when the radius is `2 ^ n` with
  probability `2 ^ (-n - 1)`, its mean is infinite and there is no subcritical phase; balls of
  constant radius `1` have one.
* With that radius law on the line there is no Boolean model with compact grains of finite mean
  parallel volumes.
* In the plane, unit discs at intensity `γ` cover a given point with probability `1 - exp (-π γ)`.
* A negative control for the covering dichotomy in dimension `0`: the one-point space is covered
  with probability `1 - exp (-1)`, neither `0` nor `1`, at intensity `1` with radius `1`.
-/

public section

open MeasureTheory Measure ProbabilityTheory Set Metric TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal

attribute [local instance] TauCeti.compactsMeasurableSpace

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
    rw [this, ofPred_eq_eq_singleton, map_apply Measurable.of_discrete (measurableSet_singleton 1)]
    rw [show (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {1} = {1} by ext n; simp]
    exact (poissonMeasure_singleton_ne_zero_iff _ 1).2 (Or.inl hrate)
  exact fun h ↦ h2 (h ▸ h1)

/-- With balls of radius `1` the Boolean model has a subcritical phase in every dimension. -/
example (d : ℕ) : 0 < booleanCriticalIntensity d (dirac 1) := by
  simp [booleanCriticalIntensity_pos_iff]

/-- The law of a radius which is `2 ^ n` with probability `2 ^ (-n - 1)`, for `n = 0, 1, …`. -/
noncomputable def twoPowRadiusLaw : Measure ℝ :=
  sum fun n : ℕ ↦ (2⁻¹ : ℝ≥0∞) ^ (n + 1) • dirac ((2 : ℝ) ^ n)

instance : IsProbabilityMeasure twoPowRadiusLaw :=
  ⟨by simp [twoPowRadiusLaw, ENNReal.tsum_geometric_add_one,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]⟩

/-- The radius law `TauCeti.twoPowRadiusLaw` has infinite mean. -/
theorem lintegral_ofReal_twoPowRadiusLaw : ∫⁻ ρ, ENNReal.ofReal ρ ∂twoPowRadiusLaw = ∞ := by
  -- Every radius contributes `1 / 2` to the mean.
  have hterm (n : ℕ) : (2⁻¹ : ℝ≥0∞) ^ (n + 1) * 2 ^ n = 2⁻¹ := by
    rw [pow_succ', mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_pow, mul_one]
  simp [twoPowRadiusLaw, lintegral_sum_measure, ENNReal.ofReal_pow, hterm]

/-- On the line, the radius law `TauCeti.twoPowRadiusLaw` has infinite mean, and its critical
intensity is `0`. -/
theorem booleanCriticalIntensity_twoPowRadiusLaw :
    booleanCriticalIntensity 1 twoPowRadiusLaw = 0 := by
  refine nonpos_iff_eq_zero.1 (not_lt.1 fun h ↦ ((booleanCriticalIntensity_pos_iff _ _).1 h).ne ?_)
  simpa using lintegral_ofReal_twoPowRadiusLaw

/-- On the line, a Boolean model with compact grains of finite mean parallel volumes whose grains
are the intervals `[-R, R]` cannot have the radius law `TauCeti.twoPowRadiusLaw`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {κ : Ω → ℕ∞}
    {X : Ω → ℕ → EuclideanSpace ℝ (Fin 1)}
    {G : Ω → ℕ → NonemptyCompacts (EuclideanSpace ℝ (Fin 1))} {γ : ℝ}
    {Q : Measure (NonemptyCompacts (EuclideanSpace ℝ (Fin 1)))}
    {R : NonemptyCompacts (EuclideanSpace ℝ (Fin 1)) → ℝ} (h : IsBooleanModel P κ X G γ Q)
    (hR : ∀ᵐ K : NonemptyCompacts (EuclideanSpace ℝ (Fin 1)) ∂Q,
      (K : Set (EuclideanSpace ℝ (Fin 1))) = closedBall 0 (R K)) :
    Q.map R ≠ twoPowRadiusLaw := by
  intro hQ
  refine (h.lintegral_ofReal_radius_pow_lt_top hR).ne ?_
  rw [← lintegral_ofReal_twoPowRadiusLaw, ← hQ,
    lintegral_map' (by fun_prop) (aemeasurable_of_ae_coe_eq_closedBall hR)]
  simp

/-- In the plane, unit discs at intensity `γ` cover a given point with probability
`1 - exp (-π γ)`. -/
example (γ : ℝ≥0) (x : EuclideanSpace ℝ (Fin 2)) :
    booleanLaw 2 γ (dirac 1) {μ | x ∈ μ.ballUnion} =
      1 - ENNReal.expNeg (γ * ENNReal.ofReal Real.pi) := by
  have h := (isPoissonRandomMeasure_booleanLaw 2 γ
    (dirac 1)).measure_mem_ballUnion_eq_one_sub_expNeg x
  simpa [EuclideanSpace.volume_ball_fin_two, ENNReal.ofNNReal_toNNReal] using h

/-- Negative control for the covering dichotomy: in dimension `0`, with radius `1` and intensity
`1`, the balls cover the one-point space with probability `1 - exp (-1)`. -/
example :
    booleanLaw 0 1 (dirac 1) {μ | μ.ballUnion = univ} = 1 - ENNReal.expNeg 1 := by
  have hA : MeasurableSet {p : EuclideanSpace ℝ (Fin 0) × ℝ | dist 0 p.1 < p.2} :=
    measurableSet_lt (measurable_const.dist measurable_fst) measurable_snd
  have h := (isPoissonRandomMeasure_booleanLaw 0 1
    (dirac 1)).measure_apply_ne_zero_eq_one_sub_expNeg hA
  have hΛ : ((1 : ℝ≥0) • (volume : Measure (EuclideanSpace ℝ (Fin 0))).prod (dirac 1))
      {p | dist 0 p.1 < p.2} = 1 := by
    rw [one_smul, prod_apply hA]
    simp [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0)), volume_euclideanSpace_eq_dirac]
  rw [hΛ] at h
  rw [← h]
  congr 1
  ext μ
  simp only [mem_ofPred_eq, id, ← mem_ballUnion_iff, eq_univ_iff_forall]
  exact ⟨fun h ↦ h 0, fun h x ↦ Subsingleton.elim 0 x ▸ h⟩

end TauCeti
