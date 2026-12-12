/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.Finite.Strauss.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.MeasureTheory.Measure.Support
import TauCeti.Analysis.SpecificLimits.Normed
import TauCeti.Probability.Independence.InfinitePi

/-!
# Integrability of the Strauss function

The Strauss function `h(x) = β ^ n(x) * γ ^ s_R(x)` of
`TauCeti/Probability/PointProcess/Finite/Strauss/Basic.lean` has a finite integral against the
Poisson reference law for `γ ≤ 1`. This file treats the other cases.

* **Non-integrability for `γ > 1`.** On a separable metric space, if `μ` gives no mass to points
  of the window `W`, `0 < μ(W) < ∞`, `β > 0` and `R > 0`, then `∫ h d(poissonConfigLaw μ W) = ∞`
  (Kelly and Ripley). Some ball `B` of radius `R / 2` has `μ(W ∩ B) > 0`, the configurations of
  `n` points in `B` have `n (n - 1) / 2` close pairs, and the terms
  `(β μ(W ∩ B))ⁿ γ^{n (n - 1) / 2} / n!` of the Poisson series are unbounded.
* **A fixed number of points.** Against the tuple measure `(μ|W)ⁿ`, the function
  `x ↦ h(toConfig x)` has finite integral for every `γ` when `μ(W) < ∞`, since it is at most
  `max(1, β)ⁿ max(1, γ)^{n (n - 1) / 2}`; positive integral when `β, γ > 0` and `μ(W) > 0`, since
  it is at least `min(1, β)ⁿ min(1, γ)^{n (n - 1) / 2}`; and for `γ = 0`, `β > 0` and `μ`
  giving no mass to points of the window, positive integral exactly when the tuples whose
  entries are pairwise more than `R` apart have positive measure.

## Main results

* `TauCeti.Probability.straussDensity_le_of_card_le`,
  `TauCeti.Probability.le_straussDensity_of_card_le`: the bounds on configurations of at most `n`
  points.
* `MeasureTheory.Measure.expNeg_mul_le_lintegral_straussDensity_poissonConfigLaw`: the lower
  bound by the configurations of `n` points in a set of diameter at most `R`.
* `MeasureTheory.Measure.strauss_lintegral_eq_top`: non-integrability for `γ > 1`.
* `MeasureTheory.Measure.lintegral_straussDensity_toConfig_lt_top`,
  `MeasureTheory.Measure.lintegral_straussDensity_toConfig_pos`,
  `MeasureTheory.Measure.lintegral_straussDensity_zero_toConfig_pos_iff`, and their conjunction
  `MeasureTheory.Measure.strauss_fixed_number`: a fixed number of points.

## References

* F. P. Kelly, B. D. Ripley, *A note on Strauss' model for clustering*, Biometrika 63 (1976),
  357–360.
* J. Møller, R. P. Waagepetersen, *Statistical Inference and Simulation for Spatial Point
  Processes*, Chapman & Hall/CRC, 2004, Example 6.1 and (6.15).
* M. N. M. van Lieshout, *Markov Point Processes and Their Applications*, Imperial College
  Press, 2000, Theorem 4.1 and its proof, pp. 117–118.

The non-integrability and the finiteness for a fixed number of points are adapted from
B. Braams, `lean-MSSS` (<https://github.com/bjbraams/lean-MSSS>), file
`MSSS/GibbsPointProcesses/Finite.lean` (`strauss_not_normalisable`,
`strauss_fixed_number_integrable`, `tsum_ofReal_mul_pow_quadratic_div_factorial_eq_top`).
-/

public section

open Filter Topology Finset MeasureTheory
open scoped NNReal ENNReal

namespace TauCeti

namespace Probability

variable {S : Type*} [Dist S]

/-- On a configuration of at most `n` points the Strauss function is at most
`max(1, β)ⁿ max(1, γ)^{n.choose 2}`. -/
theorem straussDensity_le_of_card_le (β γ : ℝ≥0) (R : ℝ) {x : Finset S} {n : ℕ}
    (hx : #x ≤ n) : straussDensity β γ R x ≤ max 1 β ^ n * max 1 γ ^ n.choose 2 := by
  rw [straussDensity_def]
  exact mul_le_mul'
    ((pow_le_pow_left₀ zero_le (le_max_right 1 β) _).trans
      (pow_le_pow_right₀ (le_max_left 1 β) hx))
    ((pow_le_pow_left₀ zero_le (le_max_right 1 γ) _).trans
      (pow_le_pow_right₀ (le_max_left 1 γ)
        ((closePairs_le_choose R x).trans (Nat.choose_le_choose 2 hx))))

/-- On a configuration of at most `n` points the Strauss function is at least
`min(1, β)ⁿ min(1, γ)^{n.choose 2}`. -/
theorem le_straussDensity_of_card_le (β γ : ℝ≥0) (R : ℝ) {x : Finset S} {n : ℕ}
    (hx : #x ≤ n) : min 1 β ^ n * min 1 γ ^ n.choose 2 ≤ straussDensity β γ R x := by
  rw [straussDensity_def]
  exact mul_le_mul'
    ((pow_le_pow_of_le_one zero_le (min_le_left 1 β) hx).trans
      (pow_le_pow_left₀ zero_le (min_le_right 1 β) _))
    ((pow_le_pow_of_le_one zero_le (min_le_left 1 γ)
      ((closePairs_le_choose R x).trans (Nat.choose_le_choose 2 hx))).trans
        (pow_le_pow_left₀ zero_le (min_le_right 1 γ) _))

end Probability

end TauCeti

namespace MeasureTheory.Measure

open TauCeti TauCeti.Probability Metric
open scoped TauCeti.FiniteConfiguration

variable {S : Type*}

/-- **A fixed number of points, finiteness.** For a window of finite measure, the Strauss
function of the configuration of an `n`-tuple has finite integral against `(μ|W)ⁿ`, for all
`β`, `γ` and `R`. -/
theorem lintegral_straussDensity_toConfig_lt_top [Dist S] [MeasurableSpace S] (μ : Measure S)
    {W : Set S} (hW : μ W ≠ ∞) (β γ : ℝ≥0) (R : ℝ) (n : ℕ) :
    ∫⁻ x, straussDensity β γ R (toConfig x) ∂Measure.pi (fun _ : Fin n => μ.restrict W) < ∞ := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  refine (lintegral_mono fun x => ENNReal.coe_le_coe.2
    (straussDensity_le_of_card_le β γ R (card_toConfig_le x))).trans_lt ?_
  rw [lintegral_const]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)

/-- **A fixed number of points, positivity.** For `β, γ > 0` and a window of positive measure
on which `μ` is σ-finite, the Strauss function of the configuration of an `n`-tuple has positive
integral against `(μ|W)ⁿ`. -/
theorem lintegral_straussDensity_toConfig_pos [Dist S] [MeasurableSpace S] (μ : Measure S)
    {W : Set S} [SigmaFinite (μ.restrict W)] (hW0 : μ W ≠ 0) {β γ : ℝ≥0} (R : ℝ) (hβ : β ≠ 0)
    (hγ : γ ≠ 0) (n : ℕ) :
    0 < ∫⁻ x, straussDensity β γ R (toConfig x) ∂Measure.pi (fun _ : Fin n => μ.restrict W) := by
  have hc : ((min 1 β ^ n * min 1 γ ^ n.choose 2 : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    simp [hβ, hγ]
  refine (ENNReal.mul_pos hc ?_).trans_le ((lintegral_const _).symm.trans_le
    (lintegral_mono fun x => ENNReal.coe_le_coe.2
      (le_straussDensity_of_card_le β γ R (card_toConfig_le x))))
  simp [Measure.pi_univ, hW0]

/-- **A fixed number of points, the hard-core case.** For `γ = 0`, `β > 0`, a window on which
`μ` is σ-finite and `μ` giving no mass to points of the window, the Strauss function of the
configuration of an `n`-tuple has positive integral against `(μ|W)ⁿ` exactly when the tuples
whose entries are pairwise more than `R` apart have positive measure. -/
theorem lintegral_straussDensity_zero_toConfig_pos_iff [MetricSpace S]
    [TopologicalSpace.SeparableSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]
    (μ : Measure S) {W : Set S} [SigmaFinite (μ.restrict W)] [NullSingletonClass (μ.restrict W)]
    {β : ℝ≥0} (R : ℝ) (hβ : β ≠ 0) (n : ℕ) :
    0 < ∫⁻ x, straussDensity β 0 R (toConfig x) ∂Measure.pi (fun _ : Fin n => μ.restrict W) ↔
      0 < Measure.pi (fun _ : Fin n => μ.restrict W)
        {x | ∀ i j, i ≠ j → R < dist (x i) (x j)} := by
  classical
  set E : Set (Fin n → S) := {x | ∀ i j, i ≠ j → R < dist (x i) (x j)}
  have hE : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simpa [hij] using
        measurableSet_lt measurable_const ((measurable_pi_apply i).dist (measurable_pi_apply j))
  -- On injective tuples the integrand is `βⁿ` on `E` and `0` off it.
  have hae : (fun x => (straussDensity β 0 R (toConfig x) : ℝ≥0∞))
      =ᵐ[Measure.pi fun _ : Fin n => μ.restrict W] E.indicator fun _ => (β : ℝ≥0∞) ^ n := by
    filter_upwards [ae_injective_pi fun _ : Fin n => μ.restrict W] with x hx
    rw [straussDensity_zero_right, card_toConfig_of_injective hx]
    by_cases h : x ∈ E
    · rw [ite_eq_left ((pairwise_coe_toConfig_iff hx).2 h), Set.indicator_of_mem h,
        ENNReal.coe_pow]
    · rw [ite_eq_right (mt (pairwise_coe_toConfig_iff hx).1 h), Set.indicator_of_notMem h,
        ENNReal.coe_zero]
  rw [lintegral_congr_ae hae, lintegral_indicator_const hE, ENNReal.mul_pos_iff,
    and_iff_right (ENNReal.pow_pos (ENNReal.coe_pos.2 (pos_iff_ne_zero.2 hβ)) n)]

/-- **A fixed number of points.** For `β > 0` and a window of finite measure to whose points `μ`
gives no mass, the Strauss function of the configuration of an `n`-tuple has finite integral
against `(μ|W)ⁿ` for every `γ`; positive integral for `γ > 0` when `μ(W) > 0`; and for `γ = 0`
positive integral exactly when the tuples whose entries are pairwise more than `R` apart have
positive measure. -/
theorem strauss_fixed_number [MetricSpace S] [TopologicalSpace.SeparableSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞) {β γ : ℝ≥0} (R : ℝ) (hβ : 0 < β)
    (n : ℕ) :
    ∫⁻ x, straussDensity β γ R (toConfig x) ∂Measure.pi (fun _ : Fin n => μ.restrict W) < ∞ ∧
      (0 < γ → 0 < μ W →
        0 < ∫⁻ x, straussDensity β γ R (toConfig x)
          ∂Measure.pi (fun _ : Fin n => μ.restrict W)) ∧
      (γ = 0 →
        (0 < ∫⁻ x, straussDensity β γ R (toConfig x)
            ∂Measure.pi (fun _ : Fin n => μ.restrict W) ↔
          0 < Measure.pi (fun _ : Fin n => μ.restrict W)
            {x | ∀ i j, i ≠ j → R < dist (x i) (x j)})) := by
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  refine ⟨lintegral_straussDensity_toConfig_lt_top μ hW β γ R n,
    fun hγ hW0 => lintegral_straussDensity_toConfig_pos μ hW0.ne' R hβ.ne' hγ.ne' n,
    fun hγ => ?_⟩
  subst hγ
  exact lintegral_straussDensity_zero_toConfig_pos_iff μ R hβ.ne' n

/-- **Configurations in a set of diameter at most `R`.** If the points of a measurable set `B`
are pairwise within distance `R`, the configurations of `n` points of `B` have `n.choose 2`
close pairs, so the `n`-point term of the Poisson series bounds the integral of the Strauss
function from below by `e^{-μ(W)} βⁿ γ^{n.choose 2} μ(W ∩ B)ⁿ / n!`. -/
theorem expNeg_mul_le_lintegral_straussDensity_poissonConfigLaw [PseudoMetricSpace S]
    [MeasurableSpace S] [MeasurableEq S] (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] {B : Set S} (hB : MeasurableSet B) {R : ℝ}
    (hBR : B.Pairwise fun ξ η => dist ξ η ≤ R) (β γ : ℝ≥0) (n : ℕ) :
    (ENNReal.expNeg (μ W) : ℝ≥0∞) *
        ((β : ℝ≥0∞) ^ n * (γ : ℝ≥0∞) ^ n.choose 2 * μ (W ∩ B) ^ n / n.factorial) ≤
      ∫⁻ x, straussDensity β γ R x ∂poissonConfigLaw μ W := by
  classical
  by_cases hW : μ W = ∞
  · simp [hW]
  have : IsFiniteMeasure (μ.restrict W) := isFiniteMeasure_restrict.2 hW
  -- The integrand is at least `βⁿ γ^{n.choose 2}` on the configurations of `n` points of `B`.
  let φ : ℕ → ℝ≥0∞ := fun k => (β : ℝ≥0∞) ^ k * (γ : ℝ≥0∞) ^ k.choose 2
  let g : Finset S → ℝ≥0∞ := {x | ∃ u ∈ x, u ∈ Bᶜ}ᶜ.indicator fun x => φ #x
  have hg : Measurable g := by
    refine Measurable.indicator ?_ (measurableSet_setOf_exists_mem_config hB.compl).compl
    exact (measurable_from_nat (f := φ)).comp (measurable_card (S := S))
  have hgf (x : Finset S) : g x ≤ straussDensity β γ R x := by
    by_cases hx : x ∈ {x : Finset S | ∃ u ∈ x, u ∈ Bᶜ}ᶜ
    · have hxB : (x : Set S) ⊆ B := fun u hu => not_not.1 fun h => hx ⟨u, hu, h⟩
      simp only [g]
      rw [Set.indicator_of_mem hx]
      simp [φ, straussDensity_def, closePairs_eq_choose (hBR.mono hxB)]
    · simp only [g]
      rw [Set.indicator_of_notMem hx]
      exact zero_le
  have hpi : ∫⁻ y, (Set.univ.pi fun _ : Fin n => B).indicator (fun _ => φ n) y
      ∂Measure.pi (fun _ : Fin n => μ.restrict W) ≤
        ∫⁻ x, straussDensity β γ R x ∂(Measure.pi fun _ : Fin n => μ.restrict W).map toConfig := by
    refine le_trans ?_ ((lintegral_map hg (measurable_toConfig n)).symm.trans_le
      (lintegral_mono hgf))
    -- Compare on injective tuples.
    refine lintegral_mono_ae ?_
    filter_upwards [ae_injective_pi fun _ : Fin n => μ.restrict W] with y hy
    by_cases hyB : y ∈ Set.univ.pi fun _ : Fin n => B
    · have hsub : toConfig y ∈ {x : Finset S | ∃ u ∈ x, u ∈ Bᶜ}ᶜ := by
        simpa [mem_toConfig] using fun i => hyB i (Set.mem_univ i)
      rw [Set.indicator_of_mem hyB]
      simp only [g]
      rw [Set.indicator_of_mem hsub, card_toConfig_of_injective hy]
    · simp [Set.indicator_of_notMem hyB]
  rw [lintegral_indicator_const (MeasurableSet.univ_pi fun _ => hB), Measure.pi_pi,
    Measure.restrict_apply hB, Set.inter_comm] at hpi
  rw [lintegral_poissonConfigLaw_eq_tsum]
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hpi zero_le).trans
    (le_tsum (fun k : ℕ => (ENNReal.expNeg (μ W) : ℝ≥0∞) / k.factorial * ∫⁻ x,
      straussDensity β γ R x ∂(Measure.pi fun _ : Fin k => μ.restrict W).map toConfig) n))
  simp only [φ, prod_const, card_univ, Fintype.card_fin]
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ring

/-- **Non-integrability of the Strauss function for `γ > 1`** (Kelly and Ripley). On a separable
metric space, if `μ` gives no mass to points of the window `W`, `0 < μ(W) < ∞`, `β > 0` and
`R > 0`, the Strauss function with `γ > 1` has infinite integral against the reference law
`poissonConfigLaw μ W`. -/
theorem strauss_lintegral_eq_top [MetricSpace S] [TopologicalSpace.SeparableSpace S]
    [MeasurableSpace S] [OpensMeasurableSpace S] (μ : Measure S) {W : Set S}
    [NullSingletonClass (μ.restrict W)] (hW : μ W ≠ ∞) (hW0 : 0 < μ W) {β γ : ℝ≥0} {R : ℝ}
    (hβ : 0 < β) (hR : 0 < R) (hγ : 1 < γ) :
    ∫⁻ x, straussDensity β γ R x ∂poissonConfigLaw μ W = ∞ := by
  -- Some ball of radius `R / 2` meets `W` in positive measure: take a point of the support of
  -- `μ|W`, which is nonempty in the second countable space `S`.
  obtain ⟨a, -, ha⟩ := nonempty_inter_support_of_pos (μ := μ.restrict W)
    (s := Set.univ) (by simpa using hW0)
  have hBR : (ball a (R / 2)).Pairwise fun ξ η => dist ξ η ≤ R := fun ξ hξ η hη _ => by
    have := dist_triangle_right ξ η a
    linarith [mem_ball.1 hξ, mem_ball.1 hη]
  set m : ℝ≥0 := (μ (W ∩ ball a (R / 2))).toNNReal
  have hm : (m : ℝ≥0∞) = μ (W ∩ ball a (R / 2)) :=
    ENNReal.coe_toNNReal ((measure_mono Set.inter_subset_left).trans_lt hW.lt_top).ne
  have hm0 : 0 < m := by
    rw [← ENNReal.coe_pos, hm, Set.inter_comm, ← Measure.restrict_apply measurableSet_ball]
    exact (mem_support_iff_forall a).1 ha _ (ball_mem_nhds a (half_pos hR))
  -- The lower bounds on the terms of the Poisson series tend to `∞`.
  have htend : Tendsto (fun n : ℕ => ((ENNReal.expNeg (μ W) * ((β * m) ^ n * γ ^ n.choose 2 /
      n.factorial) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 ∞) := by
    refine ENNReal.tendsto_coe_nhds_top.2 (Tendsto.const_mul_atTop ?_ ?_)
    · rw [pos_iff_ne_zero, ← ENNReal.coe_ne_zero]
      intro h0
      simpa [h0] using ENNReal.ofReal_exp_toReal_mul_expNeg_self hW
    · rw [← NNReal.tendsto_coe_atTop]
      simpa using tendsto_pow_mul_pow_choose_two_div_factorial_atTop
        (mul_pos (NNReal.coe_pos.2 hβ) (NNReal.coe_pos.2 hm0)) (NNReal.one_lt_coe.2 hγ)
  refine top_unique (le_of_tendsto' htend fun n => le_trans (le_of_eq ?_)
    (expNeg_mul_le_lintegral_straussDensity_poissonConfigLaw μ measurableSet_ball hBR β γ n))
  rw [← hm, ENNReal.coe_mul, ENNReal.coe_div (Nat.cast_ne_zero.2 n.factorial_ne_zero)]
  simp only [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_natCast, mul_pow]
  rw [mul_right_comm (_ ^ n)]

end MeasureTheory.Measure
