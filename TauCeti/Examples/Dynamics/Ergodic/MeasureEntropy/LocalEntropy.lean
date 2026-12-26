/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.LocalEntropy
public import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Bernoulli
public import Mathlib.Topology.MetricSpace.PiNat
import TauCeti.Dynamics.Ergodic.MeasureEntropy.Equicontinuous
import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Generator
import TauCeti.Examples.Dynamics.Ergodic.MeasureEntropy.Information

/-!
# Worked examples: local entropy

Checks for the local entropies `TauCeti.lowerLocalEntropy` and `TauCeti.upperLocalEntropy` and the
Brin–Katok formula:

* For an isometry both local entropies are `0` on the support of the measure, as is the entropy.
* For the one-sided fair Bernoulli shift, with the distance `2⁻¹ ^ k` between paths that first
  differ at the coordinate `k`, the Bowen ball `B_n(x, 2⁻¹ ^ m)` is the cylinder of the first
  `n + m` coordinates of `x`, of measure `2⁻¹ ^ (n + m)`. So both local entropies are `log 2` at
  every point, which is the entropy.
* With balls in place of Bowen balls the rates of decay are `0` on the support of the measure for
  every system (`TauCeti.tendsto_atomInformation_measure_ball_div_atTop_zero`), also for the
  Bernoulli shift, so the definition has to use the dynamics.
-/

public section

open MeasureTheory Filter Topology Real TauCeti TauCeti.Probability
open scoped ENNReal

namespace TauCeti.MeasureEntropyExamples

/-! ### Isometries -/

/-- **Check.** An isometry of a compact metric space has local entropies `0` on the support of an
invariant probability, and entropy `0`. -/
theorem localEntropy_isometry {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    [BorelSpace X] {ν : Measure X} [IsProbabilityMeasure ν] {T : X → X} (hT : Isometry T)
    (hν : MeasurePreserving T ν ν) :
    (∀ x ∈ ν.support, lowerLocalEntropy ν T x = 0 ∧ upperLocalEntropy ν T x = 0) ∧
      measureEntropy ν T = 0 := by
  refine ⟨fun x hx ↦ ?_, hT.lipschitzWith.measureEntropy_eq_zero hν⟩
  exact ⟨hT.lipschitzWith.lowerLocalEntropy_eq_zero hx,
    hT.lipschitzWith.upperLocalEntropy_eq_zero hx⟩

/-! ### The fair Bernoulli shift -/

attribute [local instance] PiNat.metricSpace

/-- The cylinder of the first `N` coordinates of a path has measure `2⁻¹ ^ N` under the fair
Bernoulli law. -/
theorem fairBernoulli_cylinder (x : ℕ → Bool) (N : ℕ) :
    fairBernoulli (PiNat.cylinder x N) = 2⁻¹ ^ N := by
  -- The cylinder is the atom of the itinerary of length `N`.
  have hset : PiNat.cylinder x N = (fun (y : ℕ → Bool) (i : Fin N) ↦ y i) ⁻¹'
      {(fun (y : ℕ → Bool) (i : Fin N) ↦ y i) x} := by
    ext y
    simp only [PiNat.mem_cylinder_iff, Set.mem_preimage, Set.mem_singleton_iff, funext_iff,
      Fin.forall_iff]
  rw [hset, ← iteratedPartitionLabel_shift_coordZero]
  exact fairBernoulli_iteratedPartitionLabel_preimage_singleton N x

/-- **Check.** For `0 < n`, the Bowen ball `B_n(x, 2⁻¹ ^ m)` of the shift is the cylinder of the
first `n + m` coordinates of `x`. -/
theorem bowenBall_shift_eq_cylinder (x : ℕ → Bool) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    {y | ∀ k < n, dist ((shift Bool)^[k] x) ((shift Bool)^[k] y) < (1 / 2 : ℝ) ^ m} =
      PiNat.cylinder x (n + m) := by
  ext y
  rw [PiNat.mem_cylinder_iff]
  refine ⟨fun h i hi ↦ ?_, fun h k hk ↦ ?_⟩
  · -- The coordinate `i` is read by the shift at the time `k = min i (n - 1)`.
    have hk : min i (n - 1) < n := by omega
    have := PiNat.apply_eq_of_dist_lt (h _ hk) (i := i - min i (n - 1)) (by omega)
    rw [shift_iterate_apply, shift_iterate_apply] at this
    rw [show i = i - min i (n - 1) + min i (n - 1) by omega]
    exact this.symm
  · have hcyl : (shift Bool)^[k] x ∈ PiNat.cylinder ((shift Bool)^[k] y) (m + 1) := by
      rw [PiNat.mem_cylinder_iff]
      intro i hi
      rw [shift_iterate_apply, shift_iterate_apply]
      exact (h _ (by omega)).symm
    exact (PiNat.mem_cylinder_iff_dist_le.1 hcyl).trans_lt
      (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) m.lt_succ_self)

/-- The rate of decay of the measures of the Bowen balls of radius `2⁻¹ ^ m` of the fair Bernoulli
shift is `log 2`, for every `m` and at every point. -/
theorem tendsto_atomInformation_bowenBall_shift (x : ℕ → Bool) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ atomInformation (fairBernoulli
      {y | ∀ k < n, dist ((shift Bool)^[k] x) ((shift Bool)^[k] y) < (1 / 2 : ℝ) ^ m}) / n)
      atTop (𝓝 (ENNReal.ofReal (log 2))) := by
  have hreal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (log 2 + log 2 * m / n)) atTop
      (𝓝 (ENNReal.ofReal (log 2))) := by
    simpa using ENNReal.tendsto_ofReal
      ((tendsto_const_nhds (x := log 2)).add (tendsto_const_div_atTop_nhds_zero_nat (log 2 * m)))
  refine hreal.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : log 2 + log 2 * m / n = log 2 * (n + m : ℕ) / n := by
    push_cast
    field_simp
  rw [bowenBall_shift_eq_cylinder x hn m, fairBernoulli_cylinder, atomInformation_pow,
    atomInformation_half]
  simp only [h, ENNReal.ofReal_div_of_pos hn', ENNReal.ofReal_mul (log_nonneg one_le_two),
    ENNReal.ofReal_natCast]

/-- **Check.** Both local entropies of the fair Bernoulli shift are `log 2` at every point. -/
theorem localEntropy_fairBernoulli (x : ℕ → Bool) :
    lowerLocalEntropy fairBernoulli (shift Bool) x = ENNReal.ofReal (log 2) ∧
      upperLocalEntropy fairBernoulli (shift Bool) x = ENNReal.ofReal (log 2) := by
  have hlow : ENNReal.ofReal (log 2) ≤ lowerLocalEntropy fairBernoulli (shift Bool) x := by
    rw [lowerLocalEntropy_def, ← (tendsto_atomInformation_bowenBall_shift x 0).liminf_eq]
    exact le_iSup₂_of_le ((1 / 2 : ℝ) ^ 0) (by positivity) le_rfl
  have hup : upperLocalEntropy fairBernoulli (shift Bool) x ≤ ENNReal.ofReal (log 2) := by
    rw [upperLocalEntropy_def]
    refine iSup₂_le fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
    rw [← (tendsto_atomInformation_bowenBall_shift x m).limsup_eq]
    exact limsup_le_limsup (.of_forall fun n ↦ atomInformation_bowenBall_div_anti hm.le n)
  have hle := lowerLocalEntropy_le_upperLocalEntropy fairBernoulli (shift Bool) x
  exact ⟨le_antisymm (hle.trans hup) hlow, le_antisymm hup (hlow.trans hle)⟩

/-- **Check.** The lower local entropy of the fair Bernoulli shift is its entropy, as the Brin–Katok
formula says. -/
theorem lowerLocalEntropy_fairBernoulli_eq_measureEntropy (x : ℕ → Bool) :
    lowerLocalEntropy fairBernoulli (shift Bool) x =
      measureEntropy fairBernoulli (shift Bool) := by
  rw [(localEntropy_fairBernoulli x).1, measureEntropy_fairBernoulli]

/-- Every path lies in the support of the fair Bernoulli law: its cylinders have positive
measure. -/
theorem mem_support_fairBernoulli (x : ℕ → Bool) : x ∈ fairBernoulli.support := by
  refine (Measure.mem_support_iff_forall x).2 fun U hU ↦ ?_
  obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num)
  have hsub : PiNat.cylinder x m ⊆ U := fun y hy ↦
    hU ((PiNat.mem_cylinder_iff_dist_le.1 hy).trans_lt hm)
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [fairBernoulli_cylinder]
  exact ENNReal.pow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) m

/-- **Check.** With the balls `B(x, ε)` in place of the Bowen balls, the rates of decay for the fair
Bernoulli shift are `0` at every point, and not the entropy `log 2`; this is the case of
`TauCeti.tendsto_atomInformation_measure_ball_div_atTop_zero`, which holds for every system. -/
theorem tendsto_atomInformation_ball_fairBernoulli (x : ℕ → Bool) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ atomInformation (fairBernoulli (Metric.ball x ε)) / n) atTop (𝓝 0) :=
  tendsto_atomInformation_measure_ball_div_atTop_zero (mem_support_fairBernoulli x) hε

end TauCeti.MeasureEntropyExamples
