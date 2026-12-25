/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.MeanHittingTime.FundamentalMatrix
public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.MarkovChain.Period
import TauCeti.Probability.Kernel.Matrix.Spectral
import TauCeti.Probability.MarkovChain.Equilibrium
import TauCeti.Probability.MarkovChain.PoissonEquation.Mixing
import TauCeti.Probability.MarkovChain.RelaxationTime

/-!
# Hitting times from stationarity bound the mixing time

Let `κ` be a Markov kernel on a finite state space, reversible with respect to a probability `π`
and lazy: it stays at every state with probability at least `1 / 2`. This file proves

  `t_mix(1/4) ≤ 2 max_x E_π τ_x + 1`,

where `t_mix` is `Kernel.mixingTime` and `E_π τ_x` is the mean hitting time
`Kernel.meanHittingTime κ π {x}` of the state `x` from the stationary law, and more generally
`t_mix(ε) ≤ (8 ε²)⁻¹ max_x E_π τ_x + 1` for every `ε > 0`. Irreducibility is not assumed: if the
chain is not irreducible, some `E_π τ_x` is infinite.

For an irreducible aperiodic chain, reversible or not, `π(x) E_π τ_x` is the diagonal entry `Z x x`
of the fundamental matrix, hence the sum of the series `Σ_t (κ^t(x, {x}) - π {x})`. If the chain is
moreover lazy and reversible, the terms of this series are nonincreasing and tend to `0`, so they
are nonnegative and the term at time `2 t` is at most `π(x) E_π τ_x / (2 t + 1)`. The chi-squared
bound on the total variation distance then gives
`tvDist (κ^t(x, ·)) π ^ 2 ≤ κ^(2t)(x, {x}) / π {x} - 1 ≤ E_π τ_x / (2 t + 1)`.

Mathlib's `tvDist` takes values in `[0, 2]` on probability measures; `Kernel.tvToStationary` and
the mixing time use half of it.

## Main statements

* `ProbabilityTheory.Kernel.Invariant.hasSum_measureReal_pow_apply_singleton_self_sub`:
  `Σ_t (κ^t(x, {x}) - π {x}) = π(x) E_π τ_x` for an irreducible aperiodic chain.
* `ProbabilityTheory.Kernel.IsReversible.tvDist_pow_apply_sq_le_meanHittingTime_div`: the bound
  `tvDist (κ^t(x, ·)) π ^ 2 ≤ E_π τ_x / (2 t + 1)` for a lazy irreducible reversible chain.
* `ProbabilityTheory.Kernel.IsReversible.mixingTime_le_ofReal_mul_iSup_meanHittingTime_add_one`:
  `t_mix(ε) ≤ (8 ε²)⁻¹ max_x E_π τ_x + 1` for a lazy reversible chain.
* `ProbabilityTheory.Kernel.IsReversible.mixingTime_le_of_lazy`: the case `ε = 1/4`.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  second edition, American Mathematical Society, 2017, Section 10.7: Theorem 10.22 and
  Propositions 10.25 and 10.26.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] {π : Measure S} [IsProbabilityMeasure π]

/-- **Hitting from stationarity as a series of return probabilities** (Levin–Peres,
Proposition 10.26). For an irreducible aperiodic chain on a finite state space with stationary law
`π`, `Σ_t (κ^t(x, {x}) - π {x}) = π(x) E_π τ_x`, where `E_π τ_x` is finite. -/
theorem Invariant.hasSum_measureReal_pow_apply_singleton_self_sub [IsIrreducible Measure.count κ]
    (hπ : κ.Invariant π) (hκ : κ.IsAperiodic) (x : S) :
    HasSum (fun t : ℕ => ((κ ^ t) x).real {x} - π.real {x})
      (π.real {x} * (κ.meanHittingTime π {x}).toReal) := by
  classical
  have := Fintype.ofFinite S
  have : Nonempty S := ⟨x⟩
  -- The chain converges to `π` from each of the finitely many states, so `t_mix(1/4)` is finite.
  have hev : ∀ᶠ t : ℕ in Filter.atTop, ∀ y, tvDist ((κ ^ t) y) π / 2 ≤ 1 / 4 :=
    Filter.eventually_all.2 fun y => by
      have h := (hπ.tendsto_tvDist_pow_comp hκ (Measure.dirac y)).div_const 2
      simp only [Measure.dirac_bind (Kernel.measurable _), zero_div] at h
      exact h.eventually_le_const (by norm_num)
  obtain ⟨t, ht⟩ := hev.exists
  have hZ := Matrix.hasSum_iff.1 (hasSum_transitionMatrix_pow_sub_stationaryMatrix hπ
    (mixingTime_le_of_tvToStationary_le (tvToStationary_le_iff.2 ht))).2 x x
  simp only [transitionMatrix_pow_sub_stationaryMatrix_apply] at hZ
  have hp := hπ.measureReal_singleton_pos x
  convert hZ using 1
  rw [meanHittingTime_stationary_eq hπ, ENNReal.toReal_ofReal, mul_div_cancel₀ _ hp.ne']
  exact div_nonneg (fundamentalMatrix_apply_self_nonneg hπ x) hp.le

/-- For an irreducible chain on a finite state space, reversible with respect to a probability `π`
and lazy, the squared total variation distance to `π` after `t` steps from `x` is at most
`E_π τ_x / (2 t + 1)`. -/
theorem IsReversible.tvDist_pow_apply_sq_le_meanHittingTime_div [IsIrreducible Measure.count κ]
    (hrev : κ.IsReversible π) (hlazy : ∀ x, 2⁻¹ ≤ κ x {x}) (x : S) (t : ℕ) :
    tvDist ((κ ^ t) x) π ^ 2 ≤ (κ.meanHittingTime π {x}).toReal / (2 * t + 1) := by
  have hpos := hrev.invariant.apply_singleton_pos
  have hp := hrev.invariant.measureReal_singleton_pos x
  have hκ := isAperiodic_iff.2 fun y =>
    period_eq_one_of_pos_apply ((ENNReal.inv_pos.2 ENNReal.ofNat_ne_top).trans_le (hlazy y))
  have hsum := hrev.invariant.hasSum_measureReal_pow_apply_singleton_self_sub hκ x
  have hanti : Antitone fun s : ℕ => ((κ ^ s) x).real {x} - π.real {x} :=
    fun _ _ h => sub_le_sub_right
      (hrev.antitone_measureReal_pow_apply_singleton_self hpos hlazy x h) _
  have hnonneg (s : ℕ) : 0 ≤ ((κ ^ s) x).real {x} - π.real {x} :=
    hanti.le_of_tendsto hsum.summable.tendsto_atTop_zero s
  -- The first `2 t + 1` terms of the series are at least the term at time `2 t`.
  have hle : ((2 * t + 1 : ℕ) : ℝ) * (((κ ^ (2 * t)) x).real {x} - π.real {x}) ≤
      π.real {x} * (κ.meanHittingTime π {x}).toReal := by
    refine le_trans ?_ (sum_le_hasSum (Finset.range (2 * t + 1)) (fun s _ => hnonneg s) hsum)
    simpa using Finset.card_nsmul_le_sum (Finset.range (2 * t + 1)) _ _
      fun s hs => hanti (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))
  refine (hrev.tvDist_pow_apply_sq_le hpos x t).trans ?_
  rw [div_sub_one hp.ne', div_le_div_iff₀ hp (by positivity)]
  push_cast at hle
  linarith

/-- **Hitting times bound mixing times, for every accuracy.** For a chain on a finite state space,
reversible with respect to a probability `π` and lazy, and for `ε > 0`,
`t_mix(ε) ≤ (8 ε²)⁻¹ max_x E_π τ_x + 1` in `[0, ∞]`. If the chain is not irreducible, the right side
is `⊤`. -/
theorem IsReversible.mixingTime_le_ofReal_mul_iSup_meanHittingTime_add_one
    (hrev : κ.IsReversible π) (hlazy : ∀ x, 2⁻¹ ≤ κ x {x}) {ε : ℝ} (hε : 0 < ε) :
    (κ.mixingTime π ε : ℝ≥0∞) ≤
      ENNReal.ofReal (8 * ε ^ 2)⁻¹ * (⨆ x, κ.meanHittingTime π {x}) + 1 := by
  have : Nonempty S := nonempty_of_isProbabilityMeasure π
  have hc : 0 < (8 * ε ^ 2)⁻¹ := by positivity
  by_cases htop : ∀ x, κ.meanHittingTime π {x} ≠ ⊤
  · have := hrev.invariant.forall_meanHittingTime_ne_top_iff.1 htop
    set M := ⨆ x, κ.meanHittingTime π {x}
    have hM : M ≠ ⊤ := by
      obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun x => κ.meanHittingTime π {x})
      exact hx.symm.trans_ne (htop x)
    set t := ⌈(8 * ε ^ 2)⁻¹ * M.toReal⌉₊
    have ht : (8 * ε ^ 2)⁻¹ * M.toReal ≤ t := Nat.le_ceil _
    have hd : κ.tvToStationary π t ≤ ε := by
      refine tvToStationary_le_iff.2 fun x => ?_
      rw [div_le_iff₀ zero_lt_two]
      refine (sq_le_sq₀ tvDist_nonneg (by positivity)).1
        ((hrev.tvDist_pow_apply_sq_le_meanHittingTime_div hlazy x t).trans ?_)
      have hx : (κ.meanHittingTime π {x}).toReal ≤ M.toReal :=
        ENNReal.toReal_mono hM (le_iSup (fun x => κ.meanHittingTime π {x}) x)
      rw [inv_mul_le_iff₀ (by positivity)] at ht
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ε]
    calc (κ.mixingTime π ε : ℝ≥0∞) ≤ ((t : ℕ∞) : ℝ≥0∞) :=
          ENat.toENNReal_mono (mixingTime_le_of_tvToStationary_le hd)
      _ ≤ ENNReal.ofReal ((8 * ε ^ 2)⁻¹ * M.toReal + 1) := by
          rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one (by positivity)).le
      _ = ENNReal.ofReal (8 * ε ^ 2)⁻¹ * M + 1 := by
          rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_mul hc.le,
            ENNReal.ofReal_toReal hM, ENNReal.ofReal_one]
  · push Not at htop
    obtain ⟨x, hx⟩ := htop
    rw [top_le_iff.1 (hx.ge.trans (le_iSup (fun x => κ.meanHittingTime π {x}) x)),
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne', top_add]
    exact le_top

/-- **Hitting times bound mixing times** (Levin–Peres, Theorem 10.22). For a chain on a finite
state space, reversible with respect to a probability `π` and staying at every state with
probability at least `1 / 2`, `t_mix(1/4) ≤ 2 max_x E_π τ_x + 1` in `[0, ∞]`. Irreducibility is not
assumed. -/
theorem IsReversible.mixingTime_le_of_lazy (hrev : κ.IsReversible π)
    (hlazy : ∀ x, 2⁻¹ ≤ κ x {x}) :
    (κ.mixingTime π (1 / 4) : ℝ≥0∞) ≤ 2 * (⨆ x, κ.meanHittingTime π {x}) + 1 := by
  have h := hrev.mixingTime_le_ofReal_mul_iSup_meanHittingTime_add_one hlazy
    (ε := 1 / 4) (by norm_num)
  rwa [show (8 * (1 / 4 : ℝ) ^ 2)⁻¹ = 2 by norm_num, ENNReal.ofReal_ofNat] at h

end ProbabilityTheory.Kernel
