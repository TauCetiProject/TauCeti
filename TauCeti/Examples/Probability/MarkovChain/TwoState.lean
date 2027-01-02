/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Examples.Probability.MarkovChain.Dobrushin
public import TauCeti.Probability.MarkovChain.AbsoluteSpectralGap
public import TauCeti.Probability.MarkovChain.Examples.TwoState
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import TauCeti.Examples.Probability.MarkovChain.Comparison
import TauCeti.Probability.Kernel.Matrix.Spectral
import TauCeti.Probability.MarkovChain.Examples.TwoState.KemenyConstant
import TauCeti.Probability.MarkovChain.Examples.TwoState.Mixing
import TauCeti.Probability.MarkovChain.Examples.TwoState.SpectralGap
import TauCeti.Topology.UnitInterval.Half
import TauCeti.Topology.UnitInterval.Quarter

/-!
# Examples: worked values for two-state chains

Worked values of the closed forms of `TauCeti.Probability.twoStateChain`.

* With `a = 1/2` and `b = 1/4` the equilibrium law is `(1/3, 2/3)`, detailed balance reads
  `1/3 · 1/2 = 2/3 · 1/4`, the mean return time to `false` is `3 = 1 / π {false}`, and started at
  `false` the total variation distance to equilibrium is `(4/3) · 4⁻ⁿ`: `4/3, 1/3, 1/12, …`.
* With `a = 3/10` and `b = 1/10`, the worst normalized total variation distance to equilibrium
  (`tvDist / 2`) first falls below `1/4` after three steps. The absolute spectral gap is `2/5`, so
  the relaxation time is `5/2`, and the spectral bounds on the mixing time are `2 ≤ 3 ≤ 4`. The
  spectral gap is also `2/5`, and the bottleneck ratio is `3/10`.
* The chain with `a = b = 1` always switches. Its equilibrium law is uniform, but started at
  `false` its distance to equilibrium is `1` at every time, so the aperiodicity hypothesis of
  `ProbabilityTheory.Kernel.Invariant.tendsto_tvDist_pow_comp` cannot be dropped. Two copies started
  at `false` and at `true` are at total variation distance `2` at every time: they never meet, and
  the coupling bound `2 · P(τ > n) = 2` is attained. Its eigenvalue `-1` makes the absolute spectral
  gap `0`, while the spectral gap is `2`.
* With `a = 0` and `b = 1` the state `false` is absorbing, and the equilibrium law is the point mass
  there. No function has nonzero variance, so the spectral gap is `0` and not `a + b = 1`: the
  formula `a + b` needs both switching probabilities to be nonzero.
* With `a = 1/3` and `b = 1/2` the eigenvalues are `1` and `1/6`, and Kemeny's constant is
  `6/5 = 1 / (1 - 1/6)`, computed with the equilibrium law `(3/5, 2/5)` or with a point mass
  alike. This is more than `1/2`, the least value among irreducible two-state chains, which the
  switching chain attains.

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Example 1.1.4 and §1.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval

namespace TauCeti.Examples.TwoStateChain

open AsymptoticVariance Dobrushin MarkovChainComparison Polynomial

/-! ### The chain with `a = 1/2` and `b = 1/4` -/

-- The equilibrium law is `(1/3, 2/3)`.
example : (twoStateEquilibrium half quarter).real {false} = 1 / 3 ∧
    (twoStateEquilibrium half quarter).real {true} = 2 / 3 := by
  simp only [twoStateEquilibrium_real_false, twoStateEquilibrium_real_true, coe_half, coe_quarter]
  norm_num

-- Detailed balance: the flows `1/3 · 1/2` from `false` to `true` and `2/3 · 1/4` back are both
-- `1/6`, so the equilibrium law is reversible.
example : (twoStateEquilibrium half quarter).real {false} * half = 1 / 6 ∧
    (twoStateEquilibrium half quarter).real {true} * quarter = 1 / 6 ∧
    (twoStateChain half quarter).IsReversible (twoStateEquilibrium half quarter) := by
  refine ⟨?_, ?_, (twoStateChain_isReversible_iff half quarter _).mpr ?_⟩ <;>
  · simp only [twoStateEquilibrium_real_false, twoStateEquilibrium_real_true, coe_half,
      coe_quarter]
    norm_num

-- Kac's formula: the mean return time to `false` is `(1 - a) + a (1 + 1/b) = 3`.
example : (twoStateChain half quarter).meanReturnTime false = 3 := by
  rw [twoStateChain_meanReturnTime_false half quarter quarter_ne_zero, coe_half, coe_quarter]
  norm_num

-- Started at `false`, the distance to equilibrium is `(4/3) · 4⁻ⁿ`.
example (n : ℕ) :
    tvDist ((twoStateChain half quarter ^ n) false) (twoStateEquilibrium half quarter) =
      4 / 3 * (1 / 4) ^ n := by
  rw [tvDist_twoStateChain_pow_false_twoStateEquilibrium, coe_half, coe_quarter]
  norm_num

/-! ### Mixing with switching probabilities `3/10` and `1/10` -/

-- The normalized distances after one step are 9/20 and 3/5. To locate the first crossing
-- of 1/4, compare the distances at times two and three without rounding logarithms.
example :
    let a : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
    let b : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
    let κ := twoStateChain a b
    let π := twoStateEquilibrium a b
    κ.tvToStationary π 1 = 9 / 20 ∧ κ.tvBetweenStarts 1 = 3 / 5 ∧
      κ.mixingTime π (1 / 4) = ↑(3 : ℕ) := by
  dsimp only
  refine ⟨?_, ?_, le_antisymm ?_ ?_⟩
  · norm_num [twoStateChain_tvToStationary]
  · norm_num [twoStateChain_tvBetweenStarts]
  · rw [Kernel.mixingTime_le_iff]
    norm_num [twoStateChain_tvToStationary]
  · rw [Nat.cast_succ, ENat.add_one_le_iff (ENat.natCast_ne_top 2), ← not_le,
      Kernel.mixingTime_le_iff]
    norm_num [twoStateChain_tvToStationary]

/-- The eigenvalues of the chain `(3/10, 1/10)` are `1` and `3/5`, so its absolute spectral gap is
`2/5`. -/
theorem absSpectralGap_threeTenths_oneTenth :
    (twoStateChain threeTenths oneTenth).absSpectralGap = 2 / 5 := by
  rw [twoStateChain_absSpectralGap _ _ (by norm_num)]
  norm_num [abs_of_pos]

-- The relaxation time is `5/2`. The spectral gap is `2/5` and the bottleneck ratio is `3/10`.
example :
    let κ := twoStateChain threeTenths oneTenth
    let π := twoStateEquilibrium threeTenths oneTenth
    κ.absSpectralGap⁻¹ = 5 / 2 ∧ κ.spectralGap π = 2 / 5 ∧ κ.bottleneckRatio π = 3 / 10 := by
  refine ⟨by rw [absSpectralGap_threeTenths_oneTenth]; norm_num,
    spectralGap_threeTenths_oneTenth, ?_⟩
  rw [twoStateChain_bottleneckRatio (unitInterval.coe_ne_zero.1 (by norm_num))
    (unitInterval.coe_ne_zero.1 (by norm_num))]
  norm_num

-- The least equilibrium mass is `1/4`. At `ε = 1/4` the spectral lower and upper bounds on the
-- mixing time are `⌈(3/2) log 2⌉ = 2` and `⌈(5/2) (log 2 + log 2)⌉ = 4`; the mixing time is `3`.
example :
    let κ := twoStateChain threeTenths oneTenth
    let π := twoStateEquilibrium threeTenths oneTenth
    ⌈(κ.absSpectralGap⁻¹ - 1) * Real.log (1 / (2 * (1 / 4)))⌉₊ = 2 ∧
      ⌈κ.absSpectralGap⁻¹ *
        (Real.log (⨅ x, π.real {x})⁻¹ / 2 + Real.log (2 * (1 / 4))⁻¹)⌉₊ = 4 := by
  intro κ π
  obtain ⟨hfalse, htrue⟩ : π.real {false} = 1 / 4 ∧ π.real {true} = 3 / 4 :=
    twoStateEquilibrium_threeTenths_oneTenth
  have hπ : ⨅ x, π.real {x} = 1 / 4 :=
    le_antisymm ((ciInf_le (Set.finite_range _).bddBelow false).trans_eq hfalse)
      (le_ciInf fun x ↦ by cases x <;> norm_num [hfalse, htrue])
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    norm_num
  have h₁ := Real.log_two_gt_d9
  have h₂ := Real.log_two_lt_d9
  constructor
  · rw [absSpectralGap_threeTenths_oneTenth, Nat.ceil_eq_iff two_ne_zero]
    norm_num
    constructor <;> linarith
  · rw [absSpectralGap_threeTenths_oneTenth, hπ, Nat.ceil_eq_iff four_ne_zero]
    norm_num [hlog]
    constructor <;> linarith

/-! ### The switching chain `a = b = 1` -/

-- Its equilibrium law is uniform.
example : (twoStateEquilibrium 1 1).real {true} = 1 / 2 := by
  simp only [twoStateEquilibrium_real_true, Set.Icc.coe_one]
  norm_num

-- Started at `false`, the distance to the uniform law is `1` at every time.
example (n : ℕ) : tvDist ((twoStateChain 1 1 ^ n) false) (twoStateEquilibrium 1 1) = 1 := by
  rw [tvDist_twoStateChain_pow_false_twoStateEquilibrium, Set.Icc.coe_one]
  norm_num

-- Started at `false` and at `true`, two copies stay at distance `2` at every time.
example (n : ℕ) : tvDist ((twoStateChain 1 1 ^ n) false) ((twoStateChain 1 1 ^ n) true) = 2 := by
  rw [← Measure.dirac_bind (twoStateChain 1 1 ^ n).measurable,
    ← Measure.dirac_bind (twoStateChain 1 1 ^ n).measurable (a := true),
    tvDist_twoStateChain_pow_comp 1 1 n (by simp), tvDist_dirac_left, Set.Icc.coe_one]
  simp

-- The eigenvalue `-1` has modulus `1`, so the absolute spectral gap is `0`. The spectral gap is
-- `2`.
example : (twoStateChain 1 1).absSpectralGap = 0 ∧
    (twoStateChain 1 1).spectralGap (twoStateEquilibrium 1 1) = 2 := by
  rw [twoStateChain_absSpectralGap 1 1 (by norm_num),
    twoStateChain_spectralGap one_ne_zero one_ne_zero]
  norm_num

/-! ### The absorbing chain `a = 0`, `b = 1` -/

-- The spectral gap is `0`, although `a + b = 1`.
example : (twoStateChain 0 1).spectralGap (twoStateEquilibrium 0 1) = 0 := by
  rw [Kernel.spectralGap_bool, twoStateEquilibrium_real_true]
  simp

/-! ### Kemeny's constant -/

-- For switching probabilities `1/3` and `1/2`, the characteristic polynomial is
-- `(X - 1) (X - 1/6)`.
example : (twoStateChain third half).transitionMatrix.charpoly = (X - C 1) * (X - C (1 / 6)) := by
  rw [twoStateChain_transitionMatrix_charpoly, coe_third, coe_half]
  norm_num

-- Subtracting `Π` moves the eigenvalue `1` to `0`, for every probability measure `π`.
example (π : Measure Bool) [IsProbabilityMeasure π] :
    ((twoStateChain third half).transitionMatrix - π.stationaryMatrix).charpoly =
      X * (X - C (1 / 6)) := by
  have h := Kernel.charpoly_transitionMatrix_sub_stationaryMatrix (κ := twoStateChain third half)
    (π := π)
  have hval : (1 : ℝ) - 1 / 3 - 1 / 2 = 1 / 6 := by norm_num
  rw [twoStateChain_transitionMatrix_charpoly, coe_third, coe_half, hval, mul_left_comm, ← C_1] at h
  exact mul_left_cancel₀ (X_sub_C_ne_zero (1 : ℝ)) h

/-- For switching probabilities `1/3` and `1/2`, Kemeny's constant is `6/5`, whatever the
probability measure `π`. -/
theorem trace_fundamentalMatrix_third_half (π : Measure Bool) [IsProbabilityMeasure π] :
    ((twoStateChain third half).fundamentalMatrix π).trace = 6 / 5 := by
  rw [twoStateChain_trace_fundamentalMatrix _ _ (by rw [coe_third, coe_half]; norm_num),
    coe_third, coe_half]
  norm_num

-- The equilibrium law is `(3/5, 2/5)`. It and the point mass at `false` give the same constant.
example : (twoStateEquilibrium third half).real {false} = 3 / 5 ∧
    (twoStateEquilibrium third half).real {true} = 2 / 5 ∧
    ((twoStateChain third half).fundamentalMatrix (twoStateEquilibrium third half)).trace =
      ((twoStateChain third half).fundamentalMatrix (Measure.dirac false)).trace := by
  refine ⟨?_, ?_, ?_⟩
  · rw [twoStateEquilibrium_real_false, coe_third, coe_half]
    norm_num
  · rw [twoStateEquilibrium_real_true, coe_third, coe_half]
    norm_num
  · rw [trace_fundamentalMatrix_third_half, trace_fundamentalMatrix_third_half]

-- The switching chain has the least Kemeny constant among irreducible two-state chains,
-- `(2 - 1) / 2`.
example (π : Measure Bool) [IsProbabilityMeasure π] :
    ((twoStateChain 1 1).fundamentalMatrix π).trace = 1 / 2 := by
  rw [twoStateChain_trace_fundamentalMatrix _ _ (by norm_num), Set.Icc.coe_one]
  norm_num

end TauCeti.Examples.TwoStateChain
