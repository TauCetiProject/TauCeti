/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Examples.TwoState
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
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

## References

* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Example 1.1.4 and §1.8.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability unitInterval

namespace TauCeti.Examples.TwoStateChain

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
  rw [twoStateChain_meanReturnTime_false half quarter
    (fun h => by simpa [coe_quarter] using congrArg Subtype.val h), coe_half, coe_quarter]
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

-- The eigenvalues are `1` and `3/5`, so the absolute spectral gap and the spectral gap are both
-- `2/5`, and the relaxation time is `5/2`. The bottleneck ratio is `3/10`.
example :
    let a : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
    let b : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
    let κ := twoStateChain a b
    let π := twoStateEquilibrium a b
    κ.absSpectralGap = 2 / 5 ∧ κ.absSpectralGap⁻¹ = 5 / 2 ∧ κ.spectralGap π = 2 / 5 ∧
      κ.bottleneckRatio π = 3 / 10 := by
  intro a b κ π
  have ha : a ≠ 0 := unitInterval.coe_ne_zero.1 (by norm_num [a])
  have hb : b ≠ 0 := unitInterval.coe_ne_zero.1 (by norm_num [b])
  have hγ : κ.absSpectralGap = 2 / 5 := by
    rw [twoStateChain_absSpectralGap a b (by norm_num [a, b])]
    norm_num [a, b, abs_of_pos]
  refine ⟨hγ, by rw [hγ]; norm_num, ?_, ?_⟩
  · rw [twoStateChain_spectralGap ha hb]
    norm_num [a, b]
  · rw [twoStateChain_bottleneckRatio ha hb]
    norm_num [a, b]

-- The least equilibrium mass is `1/4`. At `ε = 1/4` the spectral lower and upper bounds on the
-- mixing time are `⌈(3/2) log 2⌉ = 2` and `⌈(5/2) (log 2 + log 2)⌉ = 4`; the mixing time is `3`.
example :
    let a : unitInterval := ⟨3 / 10, by norm_num, by norm_num⟩
    let b : unitInterval := ⟨1 / 10, by norm_num, by norm_num⟩
    let κ := twoStateChain a b
    let π := twoStateEquilibrium a b
    ⌈(κ.absSpectralGap⁻¹ - 1) * Real.log (1 / (2 * (1 / 4)))⌉₊ = 2 ∧
      ⌈κ.absSpectralGap⁻¹ *
        (Real.log (⨅ x, π.real {x})⁻¹ / 2 + Real.log (2 * (1 / 4))⁻¹)⌉₊ = 4 := by
  intro a b κ π
  have hγ : κ.absSpectralGap = 2 / 5 := by
    rw [twoStateChain_absSpectralGap a b (by norm_num [a, b])]
    norm_num [a, b, abs_of_pos]
  have hfalse : π.real {false} = 1 / 4 := by
    rw [twoStateEquilibrium_real_false_of_add_ne_zero a b (by norm_num [a, b])]
    norm_num [a, b]
  have htrue : π.real {true} = 3 / 4 := by
    rw [twoStateEquilibrium_real_true]
    norm_num [a, b]
  have hπ : ⨅ x, π.real {x} = 1 / 4 :=
    le_antisymm ((ciInf_le (Set.finite_range _).bddBelow false).trans_eq hfalse)
      (le_ciInf fun x ↦ by cases x <;> norm_num [hfalse, htrue])
  have hlog : Real.log 4 = 2 * Real.log 2 := by
    rw [← Real.log_rpow two_pos]
    norm_num
  have h₁ := Real.log_two_gt_d9
  have h₂ := Real.log_two_lt_d9
  constructor
  · rw [hγ, Nat.ceil_eq_iff two_ne_zero]
    norm_num
    constructor <;> linarith
  · rw [hγ, hπ, Nat.ceil_eq_iff four_ne_zero]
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

end TauCeti.Examples.TwoStateChain
