/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.SequenceStepPath
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Basic.NNReal.Floor
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.Independence.Process.ConvergenceInDistribution
import TauCeti.Probability.Independence.Process.PartialSums
import TauCeti.Probability.InfinitelyDivisible.IidArray
import TauCeti.Probability.LevyProcesses.CharFun

/-!
# Random walks converging to a Lévy process: finite-dimensional laws

Let `ρ n` be laws on `ℝ` and `k n → ∞` integers such that the sum of `k n` independent draws from
`ρ n` converges in distribution to a law `ν`. Run the random walk with steps of law `ρ n` at speed
`k n`: its path is the step path `t ↦ S ⌊k n * t⌋` of its partial sums `S`. If `X` is a Lévy process
in law whose value at time `1` has law `ν`, then the values of the step paths at finitely many times
converge jointly in distribution to those of `X`
(`MeasureTheory.TendstoInDistribution.stepPath_eval_levy`). Such an `X` always exists: `ν` is
infinitely divisible (`MeasureTheory.TendstoInDistribution.isInfinitelyDivisible_of_iid`), hence the
law at time `1` of a Lévy process in law
(`TauCeti.IsInfinitelyDivisible.exists_isLevyProcessInLaw_map_one_eq`).

The increment of the step path over `[s, t]` is a sum of `⌊k n * t⌋ - ⌊k n * s⌋ ∼ (t - s) * k n`
draws from `ρ n`, so its characteristic function converges to `exp ((t - s) * distLog (charFun ν))`,
which is that of `X t - X s`. The increments over disjoint intervals are independent, for the walks
and for `X`, and convergence of the finite-dimensional laws follows.

## References

* A. V. Skorokhod, *Limit theorems for stochastic processes with independent increments*, Theory of
  Probability and its Applications 2 (1957), 138–171, Theorem 2.7, p. 151.
-/

public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal Topology

namespace TauCeti.Cadlag

/-- **Finite-dimensional laws of random walks converge to those of a Lévy process.** Let the sums of
`k n → ∞` independent draws from `ρ n` converge in distribution to `ν`, and let `X` be a Lévy
process in law with `X 1` of law `ν`. Then for every finite set `J` of times, the values at the
times in `J` of the step path at speed `k n` of the partial sums of independent draws from `ρ n`
converge jointly in distribution to `(X t)_{t ∈ J}`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.stepPath_eval_levy {ρ : ℕ → Measure ℝ}
    [∀ n, IsProbabilityMeasure (ρ n)] {k : ℕ → ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : ℝ≥0 → Ω' → ℝ} (hX : IsLevyProcessInLaw X P') (hX1 : P'.map (X 1) = ν)
    (J : Finset ℝ≥0) :
    TendstoInDistribution
      (fun n (ω : ℕ → ℝ) (t : J) ↦ stepPath (k n) (fun j ↦ ∑ i ∈ range j, ω i) t) atTop
      (fun ω' (t : J) ↦ X t ω') (fun n ↦ Measure.infinitePi fun _ : ℕ ↦ ρ n) P' := by
  simp only [stepPath_apply]
  have hfloor (n : ℕ) : Monotone fun t : ℝ≥0 ↦ ⌊(k n : ℝ≥0) * t⌋₊ :=
    fun _ _ hst ↦ Nat.floor_mono (mul_right_mono hst)
  refine HasIndepIncrements.tendstoInDistribution_finset
    (X := fun n t (ω : ℕ → ℝ) ↦ ∑ i ∈ range ⌊(k n : ℝ≥0) * t⌋₊, ω i) (fun n ↦ ?_)
    hX.hasIndepIncrements (by simp) hX.ae_eval_zero
    (fun s t hst ↦ ?_) J
  · exact (ρ n).isIndependentIdenticallyDistributed_eval_infinitePi.iIndepFun
      |>.hasIndepIncrements_finsetSum (fun i ↦ (measurable_pi_apply i).aemeasurable)
        (range_mono.comp (hfloor n))
  refine .of_tendsto_charFun (fun n ↦ by fun_prop)
    ((hX.measurable t).sub (hX.measurable s)).aemeasurable fun u ↦ ?_
  -- the increment over `[s, t]` is a sum of `j n = ⌊k n * t⌋ - ⌊k n * s⌋` draws from `ρ n`
  let j (n : ℕ) : ℕ := ⌊(k n : ℝ≥0) * t⌋₊ - ⌊(k n : ℝ≥0) * s⌋₊
  have hlaw (n : ℕ) : charFun ((Measure.infinitePi fun _ : ℕ ↦ ρ n).map fun ω ↦
      ∑ i ∈ range ⌊(k n : ℝ≥0) * t⌋₊, ω i - ∑ i ∈ range ⌊(k n : ℝ≥0) * s⌋₊, ω i) u =
        charFun (ρ n) u ^ j n := by
    simp only [← sum_Ico_eq_sub _ (hfloor n hst)]
    rw [((ρ n).hasLaw_finset_sum_infinitePi_convolutionPower _).map_eq, Nat.card_Ico,
      ← iidSumLaw_eq_convolutionPower, charFun_iidSumLaw]
  have hj : Tendsto (fun n ↦ (j n / k n : ℝ)) atTop (𝓝 (t - s : ℝ≥0)) := by
    have h (r : ℝ≥0) : Tendsto (fun n ↦ (⌊(k n : ℝ≥0) * r⌋₊ / k n : ℝ)) atTop (𝓝 r) := by
      refine ((tendsto_nat_floor_mul_div_atTop r.coe_nonneg).comp
        (tendsto_natCast_atTop_atTop.comp hk)).congr fun n ↦ ?_
      simp [← NNReal.natFloor_coe, mul_comm]
    rw [NNReal.coe_sub hst]
    refine ((h t).sub (h s)).congr fun n ↦ ?_
    rw [Nat.cast_sub (hfloor n hst), sub_div]
  have hlim : P'.map (fun ω ↦ X t ω - X s ω) = P'.map (X (t - s)) := by
    simpa [Pi.sub_def, add_tsub_cancel_of_le hst] using hX.map_eval_add_sub s (t - s)
  simp only [hlaw]
  rw [hlim, hX.charFun_map_eq_cexp_mul_distLog, hX1]
  exact hρ.tendsto_charFun_pow_of_iid hk hj u

end TauCeti.Cadlag
