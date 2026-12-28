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
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.Independence.Process.ConvergenceInDistribution
import TauCeti.Probability.Independence.Process.PartialSums
import TauCeti.Probability.InfinitelyDivisible.IidArray
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.CharFun
import TauCeti.Probability.Process.SkorokhodSpace.FiniteDimensional
import TauCeti.Probability.Process.SkorokhodSpace.RandomWalk.Tight

/-!
# Random walks converging to a Lévy process

Let `ρ n` be laws on `ℝ` and `k n → ∞` integers such that the sum of `k n` independent draws from
`ρ n` converges in distribution to a law `ν`. Run the random walk with steps of law `ρ n` at speed
`k n`: its path is the step path `t ↦ S ⌊k n * t⌋` of its partial sums `S`. Skorokhod's theorem says
that these random paths converge in distribution, for the J1 topology on `D([0, ∞); ℝ)`, to the Lévy
process whose value at time `1` has law `ν`.

## Main results

* `MeasureTheory.TendstoInDistribution.stepPath_eval_levy`: convergence of the finite-dimensional
  laws. If `X` is a Lévy process in law and `X 1` has law `ν`, then the values of the step paths at
  finitely many times converge jointly in distribution to those of `X`.
* `MeasureTheory.TendstoInDistribution.stepPath_levy`: **Skorokhod's theorem**. If moreover all the
  paths of `X` are càdlàg, so that `X` is a random element of `D([0, ∞); ℝ)`, then the step paths
  converge in distribution to `X` for the J1 topology.
* `TauCeti.IsLevyProcessInLaw.tendstoInDistribution_stepPath_iff`: for `k n → ∞`, the step paths
  converge to such an `X` if and only if their values at time `1` converge to `X 1`.
* `MeasureTheory.TendstoInDistribution.exists_isLevyProcess_stepPath`: such a limiting Lévy process
  always exists.

The law `ν` is infinitely divisible
(`MeasureTheory.TendstoInDistribution.isInfinitelyDivisible_of_iid`), hence there is exactly one law
on `D([0, ∞); ℝ)` under which the coordinate process is a Lévy process with law `ν` at time `1`
(`TauCeti.IsInfinitelyDivisible.existsUnique_levyLaw`).

The increment of the step path over `[s, t]` is a sum of `⌊k n * t⌋ - ⌊k n * s⌋ ∼ (t - s) * k n`
draws from `ρ n`, so its characteristic function converges to `exp ((t - s) * distLog (charFun ν))`,
which is that of `X t - X s`. The increments over disjoint intervals are independent, for the walks
and for `X`, and convergence of the finite-dimensional laws follows. Convergence of the paths
combines it with the tightness of their laws
(`MeasureTheory.TendstoInDistribution.isTightMeasureSet_map_stepPath`).

## References

* A. V. Skorokhod, *Limit theorems for stochastic processes with independent increments*, Theory of
  Probability and its Applications 2 (1957), 138–171, Theorem 2.7, p. 151, for paths on `[0, 1]`
  and under convergence of the laws at every time.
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

/-! ### Convergence of the paths -/

section Paths

variable {ρ : ℕ → Measure ℝ} [∀ n, IsProbabilityMeasure (ρ n)] {k : ℕ → ℕ}

/-- **Skorokhod's theorem for random walks.** Let the sums of `k n → ∞` independent draws from `ρ n`
converge in distribution to `ν`, and let `Y` be a random càdlàg path which is a Lévy process with
`Y 1` of law `ν`. Then the step paths at speed `k n` of the partial sums of independent draws from
`ρ n` converge in distribution to `Y`, for the J1 topology on `D([0, ∞); ℝ)`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.stepPath_levy {ν : Measure ℝ}
    [IsProbabilityMeasure ν]
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop)
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → Cadlag ℝ} (hY : IsLevyProcessInLaw (fun t ω' ↦ Y ω' t) P')
    (hY1 : P'.map (fun ω' ↦ Y ω' 1) = ν) :
    TendstoInDistribution (fun n (ω : ℕ → ℝ) ↦ stepPath (k n) fun j ↦ ∑ i ∈ range j, ω i) atTop Y
      (fun n ↦ Measure.infinitePi fun _ : ℕ ↦ ρ n) P' :=
  tendstoInDistribution_of_isTight hρ.isTightMeasureSet_map_stepPath dense_univ fun J _ ↦
    hρ.stepPath_eval_levy hk hY hY1 J

/-- **Convergence of random walks at the single time `1`.** Let `Y` be a random càdlàg path which is
a Lévy process and `k n → ∞`. The step paths at speed `k n` of the partial sums of independent draws
from `ρ n` converge in distribution to `Y`, for the J1 topology, if and only if the sums of `k n`
independent draws from `ρ n`, which have the laws of the values of these paths at time `1`, converge
in distribution to `Y 1`. Only the reverse implication uses `k n → ∞`. -/
theorem _root_.TauCeti.IsLevyProcessInLaw.tendstoInDistribution_stepPath_iff
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Y : Ω' → Cadlag ℝ} (hY : IsLevyProcessInLaw (fun t ω' ↦ Y ω' t) P')
    (hk : Tendsto k atTop atTop) :
    TendstoInDistribution (fun n (ω : ℕ → ℝ) ↦ stepPath (k n) fun j ↦ ∑ i ∈ range j, ω i) atTop Y
        (fun n ↦ Measure.infinitePi fun _ : ℕ ↦ ρ n) P' ↔
      TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop (fun ω' ↦ Y ω' 1)
        (fun n ↦ Measure.pi fun _ ↦ ρ n) P' := by
  have hY1 := hY.aemeasurable 1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hL : IsLevyProcess (fun t ω' ↦ Y ω' t) P' := ⟨hY, ae_of_all _ fun ω' ↦ (Y ω').isCadlag⟩
    have h1 := (h.cadlag_eval (J := {1}) (by simpa using hL.ae_continuousAt 1)).continuous_comp
      (continuous_apply ⟨1, by simp⟩)
    refine h1.congr_map (fun n ↦ by fun_prop) hY1 (.of_forall fun n ↦ ?_)
      (by simp only [Function.comp_def])
    simp only [Function.comp_def, stepPath_apply, mul_one, Nat.floor_natCast]
    rw [(hasLaw_sum_range_infinitePi (ρ n) (k n)).map_eq, iidSumLaw_def]
  · exact (h.congr_map (W := id) (μ'' := P'.map fun ω' ↦ Y ω' 1) h.forall_aemeasurable
      aemeasurable_id (.of_forall fun _ ↦ rfl) Measure.map_id.symm).stepPath_levy hk hY rfl

/-- **Skorokhod's theorem for random walks, with the limit constructed.** If the sums of `k n → ∞`
independent draws from `ρ n` converge in distribution to `ν`, then there is a law `Q` on
`D([0, ∞); ℝ)` under which the coordinate process is a Lévy process with law `ν` at time `1`, and
the step paths at speed `k n` of the partial sums of independent draws from `ρ n` converge in
distribution to `Q` for the J1 topology. This `Q` is unique by
`TauCeti.IsInfinitelyDivisible.existsUnique_levyLaw`, as `ν` is infinitely divisible by
`MeasureTheory.TendstoInDistribution.isInfinitelyDivisible_of_iid`. -/
theorem _root_.MeasureTheory.TendstoInDistribution.exists_isLevyProcess_stepPath
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hρ : TendstoInDistribution (fun n (x : Fin (k n) → ℝ) ↦ ∑ i, x i) atTop id
      (fun n ↦ Measure.pi fun _ ↦ ρ n) ν) (hk : Tendsto k atTop atTop) :
    ∃ (Q : Measure (Cadlag ℝ)) (_ : IsProbabilityMeasure Q),
      IsLevyProcess (fun t (x : Cadlag ℝ) ↦ x t) Q ∧ Q.map (fun x ↦ x 1) = ν ∧
        TendstoInDistribution (fun n (ω : ℕ → ℝ) ↦ stepPath (k n) fun j ↦ ∑ i ∈ range j, ω i) atTop
          id (fun n ↦ Measure.infinitePi fun _ : ℕ ↦ ρ n) Q := by
  obtain ⟨Q, ⟨hQ, hQ1⟩, -⟩ := (hρ.isInfinitelyDivisible_of_iid hk).existsUnique_levyLaw
  have := hQ.isProbabilityMeasure
  exact ⟨Q, this, hQ, hQ1, hρ.stepPath_levy hk hQ.toIsLevyProcessInLaw hQ1⟩

end Paths

end TauCeti.Cadlag
