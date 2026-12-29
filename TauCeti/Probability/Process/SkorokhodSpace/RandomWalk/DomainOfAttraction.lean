/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Stable.Basic
public import TauCeti.Probability.Distributions.Stable.Tails
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Basic
public import TauCeti.Probability.LevyProcesses.Basic
public import TauCeti.Probability.Process.SkorokhodSpace.SequenceStepPath
import TauCeti.MeasureTheory.Function.TendstoInDistribution
import TauCeti.Probability.Distributions.Stable.LevyMeasure.Triplet
import TauCeti.Probability.Independence.IdenticallyDistributed
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.InfinitelyDivisible.IidArray
import TauCeti.Probability.LevyProcesses.CadlagLaw
import TauCeti.Probability.LevyProcesses.Jump.MaxJump
import TauCeti.Probability.LevyProcesses.Triplet
import TauCeti.Probability.Process.SkorokhodSpace.Extrema
import TauCeti.Probability.Process.SkorokhodSpace.FiniteDimensional
import TauCeti.Probability.Process.SkorokhodSpace.RandomWalk
import TauCeti.Probability.Process.SkorokhodSpace.RandomWalk.Tight

/-!
# Random walks in a domain of attraction converge to Lévy processes

Let `ξ 0, ξ 1, …` be independent identically distributed real random variables with partial sums
`S j = ξ 0 + ⋯ + ξ (j - 1)`, and suppose that `(S n - b n) / a n` converges in distribution to a law
`ν`. Then the random step paths

`t ↦ (S ⌊n t⌋ - ⌊n t⌋ b n / n) / a n`

converge in distribution, for the J1 topology on the space `D([0, ∞); ℝ)` of càdlàg paths, to the
Lévy process whose value at time `1` has law `ν`. If the law of `ξ 0` lies in the domain of
attraction of a stable law `ν`, the limit is the stable Lévy process. The centering of the path at
time `t` is `⌊n t⌋ b n / n` and not `b n`: each step is centered by `b n / n`.

The path is that of a random walk with steps of law `(ξ 0 - b n / n) / a n`, run at speed `n`. Its
finite-dimensional laws converge (`MeasureTheory.TendstoInDistribution.stepPath_eval_levy`) and its
laws are tight (`MeasureTheory.TendstoInDistribution.isTightMeasureSet_map_stepPath`).

## Main results

* `ProbabilityTheory.iIndepFun.tendstoInDistribution_stepPath_levy`: the step paths converge in
  distribution to every random càdlàg path `Y` which is a Lévy process with `Y 1` of law `ν`.
* `ProbabilityTheory.iIndepFun.exists_isLevyProcess_tendstoInDistribution_stepPath`: such a
  limiting Lévy process exists.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_sup_nnnorm_sub_div_levy`: the largest
  normalized step up to time `T` converges in distribution to the largest jump of `Y` on `[0, T]`.
* `ProbabilityTheory.iIndepFun.tendsto_measureReal_sup_nnnorm_sub_div_le_of_stableMeasure`: the
  limit of the distribution function of the largest absolute normalized step, for a stable law `ν`.
* `ProbabilityTheory.iIndepFun.tendstoInDistribution_firstPassage_pi_levy`: the first-passage times
  of the normalized walk above countably many levels, divided by `n`, converge jointly in
  distribution to those of `Y`, if the first-passage time above each of these levels is almost
  surely J1-continuous at `Y`.
* `ProbabilityTheory.iIndepFun.countable_setOf_not_tendstoInDistribution_firstPassage_levy`: the
  first-passage time above a level, divided by `n`, converges in distribution to that of `Y`, for
  all but countably many levels.
* `TauCeti.IsInDomainOfAttraction.exists_tendstoInDistribution_stepPath`: the convergence of the
  paths, for a law in the domain of attraction of `ν` and some norming and centering constants.

## References

* A. V. Skorokhod, *Limit theorems for stochastic processes with independent increments*, Theory of
  Probability and its Applications 2 (1957), 138–171, Theorem 2.7, p. 151, for paths on `[0, 1]`
  and under convergence of the laws at every time.
* T. Duquesne and J.-F. Le Gall, *Random Trees, Lévy Processes and Spatial Branching Processes*,
  Astérisque 281 (2002), proof of Theorem 2.1.1, p. 46, where it is used in this form.
-/

public section

open Filter Finset MeasureTheory TauCeti TauCeti.Cadlag TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory.iIndepFun

variable {Ω Ω' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} {P : Measure Ω}
  {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P'] {ξ : ℕ → Ω → ℝ}
  {a b : ℕ → ℝ} {Y : Ω' → Cadlag ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-- Centering the partial sum of length `j` by `j * b / n` amounts to centering each step by
`b / n`. -/
private theorem stepPath_sum_range_sub_mul_div (x : ℕ → ℝ) (a b : ℝ) (n : ℕ) :
    stepPath n (fun j ↦ (∑ i ∈ range j, x i - j * b / n) / a) =
      stepPath n fun j ↦ ∑ i ∈ range j, (x i - b / n) / a := by
  congr 1 with j
  rw [← sum_div, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_div_assoc]

/-- **Random walks converging to a Lévy process.** Let `ξ 0, ξ 1, …` be independent identically
distributed real random variables with partial sums `S j`, such that `(S n - b n) / a n` converges
in distribution to `ν`. Let the random càdlàg path `Y`, on any probability space, be a Lévy process
with `Y 1` of law `ν`. Then the step paths `t ↦ (S ⌊n t⌋ - ⌊n t⌋ b n / n) / a n` converge in
distribution to `Y`, for the J1 topology. The `a n` and `b n` are any real numbers. -/
theorem tendstoInDistribution_stepPath_levy (hξ : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (h : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, ξ i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν)
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P') (hY1 : P'.map (fun ω ↦ Y ω 1) = ν) :
    TendstoInDistribution (fun (n : ℕ) ω ↦ stepPath n fun j ↦
      (∑ i ∈ range j, ξ i ω - j * b n / n) / a n) atTop Y (fun _ ↦ P) P' := by
  have hξm (i : ℕ) : AEMeasurable (ξ i) P := (hident i).aemeasurable_fst
  -- The path is that of the random walk with steps `(ξ i - b n / n) / a n`, run at speed `n`.
  let f (n : ℕ) (x : ℝ) : ℝ := (x - b n / n) / a n
  have hrows := (hξ.tendstoInDistribution_sum_range_sub_div_iff_iid hident).1 h
  have hwalk := tendstoInDistribution_of_isTight hrows.isTightMeasureSet_map_stepPath dense_univ
    fun J _ ↦ hrows.stepPath_eval_levy tendsto_id hY hY1 J
  have hlaw (n : ℕ) : HasLaw (fun ω i ↦ f n (ξ i ω))
      (Measure.infinitePi fun _ ↦ (P.map (ξ 0)).map (f n)) P :=
    (hξ.hasLaw_infinitePi (fun i ↦ ⟨hξm i, (hident i).map_eq⟩)
      (aemeasurable_pi_iff.2 hξm)).infinitePi_map_pi fun _ ↦ by fun_prop
  have hpath (n : ℕ) : Measurable fun x : ℕ → ℝ ↦ stepPath n fun j ↦ ∑ i ∈ range j, x i :=
    (measurable_stepPath n).comp (by fun_prop)
  simp_rw [stepPath_sum_range_sub_mul_div]
  refine hwalk.congr_map (fun n ↦ (hpath n).comp_aemeasurable (hlaw n).aemeasurable)
    hwalk.aemeasurable_limit (.of_forall fun n ↦ ?_) rfl
  rw [← (hlaw n).map_eq, AEMeasurable.map_map_of_aemeasurable (hpath n).aemeasurable
    (hlaw n).aemeasurable]
  simp only [f, Function.comp_def]

/-- **The limiting Lévy process exists.** Let `ξ 0, ξ 1, …` be independent identically distributed
real random variables with partial sums `S j`. If `(S n - b n) / a n` converges in distribution to
`ν`, then there is a law `Q` on `D([0, ∞); ℝ)` under which the coordinate process is a Lévy process
with law `ν` at time `1`, and the step paths `t ↦ (S ⌊n t⌋ - ⌊n t⌋ b n / n) / a n` converge in
distribution to it. The law `Q` is unique, by `TauCeti.IsInfinitelyDivisible.existsUnique_levyLaw`.
-/
theorem exists_isLevyProcess_tendstoInDistribution_stepPath (hξ : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (h : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, ξ i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) :
    ∃ (Q : Measure (Cadlag ℝ)) (_ : IsProbabilityMeasure Q),
      IsLevyProcess (fun t (x : Cadlag ℝ) ↦ x t) Q ∧ Q.map (fun x ↦ x 1) = ν ∧
        TendstoInDistribution (fun (n : ℕ) ω ↦ stepPath n fun j ↦
          (∑ i ∈ range j, ξ i ω - j * b n / n) / a n) atTop id (fun _ ↦ P) Q := by
  have hν : IsInfinitelyDivisible ν :=
    ((hξ.tendstoInDistribution_sum_range_sub_div_iff_iid hident).1 h).isInfinitelyDivisible_of_iid
      tendsto_id
  obtain ⟨Q, ⟨hQ, hQ1⟩, -⟩ := hν.existsUnique_levyLaw
  have hQp := hQ.isProbabilityMeasure
  exact ⟨Q, hQp, hQ, hQ1,
    hξ.tendstoInDistribution_stepPath_levy hident h hQ.toIsLevyProcessInLaw hQ1⟩

/-- **The largest step converges to the largest jump.** Let `ξ 0, ξ 1, …` be independent identically
distributed real random variables with partial sums `S j`, such that `(S n - b n) / a n` converges
in distribution to `ν`, and let the random càdlàg path `Y` be a Lévy process with `Y 1` of law `ν`.
Then for every `T` the maximum of `|(ξ j - b n / n) / a n|` over `j < ⌊n T⌋`, which is `0` if there
is no such `j`, converges in distribution to the largest absolute jump of `Y` on `[0, T]`. -/
theorem tendstoInDistribution_sup_nnnorm_sub_div_levy (hξ : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (h : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, ξ i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν)
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P') (hY1 : P'.map (fun ω ↦ Y ω 1) = ν) (T : ℝ≥0) :
    TendstoInDistribution (fun (n : ℕ) ω ↦
        (((range ⌊n * T⌋₊).sup fun j ↦ ‖(ξ j ω - b n / n) / a n‖₊ : ℝ≥0) : ℝ)) atTop
      (fun ω ↦ (Y ω).maxJump T) (fun _ ↦ P) P' := by
  -- A Lévy process has no fixed jump.
  have hcont : ∀ᵐ ω ∂P', ContinuousAt (Y ω) T := by
    filter_upwards [hY.ae_leftLim_eq T] with ω hω
    exact (Y ω).isCadlag.inseparable_leftLim_iff.1 (.of_eq hω)
  simpa only [stepPath_sum_range_sub_mul_div, maxJump_stepPath_sum_range] using
    (hξ.tendstoInDistribution_stepPath_levy hident h hY hY1).cadlag_maxJump_apply hcont

/-- **The largest step in the domain of attraction of a stable law.** Let `ξ 0, ξ 1, …` be
independent identically distributed real random variables with partial sums `S j`, such that
`(S n - b n) / a n` converges in distribution to the stable law `S₀(α, β, s, m)`. Then for `r > 0`
the maximum of `|(ξ j - b n / n) / a n|` over `j < ⌊n t⌋`, which is `0` if there is no such `j`, is
at most `r` with probability tending to `exp (-2 C t (s / r) ^ α)`, where
`C = stableTailConstant α`. For `α = 2` or `s = 0` the limit is `1`, so that the maximum tends to
`0` in probability. If `a n > 0` for large `n`, every limit law of the normalized sums is of this
form: it is a point mass, which is the case `s = 0`, or a stable law, by
`ProbabilityTheory.iIndepFun.exists_eq_stableMeasure_of_tendstoInDistribution`. -/
theorem tendsto_measureReal_sup_nnnorm_sub_div_le_of_stableMeasure (hξ : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P) {α β m : ℝ} {s : ℝ≥0}
    [IsProbabilityMeasure (stableMeasure α β s m)]
    (h : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, ξ i ω - b n) / a n) atTop id
      (fun _ ↦ P) (stableMeasure α β s m)) (t : ℝ≥0) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ P.real {ω | (((range ⌊n * t⌋₊).sup fun j ↦
      ‖(ξ j ω - b n / n) / a n‖₊ : ℝ≥0) : ℝ) ≤ r}) atTop
      (𝓝 (Real.exp (-(2 * stableTailConstant α * t * (s / r) ^ α)))) := by
  obtain ⟨Q, hQp, hQ, hQ1, -⟩ := hξ.exists_isLevyProcess_tendstoInDistribution_stepPath hident h
  have hQ' := hQ.toIsLevyProcessInLaw
  obtain ⟨T, hT⟩ := hQ.exists_hasLevyTriplet
  -- The law of the largest jump of the limiting process has no atom at `r`.
  have hne : ∀ᵐ x ∂Q, x.maxJump t ≠ r := hQ'.ae_maxJump_ne (Y := id) hT t hr.ne'
    (HasLevyTriplet.levyMeasure_setOf_abs_eq_of_stableMeasure (hQ1 ▸ hT) r)
  have hnull : Q ((fun x ↦ x.maxJump t) ⁻¹' frontier (Set.Iic r)) = 0 :=
    measure_eq_zero_iff_ae_notMem.2 (hne.mono fun x hx hxr ↦ hx (frontier_Iic_subset r hxr))
  have hlim := (hξ.tendstoInDistribution_sup_nnnorm_sub_div_levy hident h (Y := id) hQ' hQ1
    t).tendsto_measure_preimage_of_null_frontier hnull
  rw [← hQ'.measureReal_maxJump_le_of_stableMeasure (Y := id) hQ1 t hr]
  simpa only [measureReal_def, Set.preimage, Set.mem_Iic, id, Function.comp_def] using
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hlim

/-- **First-passage times converge to those of the Lévy process.** Let `ξ 0, ξ 1, …` be independent
identically distributed real random variables with partial sums `S j`, such that `(S n - b n) / a n`
converges in distribution to `ν`, and let the random càdlàg path `Y` be a Lévy process with `Y 1` of
law `ν`. For a level `u`, let `T n u` be the first `j` with `(S j - j b n / n) / a n > u`, or `∞` if
there is none. Then for countably many levels `u k`, the times `T n (u k) / n` converge jointly in
distribution in `[0, ∞]` to the first-passage times of `Y` above the `u k`, provided that the
first-passage time above each `u k` is almost surely J1-continuous at `Y`. All but countably many
levels qualify, by `AEMeasurable.countable_setOf_not_ae_continuousAt_firstPassage`. -/
theorem tendstoInDistribution_firstPassage_pi_levy (hξ : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (h : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, ξ i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν)
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P') (hY1 : P'.map (fun ω ↦ Y ω 1) = ν)
    {κ : Type*} [Countable κ] {u : κ → ℝ}
    (hu : ∀ k, ∀ᵐ ω ∂P', ContinuousAt (firstPassage (u k)) (Y ω)) :
    TendstoInDistribution (fun (n : ℕ) ω k ↦
        ⨅ (j : ℕ) (_ : u k < (∑ i ∈ range j, ξ i ω - j * b n / n) / a n), (j / n : ℝ≥0∞)) atTop
      (fun ω k ↦ (Y ω).firstPassage (u k)) (fun _ ↦ P) P' := by
  simpa only [firstPassage_stepPath, ENNReal.coe_natCast] using
    (hξ.tendstoInDistribution_stepPath_levy hident h hY hY1).firstPassage_pi hu

/-- Let `ξ 0, ξ 1, …` be independent identically distributed real random variables with partial sums
`S j`, such that `(S n - b n) / a n` converges in distribution to `ν`, and let the random càdlàg
path `Y` be a Lévy process with `Y 1` of law `ν`. For all but countably many levels `u`, the first
`j` with `(S j - j b n / n) / a n > u`, divided by `n`, converges in distribution in `[0, ∞]` to the
first-passage time of `Y` above `u`. The time is `∞` if there is no such `j`. -/
theorem countable_setOf_not_tendstoInDistribution_firstPassage_levy (hξ : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (h : TendstoInDistribution (fun n ω ↦ (∑ i ∈ range n, ξ i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν)
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P') (hY1 : P'.map (fun ω ↦ Y ω 1) = ν) :
    {u : ℝ | ¬TendstoInDistribution (fun (n : ℕ) ω ↦
        ⨅ (j : ℕ) (_ : u < (∑ i ∈ range j, ξ i ω - j * b n / n) / a n), (j / n : ℝ≥0∞)) atTop
      (fun ω ↦ (Y ω).firstPassage u) (fun _ ↦ P) P'}.Countable := by
  simpa only [firstPassage_stepPath, ENNReal.coe_natCast] using
    (hξ.tendstoInDistribution_stepPath_levy hident h hY
      hY1).countable_setOf_not_tendstoInDistribution_firstPassage

end ProbabilityTheory.iIndepFun

namespace TauCeti.IsInDomainOfAttraction

/-- **Paths of random walks in a domain of attraction.** Let `μ` lie in the domain of attraction of
`ν`, and let the random càdlàg path `Y` be a Lévy process with `Y 1` of law `ν`. Then there are
`a n > 0` and `b n` such that the step paths `t ↦ (S ⌊n t⌋ - ⌊n t⌋ b n / n) / a n` converge in
distribution to `Y`, where `S` is the random walk with independent steps of law `μ`. The law `ν`
need not be stable: if it is a point mass, `Y` is almost surely a deterministic drift. -/
theorem exists_tendstoInDistribution_stepPath {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → Cadlag ℝ} {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (h : IsInDomainOfAttraction μ ν)
    (hY : IsLevyProcessInLaw (fun t ω ↦ Y ω t) P) (hY1 : P.map (fun ω ↦ Y ω 1) = ν) :
    ∃ a b : ℕ → ℝ, (∀ n, 0 < a n) ∧
      TendstoInDistribution (fun (n : ℕ) (x : ℕ → ℝ) ↦ stepPath n fun j ↦
        (∑ i ∈ range j, x i - j * b n / n) / a n) atTop Y
        (fun _ ↦ Measure.infinitePi fun _ ↦ μ) P := by
  obtain ⟨a, b, ha, h⟩ := isInDomainOfAttraction_iff.1 h
  have hiid := μ.isIndependentIdenticallyDistributed_eval_infinitePi (ι := ℕ)
  exact ⟨a, b, ha, hiid.iIndepFun.tendstoInDistribution_stepPath_levy (hiid.identDistrib · 0)
    ((hiid.iIndepFun.tendstoInDistribution_pi_sum_sub_div_iff hiid.hasLaw).1 h) hY hY1⟩

end TauCeti.IsInDomainOfAttraction
