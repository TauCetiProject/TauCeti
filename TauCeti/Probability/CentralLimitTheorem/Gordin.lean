/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.CentralLimitTheorem.ConditionalVariance
public import TauCeti.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Occupation.Ergodic
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Gordin's central limit theorem for finite Markov chains

Let `κ` be an irreducible Markov kernel on a finite state space `S`, with transition matrix `P`
and stationary probability `π`, and let `f : S → ℝ`. If `g` solves the Poisson equation
`g - P g = f - E_π f`, then from every initial probability `ν` the normalized sums

  `n^{-1/2} ∑_{j < n} (f (X j) - E_π f)`

of the chain converge in law to the centred Gaussian law `N(0, σ²)` with
`σ² = ∑_x π {x} (g x ^ 2 - (P g x) ^ 2)`
(`ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw_of_poisson`). The chain
may be periodic and need not start from `π`. Since every irreducible chain has such a `g`, the
same holds with `σ²` the asymptotic variance `ProbabilityTheory.Kernel.asymptoticVariance` of `f`,
with no Poisson solution in the statement
(`ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw`).

## Main results

* `MeasureTheory.Measure.condExp_comp_eval_eval_succ_markovChainLaw`: the one-step Markov
  property for bounded measurable functions `F (X j) (X (j + 1))` of two consecutive states.
* `MeasureTheory.Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw` and
  `MeasureTheory.Measure.condExp_sub_transitionMatrix_mulVec_sq_markovChainLaw`: the increments
  `g (X (j + 1)) - (P g) (X j)` are martingale differences for the history filtration, with
  conditional variance `Var[g; κ (X j)]`.
* `ProbabilityTheory.Kernel.Invariant.integral_variance_eq_sum_measureReal_mul_sub_sq`: the
  `π`-mean of the row variances of `g` is `∑_x π {x} (g x ^ 2 - (P g x) ^ 2)`.
* `ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw_of_poisson`: Gordin's
  central limit theorem, given a solution `g` of the Poisson equation.
* `ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw`: the same with the
  asymptotic variance of `f`.

## Implementation notes

The proof is Gordin's martingale decomposition. The increments
`M j = g (X (j + 1)) - (P g) (X j)` are bounded martingale differences for the natural filtration
of the path, and the Poisson equation telescopes the centred sums into
`∑_{j < n} (f (X j) - E_π f) = ∑_{j < n} M j + g (X 0) - g (X n)`. The conditional variance of
`M j` given the history up to time `j` is the variance of `g` under the row `κ (X j)`, so the
ergodic theorem for finite irreducible chains
(`ProbabilityTheory.Kernel.Invariant.ae_tendsto_inv_smul_sum_range_markovChainLaw`) makes the
averages of these conditional variances converge almost surely to their `π`-mean, which is `σ²`
by stationarity. The martingale central limit theorem for bounded martingale differences
(`TauCeti.MeasureTheory.tendstoInDistribution_inv_sqrt_mul_sum_of_condVar_of_abs_le`) gives the
limit of the martingale part. The boundary term `(g (X 0) - g (X n)) / √n` tends to `0`
uniformly, and Slutsky's lemma (`MeasureTheory.tendstoInDistribution_of_tendstoInMeasure_sub`)
transfers the limit.

## References

* M. I. Gordin, The central limit theorem for stationary processes, *Soviet Mathematics Doklady*
  10 (1969), 1174–1176.
* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press, 2019,
  Example 8.3.4, for the stationary aperiodic case.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open TauCeti TauCeti.Probability
open scoped Matrix NNReal Topology

namespace TauCeti.Probability

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] (κ : Kernel α α)
  [IsMarkovKernel κ]

/-- Started at `a`, the expectation of a function of the first two states of the chain is the
expectation of the function at `a` under the row `κ a`. -/
theorem integral_comp_eval_zero_eval_one_markovChainLaw_dirac (a : α) {F : α → α → ℝ}
    (hF : Measurable (F a)) :
    ∫ y, F (y 0) (y 1) ∂markovChainLaw (Measure.dirac a) κ = ∫ z, F a z ∂κ a := by
  have h0 : (fun y : ℕ → α => F (y 0) (y 1)) =ᵐ[markovChainLaw (Measure.dirac a) κ]
      fun y => F a (y 1) :=
    (markovChainLaw_dirac_ae_apply_zero κ a).mono fun y hy => by simp only [hy]
  rw [integral_congr_ae h0,
    ← integral_map (measurable_pi_apply 1).aemeasurable hF.aestronglyMeasurable,
    markovChainLaw_map_eval_succ, markovChainLaw_map_eval_zero,
    Measure.dirac_bind κ.measurable]

/-- **The one-step Markov property for functions of two consecutive states.** For a finite
initial measure and a bounded measurable function `F` of two states, the conditional expectation
of `F (X j) (X (j + 1))` given the history `X 0, …, X j` is the expectation of `F (X j)` under
the row `κ (X j)`. -/
theorem _root_.MeasureTheory.Measure.condExp_comp_eval_eval_succ_markovChainLaw
    (ν : Measure α) [IsFiniteMeasure ν] (j : ℕ) {F : α → α → ℝ}
    (hF : Measurable (Function.uncurry F)) (hFb : ∃ C, ∀ x y, |F x y| ≤ C) :
    (markovChainLaw ν κ)[fun ω => F (ω j) (ω (j + 1)) | Filtration.piLE j]
      =ᵐ[markovChainLaw ν κ] fun ω => ∫ y, F (ω j) y ∂κ (ω j) := by
  have : IsFiniteMeasure (markovChainLaw ((κ ^ j : Kernel α α) ∘ₘ ν) κ) := by
    rw [← Measure.markovChainLaw_map_shift_iterate]; infer_instance
  obtain ⟨C, hC⟩ := hFb
  have hm : Measurable fun y : ℕ → α => F (y 0) (y 1) :=
    hF.comp (f := fun y : ℕ → α => (y 0, y 1))
      ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have h := Measure.condExp_shift_iterate_markovChainLaw ν κ j
    (Integrable.of_bound hm.aestronglyMeasurable C (Eventually.of_forall fun y => hC _ _))
  simp only [shift_iterate_apply, zero_add, add_comm 1 j] at h
  exact h.trans (Eventually.of_forall fun ω =>
    integral_comp_eval_zero_eval_one_markovChainLaw_dirac κ (ω j) hF.of_uncurry_left)

/-- A function of two states of a finite state space is bounded. -/
private lemma exists_forall_abs_le {S : Type*} [Finite S] (F : S → S → ℝ) :
    ∃ C, ∀ x y, |F x y| ≤ C := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : S × S => |F p.1 p.2|
  exact ⟨C, fun x y => hC (x, y)⟩

section Fintype

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

variable (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S) [IsFiniteMeasure ν]

/-- **Gordin's martingale differences.** For a chain on a finite state space with transition
matrix `P` and every function `g`, the increments `g (X (j + 1)) - (P g) (X j)` are martingale
differences for the history filtration. -/
theorem _root_.MeasureTheory.Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw
    (g : S → ℝ) (j : ℕ) :
    (markovChainLaw ν κ)[fun ω => g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j) |
      Filtration.piLE j] =ᵐ[markovChainLaw ν κ] 0 := by
  refine (Measure.condExp_comp_eval_eval_succ_markovChainLaw κ ν j
    (F := fun x y => g y - (κ.transitionMatrix *ᵥ g) x) (measurable_of_finite _)
    (exists_forall_abs_le _)).trans (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Pi.zero_apply, integral_sub Integrable.of_finite (integrable_const _), integral_const,
    probReal_univ, one_smul]
  simp only [Kernel.transitionMatrix_mulVec, sub_self]

/-- **The conditional variance of Gordin's martingale differences.** For a chain on a finite state
space with transition matrix `P`, the conditional second moment of the increment
`g (X (j + 1)) - (P g) (X j)` given the history up to time `j` is the variance of `g` under the
row `κ (X j)`. -/
theorem _root_.MeasureTheory.Measure.condExp_sub_transitionMatrix_mulVec_sq_markovChainLaw
    (g : S → ℝ) (j : ℕ) :
    (markovChainLaw ν κ)[fun ω => (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j)) ^ 2 |
      Filtration.piLE j] =ᵐ[markovChainLaw ν κ] fun ω => Var[g; κ (ω j)] := by
  refine (Measure.condExp_comp_eval_eval_succ_markovChainLaw κ ν j
    (F := fun x y => (g y - (κ.transitionMatrix *ᵥ g) x) ^ 2) (measurable_of_finite _)
    (exists_forall_abs_le _)).trans (Eventually.of_forall fun ω => ?_)
  simp only [variance_eq_integral (measurable_of_finite g).aemeasurable,
    Kernel.transitionMatrix_mulVec]

omit [MeasurableSingletonClass S] [IsMarkovKernel κ] in
/-- The Poisson equation `g - P g = f - E_π f` telescopes the centred sums of `f` along any
sequence of states into the sums of the increments `g (x (j + 1)) - (P g) (x j)` and the boundary
term `g (x 0) - g (x n)`. -/
private lemma sum_range_sub_integral_eq_of_poisson {π : Measure S} {f g : S → ℝ}
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - ∫ y, f y ∂π) (x : ℕ → S) (n : ℕ) :
    ∑ j ∈ range n, (f (x j) - ∫ y, f y ∂π) =
      ∑ j ∈ range n, (g (x (j + 1)) - (κ.transitionMatrix *ᵥ g) (x j)) + (g (x 0) - g (x n)) := by
  rw [← Finset.sum_range_sub' (fun j => g (x j)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hg]
  ring

end Fintype

end TauCeti.Probability

namespace ProbabilityTheory.Kernel.Invariant

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ]

/-- For a stationary finite measure `π` of a Markov kernel on a finite state space with transition
matrix `P`, the `π`-mean of the variances of `g` under the rows of the kernel is
`∑_x π {x} (g x ^ 2 - (P g x) ^ 2)`. -/
theorem integral_variance_eq_sum_measureReal_mul_sub_sq {π : Measure S} [IsFiniteMeasure π]
    (hπ : κ.Invariant π) (g : S → ℝ) :
    ∫ x, Var[g; κ x] ∂π = ∑ x, π.real {x} * (g x ^ 2 - (κ.transitionMatrix *ᵥ g) x ^ 2) := by
  have hvar (x : S) : Var[g; κ x] =
      (κ.transitionMatrix *ᵥ fun y => g y ^ 2) x - (κ.transitionMatrix *ᵥ g) x ^ 2 := by
    simp only [variance_eq_sub (MemLp.of_discrete (μ := κ x) (f := g)), transitionMatrix_mulVec,
      Pi.pow_apply]
  have hsum : ∑ x, π.real {x} * (κ.transitionMatrix *ᵥ fun y => g y ^ 2) x =
      ∑ x, π.real {x} * g x ^ 2 := by
    simpa only [integral_fintype Integrable.of_finite, smul_eq_mul] using
      hπ.integral_transitionMatrix_mulVec fun y => g y ^ 2
  simp only [integral_fintype Integrable.of_finite, smul_eq_mul, hvar, mul_sub,
    Finset.sum_sub_distrib, hsum]

variable [IsIrreducible Measure.count κ] {π : Measure S} [IsProbabilityMeasure π]

/-- **Gordin's central limit theorem for finite Markov chains.** Let `κ` be an irreducible
Markov kernel on a finite state space with stationary probability `π`, and let `g` solve the
Poisson equation `g - P g = f - E_π f`. From every initial probability `ν`, the normalized sums
`n^{-1/2} ∑_{j < n} (f (X j) - E_π f)` converge in law to `N(0, σ²)`, where
`σ² = ∑_x π {x} (g x ^ 2 - (P g x) ^ 2)`. The chain may be periodic. -/
theorem tendstoInDistribution_markovChainLaw_of_poisson (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] {f g : S → ℝ}
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - ∫ y, f y ∂π)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0
      (∑ x, π.real {x} * (g x ^ 2 - (κ.transitionMatrix *ᵥ g) x ^ 2)).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → S) ↦ (√n)⁻¹ * ∑ j ∈ range n, (f (ω j) - ∫ y, f y ∂π)) atTop Z
      (fun _ ↦ markovChainLaw ν κ) μ' := by
  set μ := markovChainLaw ν κ
  -- Gordin's martingale differences `M j = g (X (j + 1)) - (P g) (X j)`.
  set M : ℕ → (ℕ → S) → ℝ := fun j ω => g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j)
  have heval (j : ℕ) : Measurable fun ω : ℕ → S => ω j := measurable_pi_apply j
  have hMm (j : ℕ) : Measurable[Filtration.piLE (j + 1)] (M j) :=
    ((measurable_of_finite g).comp (Filtration.adapted_piLE (j + 1))).sub
      ((measurable_of_finite (κ.transitionMatrix *ᵥ g)).comp ((Filtration.adapted_piLE j).mono
        (Filtration.piLE.mono j.le_succ) le_rfl))
  obtain ⟨B, hB⟩ := exists_forall_abs_le fun x y => g y - (κ.transitionMatrix *ᵥ g) x
  -- By the ergodic theorem, the averaged conditional variances converge to `σ²`.
  have hV : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ range n, μ[fun ω ↦ M j ω ^ 2 | Filtration.piLE j] ω)
      atTop (fun _ ↦
        ((∑ x, π.real {x} * (g x ^ 2 - (κ.transitionMatrix *ᵥ g) x ^ 2)).toNNReal : ℝ)) := by
    rw [← hπ.integral_variance_eq_sum_measureReal_mul_sub_sq,
      Real.coe_toNNReal _ (integral_nonneg fun x => variance_nonneg _ _)]
    refine (tendstoInMeasure_of_tendsto_ae (fun n => ?_)
      (by simpa only [smul_eq_mul] using
        hπ.ae_tendsto_inv_smul_sum_range_markovChainLaw ν fun x => Var[g; κ x])).congr_left
      fun n => ?_
    · refine (Measurable.const_mul ?_ _).aestronglyMeasurable
      exact Finset.measurable_sum _ fun j _ =>
        (measurable_of_finite fun x : S => Var[g; κ x]).comp (heval j)
    · filter_upwards [ae_all_iff.2 (Measure.condExp_sub_transitionMatrix_mulVec_sq_markovChainLaw
        κ ν g)] with ω hω
      simp only [μ, M, hω]
  have hmart := TauCeti.MeasureTheory.tendstoInDistribution_inv_sqrt_mul_sum_of_condVar_of_abs_le
    (fun j => (hMm j).stronglyMeasurable)
    (Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw κ ν g) B
    (fun j => ae_of_all _ fun ω => hB (ω j) (ω (j + 1))) _ hV hZ
  -- The boundary term `(g (X 0) - g (X n)) / √n` tends to `0` uniformly (Slutsky).
  obtain ⟨C, hC⟩ := exists_forall_abs_le fun x y => g x - g y
  have hYm (n : ℕ) :
      Measurable fun ω : ℕ → S => (√n)⁻¹ * ∑ j ∈ range n, (f (ω j) - ∫ y, f y ∂π) :=
    (Finset.measurable_sum _ fun j _ =>
      ((measurable_of_finite f).comp (heval j)).sub_const _).const_mul _
  have hXm (n : ℕ) : Measurable fun ω => (√n)⁻¹ * ∑ j ∈ range n, M j ω :=
    (Finset.measurable_sum _ fun j _ => (hMm j).mono (Filtration.piLE.le _) le_rfl).const_mul _
  have hlim : Tendsto (fun n : ℕ => (√n)⁻¹ * C) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).mul_const C
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z hmart
    (tendstoInMeasure_of_tendsto_ae (fun n => ((hYm n).sub (hXm n)).aestronglyMeasurable)
      (Eventually.of_forall fun ω => squeeze_zero_norm (fun n => ?_) hlim))
    fun n => (hYm n).aemeasurable
  simp only [Pi.sub_apply, sum_range_sub_integral_eq_of_poisson κ hg]
  rw [mul_add, add_sub_cancel_left, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hC _ _) (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- **Gordin's central limit theorem with the asymptotic variance.** For an irreducible Markov
kernel on a finite state space with stationary probability `π` and every function `f`, from every
initial probability `ν` the normalized sums `n^{-1/2} ∑_{j < n} (f (X j) - E_π f)` converge in
law to `N(0, σ²(f))`, where `σ²(f)` is the asymptotic variance of `f`. -/
theorem tendstoInDistribution_markovChainLaw [DecidableEq S] (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] (f : S → ℝ)
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ'] {Z : Ω' → ℝ}
    (hZ : HasLaw Z (gaussianReal 0 (κ.asymptoticVariance π f).toNNReal) μ') :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → S) ↦ (√n)⁻¹ * ∑ j ∈ range n, (f (ω j) - ∫ y, f y ∂π)) atTop Z
      (fun _ ↦ markovChainLaw ν κ) μ' := by
  have hA := isUnit_one_sub_transitionMatrix_add_stationaryMatrix (κ := κ) π
  have hg := fundamentalMatrix_mulVec_sub_transitionMatrix_mulVec hπ hA f
  rw [asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq hπ hA hg] at hZ
  exact hπ.tendstoInDistribution_markovChainLaw_of_poisson ν (fun x => congrFun hg x) hZ

end ProbabilityTheory.Kernel.Invariant
