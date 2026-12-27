/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.CentralLimitTheorem.ConditionalVariance
public import TauCeti.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.RatioLimit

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

* `TauCeti.Probability.memLp_top_comp_eval_eval` and
  `TauCeti.Probability.stronglyMeasurable_piLE_succ`: for a finite state space, functions of two
  coordinates of the path are bounded, and functions of the states at the times `j` and `j + 1` are
  known at time `j + 1`.
* `MeasureTheory.Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw` and
  `MeasureTheory.Measure.condExp_sub_transitionMatrix_mulVec_sq_markovChainLaw`: the increments
  `g (X (j + 1)) - (P g) (X j)` are martingale differences for the history filtration, with
  conditional variance `Var[g; κ (X j)]`.
* `ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw_of_poisson`: Gordin's
  central limit theorem, given a solution `g` of the Poisson equation.
* `ProbabilityTheory.Kernel.Invariant.tendstoInDistribution_markovChainLaw`: the same with the
  asymptotic variance of `f`.

## Implementation notes

The proof is Gordin's martingale decomposition. The increments
`M j = g (X (j + 1)) - (P g) (X j)` are bounded martingale differences for the natural filtration
of the path, and the Poisson equation telescopes the centred sums into
`∑_{j < n} (f (X j) - E_π f) = ∑_{j < n} M j + g (X 0) - g (X n)`. The conditional variance of
`M j` given the history up to time `j` is the variance of `g` under the row `κ (X j)`; both facts
come from the one-step Markov property for functions of two consecutive states
(`MeasureTheory.Measure.condExp_comp_eval_eval_succ_markovChainLaw`). The strong law for
irreducible chains
(`ProbabilityTheory.Kernel.Invariant.ae_tendsto_inv_smul_sum_range_markovChainLaw`) makes the
averages of these conditional variances converge almost surely to their `π`-mean, which is `σ²`
by stationarity
(`ProbabilityTheory.Kernel.Invariant.integral_variance_eq_sum_measureReal_mul_sub_sq`). The
martingale central limit theorem for bounded martingale differences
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

section Finite

variable {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- For a finite state space every function of two coordinates of the path is bounded. -/
theorem memLp_top_comp_eval_eval (F : S → S → ℝ) (i j : ℕ) (μ : Measure (ℕ → S)) :
    MemLp (fun ω : ℕ → S ↦ F (ω i) (ω j)) ⊤ μ := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : S × S ↦ ‖F p.1 p.2‖
  have hF : Measurable (Function.uncurry F ∘ fun ω : ℕ → S ↦ (ω i, ω j)) :=
    (measurable_of_finite _).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  exact memLp_top_of_bound (f := fun ω : ℕ → S ↦ F (ω i) (ω j)) hF.aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ hC (ω i, ω j))

/-- For a finite state space a function of the states at the times `j` and `j + 1` is known at time
`j + 1`. -/
theorem stronglyMeasurable_piLE_succ (F : S → S → ℝ) (j : ℕ) :
    StronglyMeasurable[Filtration.piLE (j + 1)] fun ω : ℕ → S ↦ F (ω j) (ω (j + 1)) := by
  have hF : Measurable[Filtration.piLE (j + 1)]
      (Function.uncurry F ∘ fun ω : ℕ → S ↦ (ω j, ω (j + 1))) :=
    (measurable_of_finite _).comp
      (((Filtration.adapted_piLE j).mono (Filtration.piLE.mono j.le_succ) le_rfl).prodMk
        (Filtration.adapted_piLE (j + 1)))
  exact hF.stronglyMeasurable

end Finite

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
  refine (Measure.condExp_comp_eval_eval_succ_markovChainLaw ν κ j
    (F := fun x y => g y - (κ.transitionMatrix *ᵥ g) x) (measurable_of_finite _)
    ((memLp_top_comp_eval_eval (fun x y => g y - (κ.transitionMatrix *ᵥ g) x) j (j + 1)
      _).integrable le_top)).trans (Eventually.of_forall fun ω => ?_)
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
  refine (Measure.condExp_comp_eval_eval_succ_markovChainLaw ν κ j
    (F := fun x y => (g y - (κ.transitionMatrix *ᵥ g) x) ^ 2) (measurable_of_finite _)
    ((memLp_top_comp_eval_eval (fun x y => (g y - (κ.transitionMatrix *ᵥ g) x) ^ 2) j (j + 1)
      _).integrable le_top)).trans (Eventually.of_forall fun ω => ?_)
  simp only [variance_eq_integral (measurable_of_finite g).aemeasurable,
    Kernel.transitionMatrix_mulVec]

end Fintype

end TauCeti.Probability

namespace ProbabilityTheory.Kernel.Invariant

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ] [IsIrreducible Measure.count κ]
  {π : Measure S} [IsProbabilityMeasure π]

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
    (stronglyMeasurable_piLE_succ (fun x y => g y - (κ.transitionMatrix *ᵥ g) x) j).measurable
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : S × S => |g p.2 - (κ.transitionMatrix *ᵥ g) p.1|
  -- By the ergodic theorem, the averaged conditional variances converge to `σ²`.
  have hV : TendstoInMeasure μ
      (fun (n : ℕ) ω ↦ (n : ℝ)⁻¹ * ∑ j ∈ range n, μ[fun ω ↦ M j ω ^ 2 | Filtration.piLE j] ω)
      atTop (fun _ ↦
        ((∑ x, π.real {x} * (g x ^ 2 - (κ.transitionMatrix *ᵥ g) x ^ 2)).toNNReal : ℝ)) := by
    rw [← hπ.integral_variance_eq_sum_measureReal_mul_sub_sq,
      Real.coe_toNNReal _ (integral_nonneg fun x => variance_nonneg _ _)]
    refine (tendstoInMeasure_of_tendsto_ae (fun n => ?_)
      (by simpa only [smul_eq_mul] using hπ.ae_tendsto_inv_smul_sum_range_markovChainLaw
            (Integrable.of_finite (f := fun x => Var[g; κ x])) ν)).congr_left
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
    (fun j => ae_of_all _ fun ω => hB (ω j, ω (j + 1))) _ hV hZ
  -- The boundary term `(g (X 0) - g (X n)) / √n` tends to `0` uniformly (Slutsky).
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : S × S => |g p.1 - g p.2|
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
  simp only [Pi.sub_apply, κ.sum_range_sub_eq_of_poisson hg]
  rw [mul_add, add_sub_cancel_left, norm_mul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (hC (_, _)) (inv_nonneg.2 (Real.sqrt_nonneg _))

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
