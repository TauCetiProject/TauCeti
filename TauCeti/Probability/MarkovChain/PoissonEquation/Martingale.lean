/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.Process.PathLaw.Filtration
public import Mathlib.Probability.Martingale.Centering

/-!
# The Poisson martingale of a finite Markov chain

Let `κ` be a Markov kernel on a finite state space `S` with transition matrix `P`, and let
`g : S → ℝ`. Along a path `ω : ℕ → S` of the chain, the increments

  `D j = g (ω (j + 1)) - (P g) (ω j)`

(`ProbabilityTheory.Kernel.poissonIncrement`) are martingale differences for the natural filtration
of the path, from every finite initial measure, with conditional variance
`P (g ^ 2) (X j) - (P g) (X j) ^ 2` given the path up to time `j`. Their partial sums, started at
`g (X 0)`, are the martingale part of the Doob decomposition of `n ↦ g (X n)`.

If `g` solves the Poisson equation `g - P g = f - m`, then
`∑_{j < n} (f (X j) - m) = ∑_{j < n} D j + g (X 0) - g (X n)` on every path
(`ProbabilityTheory.Kernel.sum_range_poissonIncrement`), so the centred sums of `f` along the
chain are a martingale up to a bounded boundary term. This is the decomposition behind the central
limit theorem, the mean-square error bounds and the concentration inequalities for ergodic averages
of finite chains. No stationarity, irreducibility, aperiodicity or reversibility is assumed here.

## Main results

* `ProbabilityTheory.Kernel.poissonIncrement`: the increment `D j`.
* `ProbabilityTheory.Kernel.condExp_poissonIncrement_markovChainLaw` and
  `ProbabilityTheory.Kernel.condExp_poissonIncrement_sq_markovChainLaw`: `E[D j | X 0, …, X j] = 0`
  and `E[D j ^ 2 | X 0, …, X j] = P (g ^ 2) (X j) - (P g) (X j) ^ 2`.
* `ProbabilityTheory.Kernel.martingale_sum_poissonIncrement`: `n ↦ ∑_{j < n} D j` is a martingale.
* `ProbabilityTheory.Kernel.martingalePart_markovChainLaw_ae_eq`: the martingale part of
  `n ↦ g (X n)` is `g (X 0) + ∑_{j < n} D j`.
* `ProbabilityTheory.Kernel.integral_poissonIncrement_markovChainLaw`,
  `ProbabilityTheory.Kernel.integral_poissonIncrement_mul_poissonIncrement_markovChainLaw` and
  `ProbabilityTheory.Kernel.integral_poissonIncrement_sq_markovChainLaw`: the increments are
  centred and orthogonal, and `E (D j ^ 2)` is the integral of `P (g ^ 2) - (P g) ^ 2` against the
  law `(κ ^ j) ∘ₘ ν` of `X j`.
* `ProbabilityTheory.Kernel.abs_poissonIncrement_le` and
  `ProbabilityTheory.Kernel.transitionMatrix_mulVec_sq_sub_sq_le_of_abs_sub_le`: if `g` oscillates
  by at most `c`, then `|D j| ≤ c` and `P (g ^ 2) - (P g) ^ 2 ≤ c ^ 2 / 4`.

## References

* M. I. Gordin, The central limit theorem for stationary processes, *Soviet Mathematics Doklady*
  10 (1969), 1174–1176.
* S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, second edition,
  Cambridge University Press, 2009, Chapter 17.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open TauCeti.Probability
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- The increment `g (ω (j + 1)) - (P g) (ω j)` of the Poisson martingale of `g` along the path
`ω`, where `P` is the transition matrix of `κ`. -/
def poissonIncrement (κ : Kernel S S) (g : S → ℝ) (ω : ℕ → S) (j : ℕ) : ℝ :=
  g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j)

/-- The Poisson increment unfolded: `D j = g (ω (j + 1)) - (P g) (ω j)`. -/
theorem poissonIncrement_def (κ : Kernel S S) (g : S → ℝ) (ω : ℕ → S) (j : ℕ) :
    κ.poissonIncrement g ω j = g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j) := (rfl)

/-- The Poisson increments are additive in the function. -/
theorem poissonIncrement_add (κ : Kernel S S) (g g' : S → ℝ) (ω : ℕ → S) (j : ℕ) :
    κ.poissonIncrement (g + g') ω j = κ.poissonIncrement g ω j + κ.poissonIncrement g' ω j := by
  simp only [poissonIncrement_def, Matrix.mulVec_add, Pi.add_apply]
  ring

/-- The Poisson increments are homogeneous in the function. -/
theorem poissonIncrement_smul (κ : Kernel S S) (a : ℝ) (g : S → ℝ) (ω : ℕ → S) (j : ℕ) :
    κ.poissonIncrement (a • g) ω j = a * κ.poissonIncrement g ω j := by
  simp only [poissonIncrement_def, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Telescoping the Poisson increments.** Along every path,
`∑_{j < n} D j = g (ω n) - g (ω 0) + ∑_{j < n} (g - P g) (ω j)`. In particular, if `g` solves the
Poisson equation `g - P g = f - m`, the centred sums `∑_{j < n} (f (ω j) - m)` are
`∑_{j < n} D j + g (ω 0) - g (ω n)`. -/
theorem sum_range_poissonIncrement (κ : Kernel S S) (g : S → ℝ) (ω : ℕ → S) (n : ℕ) :
    ∑ j ∈ range n, κ.poissonIncrement g ω j =
      g (ω n) - g (ω 0) + ∑ j ∈ range n, (g (ω j) - (κ.transitionMatrix *ᵥ g) (ω j)) := by
  rw [← Finset.sum_range_sub (fun j => g (ω j)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [poissonIncrement_def]
  ring

variable [MeasurableSingletonClass S]

/-- The Poisson increments of a Markov kernel vanish for a constant function. -/
@[simp]
theorem poissonIncrement_const (κ : Kernel S S) [IsMarkovKernel κ] (c : ℝ) (ω : ℕ → S)
    (j : ℕ) : κ.poissonIncrement (fun _ => c) ω j = 0 := by
  simp [poissonIncrement_def]

/-- The Poisson increment `D j` depends only on the path up to time `j + 1`. -/
theorem measurable_poissonIncrement (κ : Kernel S S) (g : S → ℝ) (j : ℕ) :
    Measurable[Filtration.piLE (X := fun _ : ℕ => S) (j + 1)]
      fun ω => κ.poissonIncrement g ω j :=
  ((measurable_of_finite g).comp (Filtration.adapted_piLE (j + 1))).sub
    ((measurable_of_finite (κ.transitionMatrix *ᵥ g)).comp
      ((Filtration.adapted_piLE j).mono (Filtration.piLE.mono j.le_succ) le_rfl))

/-- If `g` oscillates by at most `c`, then so does every Poisson increment of `g` for a Markov
kernel: `|D j| ≤ c`, because `(P g) x` is an average of values of `g`. -/
theorem abs_poissonIncrement_le {κ : Kernel S S} [IsMarkovKernel κ] {g : S → ℝ} {c : ℝ}
    (hg : ∀ x y, |g x - g y| ≤ c) (ω : ℕ → S) (j : ℕ) : |κ.poissonIncrement g ω j| ≤ c := by
  have hlo := le_transitionMatrix_mulVec_apply_of_forall_le (κ := κ) (v := g)
    (m := g (ω (j + 1)) - c) (fun y => by linarith [(abs_le.1 (hg (ω (j + 1)) y)).2]) (ω j)
  have hhi := transitionMatrix_mulVec_apply_le_of_forall_le (κ := κ) (v := g)
    (m := g (ω (j + 1)) + c) (fun y => by linarith [(abs_le.1 (hg y (ω (j + 1)))).2]) (ω j)
  rw [poissonIncrement_def, abs_le]
  constructor <;> linarith

/-- If `g` oscillates by at most `c`, then the variance `P (g ^ 2) x - (P g x) ^ 2` of `g` under
every row of a Markov kernel is at most `c ^ 2 / 4` (Popoviciu's inequality). -/
theorem transitionMatrix_mulVec_sq_sub_sq_le_of_abs_sub_le {κ : Kernel S S} [IsMarkovKernel κ]
    {g : S → ℝ} {c : ℝ} (hg : ∀ x y, |g x - g y| ≤ c) (x : S) :
    (κ.transitionMatrix *ᵥ fun y => g y ^ 2) x - (κ.transitionMatrix *ᵥ g) x ^ 2 ≤ c ^ 2 / 4 := by
  have : Nonempty S := ⟨x⟩
  obtain ⟨y₀, hy₀⟩ := Finite.exists_min g
  rw [← variance_eq_transitionMatrix_mulVec_sub_sq]
  calc Var[g; κ x] ≤ ((g y₀ + c - g y₀) / 2) ^ 2 :=
        variance_le_sq_of_bounded (ae_of_all _ fun y =>
          ⟨hy₀ y, by linarith [(abs_le.1 (hg y y₀)).2]⟩) (measurable_of_finite g).aemeasurable
    _ = c ^ 2 / 4 := by ring

/-- Every Poisson increment is integrable for every finite measure on path space. -/
theorem integrable_poissonIncrement (κ : Kernel S S) (g : S → ℝ) (μ : Measure (ℕ → S))
    [IsFiniteMeasure μ] (j : ℕ) : Integrable (fun ω => κ.poissonIncrement g ω j) μ := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : S × S => |g p.2 - (κ.transitionMatrix *ᵥ g) p.1|
  exact .of_bound ((measurable_poissonIncrement κ g j).mono (Filtration.le _ _)
    le_rfl).aestronglyMeasurable C (ae_of_all _ fun ω => hC (ω j, ω (j + 1)))

section MarkovChainLaw

variable (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S) [IsFiniteMeasure ν]

/-- **The Poisson increments are martingale differences.** For a chain on a finite state space
with transition matrix `P`, every finite initial measure and every function `g`, the increment
`g (X (j + 1)) - (P g) (X j)` has conditional expectation `0` given the path up to time `j`. -/
theorem condExp_poissonIncrement_markovChainLaw (g : S → ℝ) (j : ℕ) :
    (markovChainLaw ν κ)[fun ω => κ.poissonIncrement g ω j | Filtration.piLE j]
      =ᵐ[markovChainLaw ν κ] 0 := by
  refine (Measure.condExp_comp_eval_eval_succ_markovChainLaw ν κ j
    (F := fun x y => g y - (κ.transitionMatrix *ᵥ g) x) (measurable_of_finite _)
    (integrable_poissonIncrement κ g _ j)).trans (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [Pi.zero_apply, integral_sub Integrable.of_finite (integrable_const _), integral_const,
    probReal_univ, one_smul]
  simp only [transitionMatrix_mulVec, sub_self]

/-- **The conditional variance of the Poisson increments.** For a chain on a finite state space
with transition matrix `P`, the conditional second moment of the increment
`g (X (j + 1)) - (P g) (X j)` given the path up to time `j` is `P (g ^ 2) (X j) - (P g) (X j) ^ 2`,
the variance of `g` under the row `κ (X j)`. -/
theorem condExp_poissonIncrement_sq_markovChainLaw (g : S → ℝ) (j : ℕ) :
    (markovChainLaw ν κ)[fun ω => κ.poissonIncrement g ω j ^ 2 | Filtration.piLE j]
      =ᵐ[markovChainLaw ν κ] fun ω =>
        (κ.transitionMatrix *ᵥ fun y => g y ^ 2) (ω j) - (κ.transitionMatrix *ᵥ g) (ω j) ^ 2 := by
  obtain ⟨C, hC⟩ :=
    Finite.exists_le fun p : S × S => |(g p.2 - (κ.transitionMatrix *ᵥ g) p.1) ^ 2|
  refine (Measure.condExp_comp_eval_eval_succ_markovChainLaw ν κ j
    (F := fun x y => (g y - (κ.transitionMatrix *ᵥ g) x) ^ 2) (measurable_of_finite _)
    (.of_bound (Measurable.aestronglyMeasurable
      (by fun_prop (disch := exact measurable_of_finite _))) C
      (ae_of_all _ fun ω => hC (ω j, ω (j + 1))))).trans (Eventually.of_forall fun ω => ?_)
  dsimp only
  rw [← variance_eq_transitionMatrix_mulVec_sub_sq,
    variance_eq_integral (measurable_of_finite g).aemeasurable, transitionMatrix_mulVec]

/-- **The Poisson martingale.** For a chain on a finite state space with transition matrix `P`,
every finite initial measure and every function `g`, the sums
`n ↦ ∑_{j < n} (g (X (j + 1)) - (P g) (X j))` form a martingale for the natural filtration of the
path. -/
theorem martingale_sum_poissonIncrement (g : S → ℝ) :
    Martingale (fun n ω => ∑ j ∈ range n, κ.poissonIncrement g ω j) Filtration.piLE
      (markovChainLaw ν κ) := by
  refine martingale_of_condExp_sub_eq_zero_nat (fun n => ?_)
    (fun n => integrable_finsetSum _ fun j _ => integrable_poissonIncrement κ g _ j)
    (fun n => ?_)
  · exact (Finset.measurable_sum _ fun j hj => (measurable_poissonIncrement κ g j).mono
      (Filtration.piLE.mono (Nat.succ_le_of_lt (mem_range.1 hj))) le_rfl).stronglyMeasurable
  · have h : (fun ω => ∑ j ∈ range (n + 1), κ.poissonIncrement g ω j) -
        (fun ω => ∑ j ∈ range n, κ.poissonIncrement g ω j) =
          fun ω => κ.poissonIncrement g ω n := by
      funext ω
      simp only [Pi.sub_apply, Finset.sum_range_succ_sub_sum]
    rw [h]
    exact condExp_poissonIncrement_markovChainLaw κ ν g n

/-- **The Doob decomposition of `g (X n)`.** For a chain on a finite state space and every
function `g`, the martingale part of the process `n ↦ g (X n)` is, almost surely,
`g (X 0) + ∑_{j < n} (g (X (j + 1)) - (P g) (X j))`; its predictable part is
`∑_{j < n} ((P g) (X j) - g (X j))`. -/
theorem martingalePart_markovChainLaw_ae_eq (g : S → ℝ) (n : ℕ) :
    martingalePart (fun n (ω : ℕ → S) => g (ω n)) Filtration.piLE (markovChainLaw ν κ) n
      =ᵐ[markovChainLaw ν κ] fun ω => g (ω 0) + ∑ j ∈ range n, κ.poissonIncrement g ω j := by
  have hpair (i : ℕ) : Measurable fun ω : ℕ → S => (ω i, ω (i + 1)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply (i + 1))
  -- One step of `g (X ·)` has conditional mean `(P g) (X i) - g (X i)`.
  have hstep (i : ℕ) : (markovChainLaw ν κ)[(fun ω : ℕ → S => g (ω (i + 1))) -
      fun ω => g (ω i) | Filtration.piLE i] =ᵐ[markovChainLaw ν κ]
        fun ω => (κ.transitionMatrix *ᵥ g) (ω i) - g (ω i) := by
    refine (Measure.condExp_comp_eval_eval_succ_markovChainLaw ν κ i
      (F := fun x y => g y - g x) (measurable_of_finite _)
      ((Integrable.of_finite (f := fun p : S × S => g p.2 - g p.1)).comp_measurable
        (hpair i))).trans (Eventually.of_forall fun ω => ?_)
    dsimp only
    rw [integral_sub Integrable.of_finite (integrable_const _), integral_const, probReal_univ,
      one_smul, transitionMatrix_mulVec]
  rw [martingalePart_eq_sum]
  filter_upwards [ae_all_iff.2 hstep] with ω hω
  simp only [Pi.add_apply, Finset.sum_apply, Pi.sub_apply, hω, poissonIncrement_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **The Poisson increments are centred.** -/
theorem integral_poissonIncrement_markovChainLaw (g : S → ℝ) (j : ℕ) :
    ∫ ω, κ.poissonIncrement g ω j ∂markovChainLaw ν κ = 0 := by
  rw [← integral_condExp ((Filtration.piLE (X := fun _ : ℕ => S)).le j),
    integral_congr_ae (condExp_poissonIncrement_markovChainLaw κ ν g j)]
  simp

/-- **The Poisson increments are orthogonal.** -/
theorem integral_poissonIncrement_mul_poissonIncrement_markovChainLaw (g : S → ℝ) {i j : ℕ}
    (hij : i ≠ j) :
    ∫ ω, κ.poissonIncrement g ω i * κ.poissonIncrement g ω j ∂markovChainLaw ν κ = 0 := by
  wlog hlt : i < j generalizing i j
  · simpa only [mul_comm] using this hij.symm (by omega)
  obtain ⟨c, hc⟩ := Finite.exists_le fun p : S × S => |g p.1 - g p.2|
  -- `D i` is known at time `j`, so it comes out of the conditional expectation given time `j`.
  have hDi : StronglyMeasurable[Filtration.piLE j] fun ω => κ.poissonIncrement g ω i :=
    ((measurable_poissonIncrement κ g i).mono (Filtration.piLE.mono hlt) le_rfl).stronglyMeasurable
  have hint := (integrable_poissonIncrement κ g (markovChainLaw ν κ) j).bdd_mul
    (hDi.mono (Filtration.le _ j)).aestronglyMeasurable
    (ae_of_all _ fun ω => abs_poissonIncrement_le (fun x y => hc (x, y)) ω i)
  rw [← integral_condExp ((Filtration.piLE (X := fun _ : ℕ => S)).le j)]
  refine (integral_congr_ae ((condExp_mul_of_stronglyMeasurable_left hDi hint
    (integrable_poissonIncrement κ g _ j)).trans
    (EventuallyEq.rfl.mul (condExp_poissonIncrement_markovChainLaw κ ν g j)))).trans ?_
  simp

/-- **The second moment of a Poisson increment.** `E (D j ^ 2)` is the integral of the row
variance `P (g ^ 2) - (P g) ^ 2` against the law `(κ ^ j) ∘ₘ ν` of the state at time `j`. -/
theorem integral_poissonIncrement_sq_markovChainLaw (g : S → ℝ) (j : ℕ) :
    ∫ ω, κ.poissonIncrement g ω j ^ 2 ∂markovChainLaw ν κ =
      ∫ x, ((κ.transitionMatrix *ᵥ fun y => g y ^ 2) x - (κ.transitionMatrix *ᵥ g) x ^ 2)
        ∂((κ ^ j) ∘ₘ ν) := by
  rw [← integral_condExp ((Filtration.piLE (X := fun _ : ℕ => S)).le j),
    integral_congr_ae (condExp_poissonIncrement_sq_markovChainLaw κ ν g j),
    ← Measure.markovChainLaw_map_eval,
    integral_map (measurable_pi_apply j).aemeasurable (measurable_of_finite _).aestronglyMeasurable]

end MarkovChainLaw

end ProbabilityTheory.Kernel
