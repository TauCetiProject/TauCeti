/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.Probability.Martingale.Centering
public import Mathlib.Probability.Moments.Variance
public import TauCeti.Probability.Kernel.Matrix.Transition
public import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Difference.Series

/-!
# The Poisson martingale of a finite Markov chain

For an observable `g`, subtract its one-step conditional mean at time `j` from its value at time
`j + 1`. These increments have conditional mean zero and conditional second moment equal to the
variance of `g` under the transition law at the current state. Their partial sums are a martingale
starting from zero. If `g` solves a Poisson equation, the sum of the centred observations on any
time interval differs from the corresponding martingale sum by the change in `g` at the endpoints.

This is the martingale decomposition used in Gordin's approach to limit theorems for stationary
processes. It also gives finite-sample moment identities from arbitrary initial laws.

## References

* M. I. Gordin, *The central limit theorem for stationary processes*, Soviet Mathematics Doklady
  10 (1969), 1174–1176.
-/

public section

noncomputable section

open Filter Finset MeasureTheory TauCeti.Probability
open scoped ENNReal Matrix ProbabilityTheory

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S]

/-- The value of `g` at the next state minus its one-step mean at the current state. -/
def poissonIncrement (κ : Kernel S S) (g : S → ℝ) (j : ℕ) (ω : ℕ → S) : ℝ :=
  g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j)

/-- The pointwise formula for the Poisson increment. -/
theorem poissonIncrement_apply (κ : Kernel S S) (g : S → ℝ) (j : ℕ) (ω : ℕ → S) :
    κ.poissonIncrement g j ω = g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j) := (rfl)

/-- A Poisson equation decomposes each centred path sum into the sum of its Poisson increments
and an endpoint correction, including over an interval that begins after time zero. -/
theorem sum_range_sub_eq_sum_poissonIncrement_add_sub (κ : Kernel S S) {f g : S → ℝ} {m : ℝ}
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m) (B n : ℕ) (ω : ℕ → S) :
    ∑ j ∈ range n, (f (ω (B + j)) - m) =
      (∑ j ∈ range n, κ.poissonIncrement g (B + j) ω) + (g (ω B) - g (ω (B + n))) := by
  have hend : ∑ j ∈ range n, (g (ω (B + j)) - g (ω (B + (j + 1)))) =
      g (ω B) - g (ω (B + n)) := by
    simpa only [Nat.add_zero] using Finset.sum_range_sub' (fun j => g (ω (B + j))) n
  rw [← hend, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hg, poissonIncrement_apply, ← Nat.add_assoc]
  ring

variable [MeasurableSingletonClass S]

/-- The increment at time `j` is measurable with respect to the history through time `j + 1`. -/
theorem measurable_poissonIncrement (κ : Kernel S S) (g : S → ℝ) (j : ℕ) :
    Measurable[Filtration.piLE (j + 1)] (κ.poissonIncrement g j) :=
  ((measurable_of_finite g).comp (Filtration.adapted_piLE (j + 1))).sub
    ((measurable_of_finite (κ.transitionMatrix *ᵥ g)).comp ((Filtration.adapted_piLE j).mono
      (Filtration.piLE.mono j.le_succ) le_rfl))

/-- Every Poisson increment belongs to `Lᵖ` for any finite measure on the paths. -/
theorem memLp_poissonIncrement (κ : Kernel S S) (g : S → ℝ) (j : ℕ) (p : ℝ≥0∞)
    (μ : Measure (ℕ → S)) [IsFiniteMeasure μ] : MemLp (κ.poissonIncrement g j) p μ := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun pair : S × S => ‖g pair.2 -
    (κ.transitionMatrix *ᵥ g) pair.1‖
  refine MemLp.of_bound ((κ.measurable_poissonIncrement g j).mono (Filtration.piLE.le _)
    le_rfl).aestronglyMeasurable C (ae_of_all _ fun ω => ?_)
  rw [poissonIncrement_apply]
  exact hC (ω j, ω (j + 1))

/-- The Poisson increments of a constant observable vanish at every step. -/
@[simp]
theorem poissonIncrement_const (κ : Kernel S S) [IsMarkovKernel κ] (c : ℝ)
    (j : ℕ) (ω : ℕ → S) : κ.poissonIncrement (fun _ => c) j ω = 0 := by
  rw [poissonIncrement_apply, transitionMatrix_mulVec_const, sub_self]

/-- An oscillation bound for the observable is also an absolute bound for every increment. -/
theorem abs_poissonIncrement_le (κ : Kernel S S) [IsMarkovKernel κ]
    {g : S → ℝ} {c : ℝ} (hc : ∀ x y, |g x - g y| ≤ c)
    (j : ℕ) (ω : ℕ → S) : |κ.poissonIncrement g j ω| ≤ c := by
  rw [poissonIncrement_apply, abs_le]
  constructor
  · have h := transitionMatrix_mulVec_apply_le_of_forall_le (κ := κ) (v := g)
      (m := g (ω (j + 1)) + c) (fun y => by linarith [(abs_le.mp (hc (ω (j + 1)) y)).1]) (ω j)
    linarith
  · have h := le_transitionMatrix_mulVec_apply_of_forall_le (κ := κ) (v := g)
      (m := g (ω (j + 1)) - c) (fun y => by linarith [(abs_le.mp (hc (ω (j + 1)) y)).2]) (ω j)
    linarith

/-- The variance under a transition row is the one-step second moment minus the square of the
one-step mean. -/
theorem variance_eq_transitionMatrix_mulVec_sq_sub_sq (κ : Kernel S S) [IsMarkovKernel κ]
    (g : S → ℝ) (x : S) :
    Var[g; κ x] = (κ.transitionMatrix *ᵥ (g ^ 2)) x - (κ.transitionMatrix *ᵥ g) x ^ 2 := by
  have hg : MemLp g 2 (κ x) :=
    (memLp_two_iff_integrable_sq (measurable_of_finite g).aestronglyMeasurable).2
      Integrable.of_finite
  rw [variance_eq_sub hg, transitionMatrix_mulVec, transitionMatrix_mulVec]

omit [Fintype S] [MeasurableSingletonClass S] in
/-- The variance under each transition row is at most one quarter of the squared oscillation. -/
theorem variance_apply_le_sq_of_abs_sub_le (κ : Kernel S S) [IsMarkovKernel κ]
    {g : S → ℝ} {c : ℝ} (x : S)
    (hg : AEMeasurable g (κ x)) (hc : ∀ y z, |g y - g z| ≤ c) :
    Var[g; κ x] ≤ c ^ 2 / 4 := by
  have hne : (Set.range g).Nonempty := ⟨g x, Set.mem_range_self x⟩
  have hbdd : BddBelow (Set.range g) := ⟨g x - c, by
    rintro _ ⟨y, rfl⟩
    linarith [(abs_le.mp (hc x y)).2]⟩
  have h : ∀ᵐ y ∂κ x, g y ∈ Set.Icc (sInf (Set.range g)) (sInf (Set.range g) + c) :=
    ae_of_all _ fun y => ⟨csInf_le hbdd (Set.mem_range_self y), by
      have hlow : g y - c ≤ sInf (Set.range g) := le_csInf hne (by
        rintro _ ⟨z, rfl⟩
        linarith [(abs_le.mp (hc y z)).2])
      linarith⟩
  calc
    _ ≤ ((sInf (Set.range g) + c - sInf (Set.range g)) / 2) ^ 2 :=
      variance_le_sq_of_bounded h hg
    _ = _ := by ring

end ProbabilityTheory.Kernel

namespace MeasureTheory.Measure

open ProbabilityTheory

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The Poisson increments have conditional mean zero given the history before the step. -/
theorem condExp_poissonIncrement (ν : Measure S) [IsFiniteMeasure ν] (κ : Kernel S S)
    [IsMarkovKernel κ] (g : S → ℝ) (j : ℕ) :
    (markovChainLaw ν κ)[κ.poissonIncrement g j | Filtration.piLE j] =ᵐ[markovChainLaw ν κ] 0 := by
  refine (condExp_comp_eval_eval_succ_markovChainLaw ν κ j
    (F := fun x y => g y - (κ.transitionMatrix *ᵥ g) x) (measurable_of_finite _)
    ((κ.memLp_poissonIncrement g j 1 _).integrable le_rfl)).trans (ae_of_all _ fun ω => ?_)
  dsimp only
  rw [Pi.zero_apply, integral_sub Integrable.of_finite (integrable_const _), integral_const,
    probReal_univ, one_smul]
  simp only [Kernel.transitionMatrix_mulVec, sub_self]

/-- The conditional second moment of a Poisson increment is the variance of the observable
under the transition law from the current state. -/
theorem condExp_poissonIncrement_sq (ν : Measure S) [IsFiniteMeasure ν] (κ : Kernel S S)
    [IsMarkovKernel κ] (g : S → ℝ) (j : ℕ) :
    (markovChainLaw ν κ)[fun ω => κ.poissonIncrement g j ω ^ 2 | Filtration.piLE j]
      =ᵐ[markovChainLaw ν κ] fun ω => Var[g; κ (ω j)] := by
  refine (condExp_comp_eval_eval_succ_markovChainLaw ν κ j
    (F := fun x y => (g y - (κ.transitionMatrix *ᵥ g) x) ^ 2) (measurable_of_finite _)
    ((κ.memLp_poissonIncrement g j 2 _).integrable_sq)).trans (ae_of_all _ fun ω => ?_)
  simp only [variance_eq_integral (measurable_of_finite g).aemeasurable,
    Kernel.transitionMatrix_mulVec]

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The partial sums of the Poisson increments form a martingale under the history filtration. -/
theorem martingale_sum_poissonIncrement (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) [IsFiniteMeasure ν] (g : S → ℝ) :
    Martingale (fun n ω => ∑ j ∈ range n, κ.poissonIncrement g j ω)
      Filtration.piLE (markovChainLaw ν κ) :=
  TauCeti.MeasureTheory.martingale_sum_range
    (fun j => (κ.measurable_poissonIncrement g j).stronglyMeasurable)
    (fun j => (κ.memLp_poissonIncrement g j 1 _).integrable le_rfl)
    (Measure.condExp_poissonIncrement ν κ g)

/-- Doob's martingale part of the observed process consists of its initial value and the sum of
the Poisson increments. -/
theorem martingalePart_eq_add_sum_poissonIncrement (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) [IsFiniteMeasure ν] (g : S → ℝ) (n : ℕ) :
    martingalePart (fun j (ω : ℕ → S) => g (ω j)) Filtration.piLE (markovChainLaw ν κ) n
      =ᵐ[markovChainLaw ν κ] fun ω => g (ω 0) + ∑ j ∈ range n, κ.poissonIncrement g j ω := by
  let μ := markovChainLaw ν κ
  have h (j : ℕ) : μ[(fun ω => g (ω (j + 1))) - (fun ω => g (ω j)) | Filtration.piLE j]
      =ᵐ[μ] fun ω => (κ.transitionMatrix *ᵥ g) (ω j) - g (ω j) := by
    let drift : S → ℝ := fun x => (κ.transitionMatrix *ᵥ g) x - g x
    have hstep : (fun ω : ℕ → S => g (ω (j + 1))) - (fun ω => g (ω j)) =
        κ.poissonIncrement g j + (fun ω => drift (ω j)) := by
      ext ω
      simp [drift, poissonIncrement_apply]
    have hint : Integrable (fun ω => drift (ω j)) μ :=
      (Integrable.of_finite (μ := μ.map (fun ω : ℕ → S => ω j)) (f := drift)).comp_measurable
        (measurable_pi_apply j)
    rw [hstep]
    refine (condExp_add ((κ.memLp_poissonIncrement g j 1 μ).integrable le_rfl) hint _).trans ?_
    have heval : Measurable[Filtration.piLE j] (fun ω : ℕ → S => ω j) :=
      Filtration.adapted_piLE j
    have hmeas : StronglyMeasurable[Filtration.piLE j] (fun ω : ℕ → S => drift (ω j)) :=
      ((measurable_of_finite drift).comp heval).stronglyMeasurable
    rw [condExp_of_stronglyMeasurable (Filtration.piLE.le j) hmeas hint]
    filter_upwards [Measure.condExp_poissonIncrement ν κ g j] with ω hω
    simp only [Pi.add_apply, μ, hω, Pi.zero_apply, zero_add, drift]
  rw [martingalePart_eq_sum]
  filter_upwards [ae_all_iff.2 h] with ω hω
  simp only [Pi.add_apply, Finset.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.sub_apply, Pi.sub_apply, hω j, poissonIncrement_apply]
  ring

/-- A Poisson increment has mean zero. -/
theorem integral_poissonIncrement (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) [IsFiniteMeasure ν] (g : S → ℝ) (j : ℕ) :
    ∫ ω, κ.poissonIncrement g j ω ∂markovChainLaw ν κ = 0 := by
  rw [← integral_condExp (Filtration.piLE.le j)]
  exact integral_eq_zero_of_ae (Measure.condExp_poissonIncrement ν κ g j)

/-- The increment's second moment is the average transition variance under the state law at
the start of the step. -/
theorem integral_poissonIncrement_sq (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) [IsFiniteMeasure ν] (g : S → ℝ) (j : ℕ) :
    ∫ ω, κ.poissonIncrement g j ω ^ 2 ∂markovChainLaw ν κ =
      ∫ x, Var[g; κ x] ∂((κ ^ j) ∘ₘ ν) := by
  rw [← integral_condExp (Filtration.piLE.le j)]
  calc
    _ = ∫ ω, Var[g; κ (ω j)] ∂markovChainLaw ν κ :=
      integral_congr_ae (Measure.condExp_poissonIncrement_sq ν κ g j)
    _ = _ := by
      rw [← Measure.markovChainLaw_map_eval ν κ j,
        integral_map (measurable_pi_apply j).aemeasurable
          (measurable_of_finite _).aestronglyMeasurable]

/-- Distinct Poisson increments are orthogonal in `L²`. -/
theorem integral_poissonIncrement_mul_eq_zero (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) [IsFiniteMeasure ν] (g : S → ℝ) {i j : ℕ} (hij : i ≠ j) :
    ∫ ω, κ.poissonIncrement g i ω * κ.poissonIncrement g j ω ∂markovChainLaw ν κ = 0 := by
  have hlt {i j : ℕ} (h : i < j) :
      ∫ ω, κ.poissonIncrement g i ω * κ.poissonIncrement g j ω ∂markovChainLaw ν κ = 0 := by
    have hi := (κ.measurable_poissonIncrement g i).mono
      (Filtration.piLE.mono (Nat.succ_le_of_lt h)) le_rfl
    simpa only [sum_range_succ, add_sub_cancel_left] using
      (κ.martingale_sum_poissonIncrement ν g).integral_mul_sub_eq_zero
        (Nat.le_succ j) hi.aestronglyMeasurable
  rcases hij.lt_or_gt with h | h
  · exact hlt h
  · simpa only [mul_comm] using hlt h

/-- The second moment of a sum of Poisson increments after a burn-in is the sum of the expected
transition variances at the steps in the sum. -/
theorem integral_sq_sum_poissonIncrement (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) [IsFiniteMeasure ν] (g : S → ℝ) (B n : ℕ) :
    ∫ ω, (∑ j ∈ range n, κ.poissonIncrement g (B + j) ω) ^ 2 ∂markovChainLaw ν κ =
      ∑ j ∈ range n, ∫ x, Var[g; κ x] ∂((κ ^ (B + j)) ∘ₘ ν) := by
  rw [TauCeti.integral_sq_sum_of_pairwise_integral_mul_eq_zero
    (fun j _ => κ.memLp_poissonIncrement g (B + j) 2 (markovChainLaw ν κ))
    (fun i _ j _ hij => κ.integral_poissonIncrement_mul_eq_zero ν g (by omega))]
  simp only [integral_poissonIncrement_sq]

end ProbabilityTheory.Kernel
