/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import TauCeti.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.Process.MarkovChain
import TauCeti.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Measure.TotalVariation.Integral
import TauCeti.Probability.CentralLimitTheorem.Gordin
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.MarkovChain.Mixing.PathLaw
import TauCeti.Probability.MarkovChain.PoissonEquation.Mixing
import TauCeti.Probability.Martingale.Difference.Series
import TauCeti.Probability.Moments.Variance

/-!
# Bias and mean-square error of ergodic averages after a burn-in

Let `κ` be a Markov kernel on a finite state space `S` with transition matrix `P`, started from any
initial probability `ν`, and let `f : S → ℝ`. After a burn-in of `B` steps, the centred sum
`Σ_{j < n} (f (X (B + j)) - m)` is controlled by a solution `g` of the Poisson equation
`g - P g = f - m` with `|g x - g y| ≤ c`. It is the sum of the martingale differences
`g (X (B + j + 1)) - (P g) (X (B + j))` and the boundary term `g (X B) - g (X (B + n))`.

* The martingale differences have mean `0`, so the mean of the sum is that of the boundary term. It
  is at most `2 c d(B)` in absolute value, where `d(t)` is the worst-case distance
  `Kernel.tvToStationary κ π t` of the chain to a probability measure `π`.
* The martingale differences are orthogonal, and the conditional variance of the `j`-th one is the
  variance of `g` under the row `κ (X (B + j))`. Replacing the law of `X (B + j)` by `π` costs at
  most `(c / 2) ^ 2 d(B + j)`. The boundary term is bounded by `c`, so by Minkowski's inequality the
  second moment of the sum is at most
  `(√(n ∫ Var[g; κ x] dπ + (c / 2) ^ 2 Σ_{j < n} d(B + j)) + c) ^ 2`.

Neither bound needs `π` to be stationary. If it is, and the mixing time satisfies `t_mix(1/4) ≤ T`,
then `∫ Var[g; κ x] dπ` is the asymptotic variance `σ²(f)` and `Σ_{t ≥ B} d(t) ≤ 2 T / 2 ^ (B / T)`,
which gives the bound `(√(n σ²(f) + T c ^ 2 / (2 · 2 ^ (B / T))) + c) ^ 2` with leading term
`n σ²(f)`. Irreducibility, aperiodicity and reversibility are not assumed. By
`ProbabilityTheory.Kernel.fundamentalMatrix_of_mixingTime_le`, the function `g = Z f` is a solution
with `c = 2 T c'` when `f` has oscillation at most `c'`.

## Main results

* `ProbabilityTheory.Kernel.integral_sq_sum_sub_transitionMatrix_mulVec_markovChainLaw`: the second
  moment of the sum of the martingale differences is `Σ_{j < n} E Var[g; κ (X (B + j))]`.
* `ProbabilityTheory.Kernel.abs_integral_sum_sub_le_of_poisson`: the bias is at most `2 c d(B)`.
* `ProbabilityTheory.Kernel.integral_sum_sub_sq_le_of_poisson`: the bound on the second moment
  through the distances `d(B + j)`.
* `ProbabilityTheory.Kernel.Invariant.integral_sum_sub_sq_le`: the bound on the mean-square error
  through the asymptotic variance and a bound `T` on the mixing time.

## References

* D. Rudolf, *Explicit error bounds for Markov chain Monte Carlo*, arXiv:1108.3201, Theorem 2.20,
  (2.13) and (2.14), for reversible chains, with the burn-in measured by the density of the initial
  law. The bounds here hold without reversibility and have the leading term `n σ²(f)`.
* M. I. Gordin, The central limit theorem for stationary processes, *Soviet Mathematics Doklady*
  10 (1969), 1174–1176, for the decomposition into martingale differences.
-/

public section

open Finset MeasureTheory TauCeti.Probability
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]

section PathLaw

variable (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S)

omit [Fintype S] in
/-- Every function of two coordinates is square integrable. -/
private theorem memLp_comp_eval_eval [Finite S] [IsFiniteMeasure ν] (F : S → S → ℝ) (i j : ℕ) :
    MemLp (fun ω : ℕ → S ↦ F (ω i) (ω j)) 2 (markovChainLaw ν κ) :=
  MemLp.comp_of_map (f := fun ω : ℕ → S ↦ (ω i, ω j)) (g := Function.uncurry F) .of_discrete
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j)).aemeasurable

/-- **The second moment of the sum of the martingale differences of a chain.** For every
function `g`, the differences `g (X (t + 1)) - (P g) (X t)` are orthogonal, and the second moment of
the sum of those at the times `B, …, B + n - 1` is the sum of the means of `Var[g; κ x]` under the
laws of the states at these times. -/
theorem integral_sq_sum_sub_transitionMatrix_mulVec_markovChainLaw [IsFiniteMeasure ν]
    (g : S → ℝ) (B n : ℕ) :
    ∫ ω, (∑ j ∈ range n, (g (ω (B + (j + 1))) - (κ.transitionMatrix *ᵥ g) (ω (B + j)))) ^ 2
        ∂markovChainLaw ν κ =
      ∑ j ∈ range n, ∫ x, Var[g; κ x] ∂((κ ^ (B + j) : Kernel S S) ∘ₘ ν) := by
  -- Shift the path by `B`, so that the sum starts at time `0`.
  set M : (ℕ → S) → ℝ := fun ω ↦
    ∑ j ∈ range n, (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j))
  have hg (h : S → ℝ) (j : ℕ) : Measurable fun ω : ℕ → S ↦ h (ω j) :=
    (measurable_of_finite h).comp (measurable_pi_apply j)
  have hM : Measurable M := Finset.measurable_sum _ fun j _ ↦ (hg _ _).sub (hg _ _)
  set ν' := (κ ^ B : Kernel S S) ∘ₘ ν
  have hshift : ∫ ω, (∑ j ∈ range n,
      (g (ω (B + (j + 1))) - (κ.transitionMatrix *ᵥ g) (ω (B + j)))) ^ 2 ∂markovChainLaw ν κ =
      ∫ ω, M ω ^ 2 ∂markovChainLaw ν' κ := by
    rw [← Measure.markovChainLaw_map_shift_iterate ν κ B,
      integral_map (measurable_shift_iterate B).aemeasurable (hM.pow_const 2).aestronglyMeasurable]
    simp only [M, shift_iterate_apply, add_comm]
  rw [hshift, TauCeti.MeasureTheory.integral_sq_sum_range_of_condExp_eq_zero
    (ℱ := Filtration.piLE)
    (Y := fun j ω ↦ g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j)) (fun j ↦ ?_)
    (fun j ↦ memLp_comp_eval_eval κ ν' (fun x y ↦ g y - (κ.transitionMatrix *ᵥ g) x) j (j + 1))
    (Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw κ ν' g)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← integral_condExp (Filtration.piLE.le j),
      integral_congr_ae (Measure.condExp_sub_transitionMatrix_mulVec_sq_markovChainLaw κ ν' g j),
      ← integral_map (φ := fun ω : ℕ → S ↦ ω j) (f := fun x ↦ Var[g; κ x])
        (measurable_pi_apply j).aemeasurable (measurable_of_finite _).aestronglyMeasurable,
      Measure.markovChainLaw_map_eval, Measure.comp_assoc, ← Kernel.pow_add, add_comm j B]
  · exact (((measurable_of_finite g).comp (Filtration.adapted_piLE (j + 1))).sub
      ((measurable_of_finite (κ.transitionMatrix *ᵥ g)).comp ((Filtration.adapted_piLE j).mono
        (Filtration.piLE.mono j.le_succ) le_rfl))).stronglyMeasurable

end PathLaw

variable {κ : Kernel S S} [IsMarkovKernel κ] {π ν : Measure S} [IsProbabilityMeasure π]
  [IsProbabilityMeasure ν] {f g : S → ℝ} {c m : ℝ}

/-- **The bias after a burn-in.** If `g` solves the Poisson equation `g - P g = f - m` and has
oscillation at most `c`, then for every initial probability `ν` and every probability `π` the mean
of `Σ_{j < n} (f (X (B + j)) - m)` is at most `2 c d(B)` in absolute value, where `d(B)` is the
worst-case distance of the chain to `π` at time `B`. -/
theorem abs_integral_sum_sub_le_of_poisson
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m) (hc : ∀ x y, |g x - g y| ≤ c)
    (B n : ℕ) :
    |∫ ω, ∑ j ∈ range n, (f (ω (B + j)) - m) ∂markovChainLaw ν κ| ≤
      2 * c * κ.tvToStationary π B := by
  have hc0 : 0 ≤ c := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
    exact (abs_nonneg _).trans (hc x x)
  have hint (h : S → ℝ) (t : ℕ) : Integrable (fun ω ↦ h (ω t)) (markovChainLaw ν κ) :=
    (memLp_comp_eval_eval κ ν (fun x _ ↦ h x) t t).integrable one_le_two
  have hinc (j : ℕ) : ∫ ω, (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j))
      ∂markovChainLaw ν κ = 0 := by
    rw [← integral_condExp (Filtration.piLE.le j), integral_congr_ae
      (Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw κ ν g j)]
    simp
  have hmean : ∫ ω, ∑ j ∈ range n, (f (ω (B + j)) - m) ∂markovChainLaw ν κ =
      ∫ ω, g (ω B) ∂markovChainLaw ν κ - ∫ ω, g (ω (B + n)) ∂markovChainLaw ν κ := by
    simp only [fun ω : ℕ → S ↦ κ.sum_range_sub_eq_of_poisson hg (fun j ↦ ω (B + j)) n]
    refine (integral_add (integrable_finsetSum _ fun j _ ↦ (hint g _).sub (hint _ _))
      ((hint g _).sub (hint g _))).trans ?_
    refine (congrArg₂ (· + ·) ((integral_finsetSum _ fun j _ ↦ (hint g _).sub (hint _ _)).trans
      (Finset.sum_eq_zero fun j _ ↦ hinc (B + j))) (integral_sub (hint g _) (hint g _))).trans ?_
    rw [zero_add, add_zero]
  have hB := abs_integral_comp_eval_markovChainLaw_sub_integral_le (κ := κ) (π := π) (ν := ν)
    (measurable_of_finite g) hc B
  have hn := (abs_integral_comp_eval_markovChainLaw_sub_integral_le (κ := κ) (π := π) (ν := ν)
    (measurable_of_finite g) hc (B + n)).trans
      (mul_le_mul_of_nonneg_left (tvToStationary_antitone (B.le_add_right n)) hc0)
  rw [hmean, abs_le]
  rw [abs_le] at hB hn
  constructor <;> linarith

/-- **The second moment after a burn-in.** If `g` solves the Poisson equation `g - P g = f - m`
and has oscillation at most `c`, then for every initial probability `ν` and every probability `π`
the second moment of `Σ_{j < n} (f (X (B + j)) - m)` is at most
`(√(n ∫ Var[g; κ x] dπ + (c / 2) ^ 2 Σ_{j < n} d(B + j)) + c) ^ 2`. -/
theorem integral_sum_sub_sq_le_of_poisson
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m) (hc : ∀ x y, |g x - g y| ≤ c)
    (B n : ℕ) :
    ∫ ω, (∑ j ∈ range n, (f (ω (B + j)) - m)) ^ 2 ∂markovChainLaw ν κ ≤
      (√(n * ∫ x, Var[g; κ x] ∂π + (c / 2) ^ 2 * ∑ j ∈ range n, κ.tvToStationary π (B + j)) + c)
        ^ 2 := by
  set μ := markovChainLaw ν κ
  set A := n * ∫ x, Var[g; κ x] ∂π + (c / 2) ^ 2 * ∑ j ∈ range n, κ.tvToStationary π (B + j)
  set M : (ℕ → S) → ℝ := fun ω ↦
    ∑ j ∈ range n, (g (ω (B + (j + 1))) - (κ.transitionMatrix *ᵥ g) (ω (B + j)))
  have hc0 : 0 ≤ c := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
    exact (abs_nonneg _).trans (hc x x)
  have hM : MemLp M 2 μ := memLp_finsetSum _ fun j _ ↦
    memLp_comp_eval_eval κ ν (fun x y ↦ g y - (κ.transitionMatrix *ᵥ g) x) _ _
  have hMA : ∫ ω, M ω ^ 2 ∂μ ≤ A := by
    have hA : A = ∑ j ∈ range n,
        (∫ x, Var[g; κ x] ∂π + (c / 2) ^ 2 * κ.tvToStationary π (B + j)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, card_range, nsmul_eq_mul, ← Finset.mul_sum]
    rw [integral_sq_sum_sub_transitionMatrix_mulVec_markovChainLaw, hA]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hV (x : S) : Var[g; κ x] ≤ (c / 2) ^ 2 :=
      TauCeti.variance_le_sq_of_abs_sub_le (measurable_of_finite g).aemeasurable hc
    have h := (abs_integral_sub_integral_le_mul_tvDist_div_two_of_abs_sub_le
      (μ := (κ ^ (B + j) : Kernel S S) ∘ₘ ν) (ν := π) (by simp)
      (measurable_of_finite _).aestronglyMeasurable (measurable_of_finite _).aestronglyMeasurable
      fun x y ↦ abs_sub_le_of_nonneg_of_le (variance_nonneg g (κ x)) (hV x) (variance_nonneg _ _)
        (hV y)).trans
      (mul_le_mul_of_nonneg_left (κ.tvDist_pow_comp_div_two_le_tvToStationary ν) (sq_nonneg _))
    linarith [(abs_le.1 h).2]
  -- The boundary term `R` is bounded by `c`, so Minkowski's inequality adds `c` to the `L²` norm.
  set R : (ℕ → S) → ℝ := fun ω ↦ g (ω B) - g (ω (B + n))
  have hR : MemLp R 2 μ := memLp_comp_eval_eval κ ν (fun x y ↦ g x - g y) _ _
  have hRc : ∫ ω, R ω ^ 2 ∂μ ≤ c ^ 2 := by
    refine (integral_mono hR.integrable_sq (integrable_const (c ^ 2)) fun ω ↦
      sq_le_sq' (abs_le.1 (hc _ _)).1 (abs_le.1 (hc _ _)).2).trans_eq (by simp)
  have hS (ω : ℕ → S) : ∑ j ∈ range n, (f (ω (B + j)) - m) = (M + R) ω :=
    κ.sum_range_sub_eq_of_poisson hg (fun j ↦ ω (B + j)) n
  have hmink := hM.sqrt_integral_norm_add_sq_le hR
  simp only [Real.norm_eq_abs, sq_abs] at hmink
  simp only [hS]
  refine (Real.sqrt_le_left (by positivity)).1 (hmink.trans ?_)
  gcongr
  exact (Real.sqrt_le_sqrt hRc).trans_eq (Real.sqrt_sq hc0)

variable [DecidableEq S]

/-- **The mean-square error after a burn-in.** Let `π` be a stationary probability with
`t_mix(1/4) ≤ T`, and let `g` solve the Poisson equation `g - P g = f - E_π f` and have oscillation
at most `c`. Then, for every initial probability `ν`, the second moment of
`Σ_{j < n} (f (X (B + j)) - E_π f)` is at most
`(√(n σ²(f) + T c ^ 2 / (2 · 2 ^ (B / T))) + c) ^ 2`, with natural division in the exponent. -/
theorem Invariant.integral_sum_sub_sq_le (hπ : κ.Invariant π) {T : ℕ}
    (hT : κ.mixingTime π (1 / 4) ≤ T) (ν : Measure S) [IsProbabilityMeasure ν]
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - ∫ y, f y ∂π)
    (hc : ∀ x y, |g x - g y| ≤ c) (B n : ℕ) :
    ∫ ω, (∑ j ∈ range n, (f (ω (B + j)) - ∫ y, f y ∂π)) ^ 2 ∂markovChainLaw ν κ ≤
      (√(n * κ.asymptoticVariance π f + T * c ^ 2 / (2 * 2 ^ (B / T))) + c) ^ 2 := by
  have hc0 : 0 ≤ c := by
    obtain ⟨x⟩ := nonempty_of_isProbabilityMeasure π
    exact (abs_nonneg _).trans (hc x x)
  have hA := (hasSum_transitionMatrix_pow_sub_stationaryMatrix hπ hT).1
  have hsum : ∑ j ∈ range n, κ.tvToStationary π (B + j) ≤ 2 * T / 2 ^ (B / T) :=
    (((summable_tvToStationary hπ hT).comp_injective (add_right_injective B)).sum_le_tsum _
      fun _ _ ↦ tvToStationary_nonneg).trans (tsum_tvToStationary_add_le hπ hT B)
  refine (integral_sum_sub_sq_le_of_poisson (π := π) hg hc B n).trans ?_
  rw [asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq hπ hA (g := g) (funext hg),
    ← hπ.integral_variance_eq_sum_measureReal_mul_sub_sq]
  gcongr
  calc (c / 2) ^ 2 * ∑ j ∈ range n, κ.tvToStationary π (B + j)
      ≤ (c / 2) ^ 2 * (2 * T / 2 ^ (B / T)) := by gcongr
    _ = T * c ^ 2 / (2 * 2 ^ (B / T)) := by field_simp

end ProbabilityTheory.Kernel
