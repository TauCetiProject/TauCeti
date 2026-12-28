/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.AsymptoticVariance
public import TauCeti.Probability.Process.Markov.Chain
import TauCeti.Probability.CentralLimitTheorem.Gordin.Basic
import TauCeti.Probability.Martingale.Difference.Series
import TauCeti.Probability.Moments.Covariance.Sum

/-!
# The variance of the sums along a finite Markov chain

Let `κ` be a Markov kernel on a finite state space with transition matrix `P`, stationary
probability `π` and stationary matrix `Π`, and suppose that `1 - P + Π` is invertible, as it is for
every irreducible chain. Let `f` be a real function of the state and
`S_n = f (X 0) + ⋯ + f (X (n - 1))` the sum along the chain. From every initial
probability `ν`, and whether or not the chain is periodic, `Var(S_n) / n` tends to the asymptotic
variance `σ²(f)`. This is what makes `σ²(f)` the variance that governs the error of a Markov
chain Monte Carlo average. The error is explicit in `n`: `|Var(S_n) - n σ²(f)| ≤ C (1 + √n)`, with
`C` independent of `n` and of `ν`.

## Implementation notes

Let `g = Z f` solve the Poisson equation `g - P g = f - E_π f`. The centred sum is
`S_n - n E_π f = M_n + (g (X 0) - g (X n))`, where `M_n` is the sum of Gordin's martingale
differences `g (X (j + 1)) - (P g) (X j)`. These are orthogonal, and the second moment of the
`j`-th one is the mean of `h (X j)`, where `h x = Var[g; κ x]` is the variance of `g` under the row
`κ x`, so that `Var(M_n) = E[∑_{j < n} h (X j)]`. The `π`-mean of `h` is `σ²(f)`.

The Poisson equation is used a second time, for `h`: with `u = Z h`, the sum
`∑_{j < n} (h (X j) - σ²(f))` is a sum of martingale differences plus `u (X 0) - u (X n)`, so
`|Var(M_n) - n σ²(f)|` is bounded. No convergence of the averaged laws of the chain is needed. The
boundary term `g (X 0) - g (X n)` is bounded, and its covariance with `M_n` is of order `√n`.

## Main results

* `ProbabilityTheory.Kernel.Invariant.exists_abs_integral_sum_sub_le`: the mean of
  `∑_{j < n} h (X j)` is within a constant of `n E_π h`, uniformly over the initial probabilities.
* `ProbabilityTheory.Kernel.Invariant.exists_abs_variance_sum_sub_le`:
  `|Var(S_n) - n σ²(f)| ≤ C (1 + √n)`, uniformly over the initial probabilities.
* `ProbabilityTheory.Kernel.Invariant.tendsto_variance_sum_div_of_isUnit`: `Var(S_n) / n → σ²(f)`
  from every initial probability.
* `ProbabilityTheory.Kernel.Invariant.tendsto_variance_sum_div`: the same for an irreducible chain.

## References

* D. Aldous and J. A. Fill, *Reversible Markov chains and random walks on graphs*, Chapter 2,
  Section 2.3, (2.11) and (2.12), for the stationary chain, and Chapter 4, Section 4.4.1,
  Proposition 4.29, for the stationary reversible chain with an error bound.
* M. I. Gordin, The central limit theorem for stationary processes, *Soviet Mathematics Doklady*
  10 (1969), 1174–1176, for the martingale decomposition.
-/

public section

open MeasureTheory Filter Finset TauCeti.Probability
open scoped Matrix Topology

namespace ProbabilityTheory.Kernel

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {κ : Kernel S S} [IsMarkovKernel κ]

omit [Fintype S] in
/-- A function of two coordinates of the path is square-integrable. -/
private theorem memLp_comp_pair [Finite S] (ν : Measure S) [IsFiniteMeasure ν] (F : S × S → ℝ)
    (i j : ℕ) :
    MemLp (fun ω : ℕ → S ↦ F (ω i, ω j)) 2 (markovChainLaw ν κ) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : S × S ↦ |F p|
  exact .of_bound ((measurable_of_finite F).comp (by fun_prop)).aestronglyMeasurable C
    (ae_of_all _ fun ω ↦ hC _)

/-- Gordin's martingale differences have mean zero. -/
private theorem integral_poisson_increment (ν : Measure S) [IsFiniteMeasure ν] (g : S → ℝ)
    (j : ℕ) :
    ∫ ω, (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j)) ∂markovChainLaw ν κ = 0 := by
  rw [← integral_condExp (Filtration.piLE.le j), integral_congr_ae
    (Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw κ ν g j)]
  simp

/-- The second moment of a sum of Gordin's martingale differences is the mean of the summed
variances of `g` under the rows of the chain. -/
private theorem integral_sq_sum_poisson_increment (ν : Measure S) [IsFiniteMeasure ν]
    (g : S → ℝ) (n : ℕ) :
    ∫ ω, (∑ j ∈ range n, (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j))) ^ 2
        ∂markovChainLaw ν κ =
      ∫ ω, ∑ j ∈ range n, Var[g; κ (ω j)] ∂markovChainLaw ν κ := by
  have hm (j : ℕ) : StronglyMeasurable[Filtration.piLE (j + 1)]
      fun ω : ℕ → S ↦ g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j) :=
    (((measurable_of_finite g).comp (Filtration.adapted_piLE (j + 1))).sub
      ((measurable_of_finite (κ.transitionMatrix *ᵥ g)).comp ((Filtration.adapted_piLE j).mono
        (Filtration.piLE.mono j.le_succ) le_rfl))).stronglyMeasurable
  rw [TauCeti.MeasureTheory.integral_sq_sum_range_of_condExp_eq_zero hm
    (fun j ↦ memLp_comp_pair ν (fun p ↦ g p.2 - (κ.transitionMatrix *ᵥ g) p.1) j (j + 1))
    (Measure.condExp_sub_transitionMatrix_mulVec_markovChainLaw κ ν g) n,
    integral_finsetSum _ fun j _ ↦
      (memLp_comp_pair ν (fun p ↦ Var[g; κ p.1]) j j).integrable one_le_two]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← integral_condExp (Filtration.piLE.le j), integral_congr_ae
    (Measure.condExp_sub_transitionMatrix_mulVec_sq_markovChainLaw κ ν g j)]

/-- If `g - P g = f - m`, the sum of `f` along the chain has the variance of the sum of Gordin's
martingale differences plus the boundary term. -/
private theorem variance_sum_eq_of_poisson (ν : Measure S) [IsProbabilityMeasure ν] {f g : S → ℝ}
    {m : ℝ} (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m) (n : ℕ) :
    Var[fun ω : ℕ → S ↦ ∑ k ∈ range n, f (ω k); markovChainLaw ν κ] =
      Var[(fun ω : ℕ → S ↦ ∑ j ∈ range n, (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j))) +
        fun ω ↦ g (ω 0) - g (ω n); markovChainLaw ν κ] := by
  rw [← variance_sub_const (memLp_finsetSum _ fun k _ ↦
    memLp_comp_pair ν (fun p ↦ f p.1) k k).aestronglyMeasurable (n * m)]
  congr 1
  ext ω
  rw [Pi.add_apply, ← κ.sum_range_sub_eq_of_poisson hg]
  simp [sum_sub_distrib]

variable [DecidableEq S] {π : Measure S} [IsProbabilityMeasure π]

/-- If `π` is a stationary probability and `1 - P + Π` is invertible, the mean of
`∑_{j < n} h (X j)` differs from `n E_π h` by a bounded amount, uniformly over the initial
probabilities. -/
theorem Invariant.exists_abs_integral_sum_sub_le (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (h : S → ℝ) :
    ∃ C, ∀ (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ),
      |∫ ω, ∑ j ∈ range n, h (ω j) ∂markovChainLaw ν κ - n * ∫ x, h x ∂π| ≤ C := by
  have hu := fundamentalMatrix_mulVec_sub_transitionMatrix_mulVec hπ hA h
  set u := κ.fundamentalMatrix π *ᵥ h
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : S × S ↦ |u p.1 - u p.2|
  refine ⟨C, fun ν _ n ↦ ?_⟩
  have hi (F : S × S → ℝ) (i j : ℕ) :
      Integrable (fun ω : ℕ → S ↦ F (ω i, ω j)) (markovChainLaw ν κ) :=
    (memLp_comp_pair ν F i j).integrable one_le_two
  have hsum : ∫ ω, ∑ j ∈ range n, h (ω j) ∂markovChainLaw ν κ - n * ∫ x, h x ∂π =
      ∫ ω, (u (ω 0) - u (ω n)) ∂markovChainLaw ν κ := by
    have h1 : ∫ ω, ∑ j ∈ range n, (h (ω j) - ∫ x, h x ∂π) ∂markovChainLaw ν κ =
        ∫ ω, (u (ω 0) - u (ω n)) ∂markovChainLaw ν κ := by
      simp_rw [κ.sum_range_sub_eq_of_poisson fun x ↦ congrFun hu x]
      rw [integral_add (integrable_finsetSum _ fun j _ ↦
          hi (fun p ↦ u p.2 - (κ.transitionMatrix *ᵥ u) p.1) j (j + 1))
        (hi (fun p ↦ u p.1 - u p.2) 0 n), integral_finsetSum _ fun j _ ↦
          hi (fun p ↦ u p.2 - (κ.transitionMatrix *ᵥ u) p.1) j (j + 1)]
      simp only [integral_poisson_increment, sum_const_zero, zero_add]
    rw [← h1]
    simp only [sum_sub_distrib]
    rw [integral_sub (integrable_finsetSum _ fun j _ ↦ hi (fun p ↦ h p.1) j j)
      (integrable_const _)]
    simp
  rw [hsum]
  have hb := norm_integral_le_of_norm_le_const (μ := markovChainLaw ν κ) (C := C)
    (f := fun ω : ℕ → S ↦ u (ω 0) - u (ω n)) (ae_of_all _ fun ω ↦ hC (ω 0, ω n))
  simpa using hb

/-- The variance of a sum of `n` of Gordin's martingale differences is within a constant of
`n E_π Var[g; κ x]`, uniformly over the initial probabilities. -/
private theorem Invariant.exists_abs_variance_sum_poisson_increment_sub_le (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (g : S → ℝ) :
    ∃ C, ∀ (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ),
      |Var[fun ω : ℕ → S ↦ ∑ j ∈ range n, (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j));
        markovChainLaw ν κ] - n * ∫ x, Var[g; κ x] ∂π| ≤ C := by
  obtain ⟨C, hC⟩ := hπ.exists_abs_integral_sum_sub_le hA fun x ↦ Var[g; κ x]
  refine ⟨C, fun ν _ n ↦ ?_⟩
  have hM (j : ℕ) := memLp_comp_pair (κ := κ) ν
    (fun p ↦ g p.2 - (κ.transitionMatrix *ᵥ g) p.1) j (j + 1)
  have h0 : ∫ ω, ∑ j ∈ range n, (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j))
      ∂markovChainLaw ν κ = 0 := by
    rw [integral_finsetSum _ fun j _ ↦ (hM j).integrable one_le_two]
    exact sum_eq_zero fun j _ ↦ integral_poisson_increment ν g j
  rw [variance_of_integral_eq_zero (memLp_finsetSum _ fun j _ ↦ hM j).aemeasurable h0,
    integral_sq_sum_poisson_increment]
  exact hC ν n

/-- **The variance of the sums along a finite Markov chain, with an error bound.** If `π` is a
stationary probability and `1 - P + Π` is invertible, there is a constant `C` such that from every
initial probability the variance of `S_n = ∑_{k < n} f (X k)` differs from `n σ²(f)` by at most
`C (1 + √n)`. The chain may be periodic and may have transient states. -/
theorem Invariant.exists_abs_variance_sum_sub_le (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (f : S → ℝ) :
    ∃ C, ∀ (ν : Measure S) [IsProbabilityMeasure ν] (n : ℕ),
      |Var[fun ω : ℕ → S ↦ ∑ k ∈ range n, f (ω k); markovChainLaw ν κ] -
        n * κ.asymptoticVariance π f| ≤ C * (1 + √n) := by
  have hg := fundamentalMatrix_mulVec_sub_transitionMatrix_mulVec hπ hA f
  set g := κ.fundamentalMatrix π *ᵥ f
  set σ := κ.asymptoticVariance π f with hσ
  have hσh : ∫ x, Var[g; κ x] ∂π = σ := by
    rw [hπ.integral_variance_eq_sum_measureReal_mul_sub_sq, hσ,
      asymptoticVariance_eq_of_sub_transitionMatrix_mulVec_eq hπ hA hg]
  have hσ0 : 0 ≤ σ := asymptoticVariance_nonneg hπ hA f
  obtain ⟨C, hC⟩ := hπ.exists_abs_variance_sum_poisson_increment_sub_le hA g
  obtain ⟨B, hB⟩ := Finite.exists_le fun p : S × S ↦ |g p.1 - g p.2|
  refine ⟨2 * C + σ + 2 * B ^ 2, fun ν _ n ↦ ?_⟩
  set μ := markovChainLaw ν κ
  -- `M` is the martingale part of the centred sum and `R` its boundary term.
  set M : (ℕ → S) → ℝ := fun ω ↦
    ∑ j ∈ range n, (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j))
  set R : (ℕ → S) → ℝ := fun ω ↦ g (ω 0) - g (ω n)
  have hM2 : MemLp M 2 μ := memLp_finsetSum _ fun j _ ↦
    memLp_comp_pair ν (fun p ↦ g p.2 - (κ.transitionMatrix *ᵥ g) p.1) j (j + 1)
  have hR2 : MemLp R 2 μ := memLp_comp_pair ν (fun p ↦ g p.1 - g p.2) 0 n
  have hS : Var[fun ω : ℕ → S ↦ ∑ k ∈ range n, f (ω k); μ] = Var[M + R; μ] :=
    variance_sum_eq_of_poisson ν (fun x ↦ congrFun hg x) n
  -- `Var(M)` is within `C` of `n σ²`.
  have hVM : |Var[M; μ] - n * σ| ≤ C := hσh ▸ hC ν n
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hVM
  -- `Var(R)` is bounded.
  have hVR : Var[R; μ] ≤ B ^ 2 := by
    have h1 := variance_le_sq_of_bounded (μ := μ) (X := R) (a := -B) (b := B)
      (ae_of_all _ fun ω ↦ abs_le.1 (hB (ω 0, ω n))) hR2.aemeasurable
    simpa using h1
  have hVR0 := variance_nonneg R μ
  rcases n.eq_zero_or_pos with rfl | hn
  · have h0 : 0 ≤ 2 * C + σ + 2 * B ^ 2 := by positivity
    simpa [variance_eq_integral aemeasurable_const] using h0
  -- The covariance is of order `√n`, by the inequality `2 |cov(M, R)| ≤ Var(M) / √n + √n Var(R)`.
  set r := √(n : ℝ)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by exact_mod_cast hn)
  have hrr : r * r = n := Real.mul_self_sqrt n.cast_nonneg
  have hcov := TauCeti.two_mul_abs_covariance_le hM2 hR2 (one_pos.trans_le hr1)
  have hMr : Var[M; μ] / r ≤ σ * r + C := by
    rw [div_le_iff₀ (one_pos.trans_le hr1)]
    nlinarith [(abs_le.1 hVM).2]
  rw [hS, variance_add hM2 hR2]
  have h2 := abs_le.1 hVM
  have h3 := abs_le.1 (le_refl |cov[M, R; μ]|)
  have h4 : r * Var[R; μ] ≤ r * B ^ 2 := by gcongr
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hC0 (zero_le_one.trans hr1), sq_nonneg B,
    mul_nonneg (sq_nonneg B) (zero_le_one.trans hr1)]

/-- **The variance of the sums along a finite Markov chain.** If `π` is a stationary probability
and `1 - P + Π` is invertible, then from every initial probability `ν` the variance of
`S_n = ∑_{k < n} f (X k)` divided by `n` tends to the asymptotic variance `σ²(f)`. The chain may be
periodic and may have transient states. -/
theorem Invariant.tendsto_variance_sum_div_of_isUnit (hπ : κ.Invariant π)
    (hA : IsUnit (1 - κ.transitionMatrix + π.stationaryMatrix)) (ν : Measure S)
    [IsProbabilityMeasure ν] (f : S → ℝ) :
    Tendsto (fun n : ℕ ↦ Var[fun ω : ℕ → S ↦ ∑ k ∈ range n, f (ω k); markovChainLaw ν κ] / n)
      atTop (𝓝 (κ.asymptoticVariance π f)) := by
  obtain ⟨C, hC⟩ := hπ.exists_abs_variance_sum_sub_le hA f
  have hlim : Tendsto (fun n : ℕ ↦ C * ((n : ℝ)⁻¹ + (√(n : ℝ))⁻¹)) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).add (tendsto_inv_atTop_zero.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))).const_mul C
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [Real.norm_eq_abs, div_sub' hn0.ne', abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
  refine (hC ν n).trans_eq ?_
  have hs : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
  rw [mul_assoc, add_mul, inv_mul_cancel₀ hn0.ne']
  nth_rw 3 [← Real.mul_self_sqrt hn0.le]
  rw [inv_mul_cancel_left₀ hs]

/-- **The variance of the sums along an irreducible finite Markov chain.** From every initial
probability `ν`, the variance of `S_n = ∑_{k < n} f (X k)` divided by `n` tends to the asymptotic
variance `σ²(f)`. The chain may be periodic. -/
theorem Invariant.tendsto_variance_sum_div [IsIrreducible Measure.count κ] (hπ : κ.Invariant π)
    (ν : Measure S) [IsProbabilityMeasure ν] (f : S → ℝ) :
    Tendsto (fun n : ℕ ↦ Var[fun ω : ℕ → S ↦ ∑ k ∈ range n, f (ω k); markovChainLaw ν κ] / n)
      atTop (𝓝 (κ.asymptoticVariance π f)) :=
  hπ.tendsto_variance_sum_div_of_isUnit (isUnit_one_sub_transitionMatrix_add_stationaryMatrix π) ν f

end ProbabilityTheory.Kernel
