/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.Hoeffding
public import TauCeti.Probability.MarkovChain.PoissonEquation.Mixing

/-!
# Sample sizes for Hoeffding bounds for finite Markov chains

A uniformly bounded oscillation of a Poisson solution gives an explicit sample size
and a fixed-sample bound on the probability of a large error of the empirical mean.
A mixing-time bound supplies such an oscillation estimate for the fundamental matrix
solution. The estimates apply from every initial law and after every burn-in.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real
open TauCeti.Probability
open scoped Matrix

namespace ProbabilityTheory.Kernel

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- A Poisson solution of oscillation at most `c` gives a two-sided Hoeffding bound for
an empirical mean after any burn-in, provided `c ≤ n * η`. At `n = 0` the bound is `2`. -/
theorem measureReal_le_abs_mean_sub_le [Fintype S]
    (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S) [IsProbabilityMeasure ν]
    (f g : S → ℝ) (m : ℝ)
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m)
    {c η : ℝ} (hosc : ∀ x y, |g x - g y| ≤ c) (B n : ℕ)
    (ht : c ≤ (n : ℝ) * η) :
    (markovChainLaw ν κ).real
      {ω | η ≤ |(∑ j ∈ range n, f (ω (B + j))) / (n : ℝ) - m|} ≤
      2 * exp (-2 * ((n : ℝ) * η - c) ^ 2 / ((n : ℝ) * c ^ 2)) := by
  by_cases hn : n = 0
  · calc
      _ ≤ 1 := measureReal_le_one
      _ ≤ _ := by norm_num [hn]
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hset : {ω : ℕ → S | η ≤ |(∑ j ∈ range n, f (ω (B + j))) / (n : ℝ) - m|} ⊆
      {ω | (n : ℝ) * η ≤ |∑ j ∈ range n, (f (ω (B + j)) - m)|} := by
    intro ω hw
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul]
    have hr : (∑ j ∈ range n, f (ω (B + j))) - (n : ℝ) * m =
        (n : ℝ) * ((∑ j ∈ range n, f (ω (B + j))) / (n : ℝ) - m) := by
      field_simp
    rw [hr, abs_mul, abs_of_pos hn']
    exact mul_le_mul_of_nonneg_left hw hn'.le
  exact (measureReal_mono hset).trans
    (TauCeti.Probability.measureReal_le_abs_sum_sub_le κ ν f g m hg hosc B n ht)

/-- An oscillation bound `c > 0` for a Poisson solution gives a sufficient sample size
for error tolerance `η` and failure probability `δ`, from any initial law. -/
theorem measureReal_le_abs_mean_sub_le_of_sample_size [Fintype S]
    (κ : Kernel S S) [IsMarkovKernel κ] (ν : Measure S) [IsProbabilityMeasure ν]
    (f g : S → ℝ) (m : ℝ)
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m)
    {c η δ : ℝ} (hc : 0 < c) (hη : 0 < η) (hδ : 0 < δ)
    (hosc : ∀ x y, |g x - g y| ≤ c) (B n : ℕ)
    (hsize₁ : 2 * c / η ≤ (n : ℝ))
    (hsize₂ : 2 * c ^ 2 * log (2 / δ) / η ^ 2 ≤ (n : ℝ)) :
    (markovChainLaw ν κ).real
      {ω | η ≤ |(∑ j ∈ range n, f (ω (B + j))) / (n : ℝ) - m|} ≤ δ := by
  have h₁ := (div_le_iff₀ hη).mp hsize₁
  have hn : 0 < (n : ℝ) := by
    by_contra! hn
    have := mul_nonpos_of_nonpos_of_nonneg hn hη.le
    linarith
  have h₂ := (div_le_iff₀ (sq_pos_of_pos hη)).mp hsize₂
  have hnc : 0 < (n : ℝ) * c ^ 2 := mul_pos hn (sq_pos_of_pos hc)
  have hhalf : (n : ℝ) * η / 2 ≤ (n : ℝ) * η - c := by linarith
  have hh : 0 ≤ (n : ℝ) * η / 2 := by positivity
  have hs : ((n : ℝ) * η / 2) ^ 2 ≤ ((n : ℝ) * η - c) ^ 2 :=
    (sq_le_sq₀ hh (hh.trans hhalf)).2 hhalf
  have he : -2 * ((n : ℝ) * η - c) ^ 2 / ((n : ℝ) * c ^ 2) ≤ -log (2 / δ) := by
    apply (div_le_iff₀ hnc).2
    have hmul := mul_le_mul_of_nonneg_left h₂ hn.le
    nlinarith
  calc
    _ ≤ 2 * exp (-2 * ((n : ℝ) * η - c) ^ 2 / ((n : ℝ) * c ^ 2)) :=
      κ.measureReal_le_abs_mean_sub_le ν f g m hg hosc B n (by linarith)
    _ ≤ 2 * exp (-log (2 / δ)) := by gcongr
    _ = δ := by
      rw [exp_neg, exp_log (by positivity : 0 < 2 / δ)]
      field_simp

/-- The fixed-sample empirical-mean bound when the mixing time at level `1/4` is at most `T`.
If `2 * T * c ≤ n * η`, the deviation probability is bounded by
`2 * exp (-(n * η - 2 * T * c)^2 / (2 * n * T^2 * c^2))`. -/
theorem measureReal_le_abs_mean_sub_integral_le_of_mixingTime_le [Finite S]
    (κ : Kernel S S) [IsMarkovKernel κ] (ρ ν : Measure S)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hρ : κ.Invariant ρ) {T : ℕ} (hT : κ.mixingTime ρ (1 / 4) ≤ T)
    (f : S → ℝ) {c η : ℝ} (hf : ∀ x y, |f x - f y| ≤ c) (B n : ℕ)
    (ht : 2 * (T : ℝ) * c ≤ (n : ℝ) * η) :
    (markovChainLaw ν κ).real
      {ω | η ≤ |(∑ j ∈ range n, f (ω (B + j))) / (n : ℝ) - ∫ y, f y ∂ρ|} ≤
      2 * exp (-((n : ℝ) * η - 2 * T * c) ^ 2 / (2 * (n : ℝ) * T ^ 2 * c ^ 2)) := by
  classical
  let := Fintype.ofFinite S
  obtain ⟨-, -, hg, -, hosc, -⟩ := κ.fundamentalMatrix_of_mixingTime_le ρ hρ hT f hf
  calc
    _ ≤ 2 * exp (-2 * ((n : ℝ) * η - 2 * T * c) ^ 2 / ((n : ℝ) * (2 * T * c) ^ 2)) :=
      κ.measureReal_le_abs_mean_sub_le ν f (κ.fundamentalMatrix ρ *ᵥ f) _ hg hosc B n ht
    _ = _ := by
      congr 1
      congr 1
      rw [show -2 * ((n : ℝ) * η - 2 * T * c) ^ 2 =
        2 * (-((n : ℝ) * η - 2 * T * c) ^ 2) by ring,
        show (n : ℝ) * (2 * (T : ℝ) * c) ^ 2 =
          2 * (2 * (n : ℝ) * T ^ 2 * c ^ 2) by ring,
        mul_div_mul_left _ _ two_ne_zero]

/-- If the mixing time at level `1/4` is at most `T`, a sufficient sample size
is proportional to the square of `T` and logarithmic in the inverse failure probability. -/
theorem measureReal_le_abs_mean_sub_integral_le_of_mixingTime_le_of_sample_size [Finite S]
    (κ : Kernel S S) [IsMarkovKernel κ] (ρ ν : Measure S)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hρ : κ.Invariant ρ) {T : ℕ} (hT : κ.mixingTime ρ (1 / 4) ≤ T)
    (hTpos : 0 < T) (f : S → ℝ) {c η δ : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hδ : 0 < δ)
    (hf : ∀ x y, |f x - f y| ≤ c) (B n : ℕ)
    (hsize₁ : 4 * T * c / η ≤ (n : ℝ))
    (hsize₂ : 8 * T ^ 2 * c ^ 2 * log (2 / δ) / η ^ 2 ≤ (n : ℝ)) :
    (markovChainLaw ν κ).real
      {ω | η ≤ |(∑ j ∈ range n, f (ω (B + j))) / (n : ℝ) - ∫ y, f y ∂ρ|} ≤
      δ := by
  classical
  let := Fintype.ofFinite S
  obtain ⟨-, -, hg, -, hosc, -⟩ := κ.fundamentalMatrix_of_mixingTime_le ρ hρ hT f hf
  apply κ.measureReal_le_abs_mean_sub_le_of_sample_size ν f
    (κ.fundamentalMatrix ρ *ᵥ f) _ hg (by positivity : 0 < 2 * (T : ℝ) * c)
    hη hδ hosc B n
  · convert hsize₁ using 1; ring
  · convert hsize₂ using 1; ring

end ProbabilityTheory.Kernel
