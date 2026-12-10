/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Kernel.Matrix.Transition
public import TauCeti.Probability.Process.MarkovChain
public import Mathlib.Probability.Moments.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Moments.Azuma

/-!
# Hoeffding's inequality for finite Markov chains

Let `κ` be a Markov kernel on a finite type `S` with real transition matrix `P`, and let `f` be a
real function on `S`. A solution `g` of the Poisson equation `g - P g = f - m` turns the centred
sum `∑_(j < n) (f (X j) - m)` into the martingale `M n = ∑_(j < n) (g (X (j + 1)) - (P g) (X j))`
plus the boundary term `g (X 0) - g (X n)`. Each increment has conditional mean `0` and, given
`X j`, values in an interval of length `c` when `g` oscillates by at most `c`, so Hoeffding's lemma
bounds its conditional exponential moment by `exp (c ^ 2 s ^ 2 / 8)`. Hence
`E exp (s M n) ≤ exp (n c ^ 2 s ^ 2 / 8)`, and Chernoff's bound gives a sub-Gaussian upper tail for
the centred sum, from every initial law and after every burn-in. No stationarity, irreducibility,
aperiodicity or reversibility is assumed: the chain enters only through `g`.

## Main results

* `TauCeti.Probability.integral_mul_comp_eval_succ_markovChainLaw`: the one-step Markov property
  in integral form, `E[H (X 0, …, X n) K (X n, X (n + 1))] = E[H (X 0, …, X n) (κ K) (X n)]`.
* `TauCeti.Probability.integral_exp_mul_sum_sub_transitionMatrix_mulVec_le`: the exponential
  moment bound `E exp (s M n) ≤ exp (n c ^ 2 s ^ 2 / 8)` for the martingale of `g`.
* `TauCeti.Probability.measureReal_le_sum_sub_le`: **Hoeffding's inequality**. If
  `g - P g = f - m` and `|g x - g y| ≤ c`, then for every initial probability `ν`, every burn-in
  `B`, every `n` and every `t ≥ c`,
  `P(∑_(j < n) (f (X (B + j)) - m) ≥ t) ≤ exp (-2 (t - c) ^ 2 / (n c ^ 2))`.
* `TauCeti.Probability.measureReal_le_abs_sum_sub_le`: the two-sided form, with the bound
  `2 exp (-2 (t - c) ^ 2 / (n c ^ 2))` for `|∑_(j < n) (f (X (B + j)) - m)| ≥ t`.

## References

* P. W. Glynn and D. Ormoneit, *Hoeffding's inequality for uniformly ergodic Markov chains*,
  Statistics & Probability Letters 56 (2002), 143–146.
* X. Fan, B. Jiang and Q. Sun, *Hoeffding's inequality for general Markov chains and its
  applications to statistical learning*, Journal of Machine Learning Research 22 (2021),
  Section 1.
-/

public section

open MeasureTheory ProbabilityTheory Finset Real
open scoped Matrix

namespace TauCeti.Probability

variable {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **The one-step Markov property in integral form.** On a finite state space, for every function
`H` of the prefix `(X 0, …, X n)` and every function `K` of two states,
`E[H (X 0, …, X n) K (X n, X (n + 1))] = E[H (X 0, …, X n) ∫ K (X n, y) dκ (X n) y]`. -/
theorem integral_mul_comp_eval_succ_markovChainLaw [Finite S] (ν : Measure S) [IsFiniteMeasure ν]
    (κ : Kernel S S) [IsMarkovKernel κ] (n : ℕ) (H : (Fin (n + 1) → S) → ℝ) (K : S → S → ℝ) :
    ∫ ω, H (fun i => ω i) * K (ω n) (ω (n + 1)) ∂markovChainLaw ν κ =
      ∫ ω, H (fun i => ω i) * ∫ y, K (ω n) y ∂κ (ω n) ∂markovChainLaw ν κ := by
  have hp : Measurable fun ω : ℕ → S => fun i : Fin (n + 1) => ω i := by fun_prop
  have hpair : Measurable fun ω : ℕ → S => ((fun i : Fin (n + 1) => ω i), ω (n + 1)) := by
    fun_prop
  have hL := integral_map (μ := markovChainLaw ν κ) hpair.aemeasurable
    (measurable_of_finite fun q : (Fin (n + 1) → S) × S =>
      H q.1 * K (q.1 (Fin.last n)) q.2).aestronglyMeasurable
  have hR := integral_map (μ := markovChainLaw ν κ) hp.aemeasurable
    (measurable_of_finite fun w : Fin (n + 1) → S =>
      H w * ∫ y, K (w (Fin.last n)) y ∂κ (w (Fin.last n))).aestronglyMeasurable
  rw [markovChainLaw_map_prefix_succ_eq_compProd, Measure.integral_compProd Integrable.of_finite]
    at hL
  simp only [Kernel.comap_apply, integral_const_mul] at hL
  exact hL.symm.trans hR

/-- On a finite state space, every function of the prefix `(X 0, …, X n)` of the path is
integrable for a finite path law. -/
private theorem integrable_comp_prefix [Finite S] {μ : Measure (ℕ → S)} [IsFiniteMeasure μ]
    (n : ℕ) (F : (Fin (n + 1) → S) → ℝ) : Integrable (fun ω : ℕ → S => F fun i => ω i) μ :=
  (Integrable.of_finite (μ := μ.map fun ω : ℕ → S => fun i : Fin (n + 1) => ω i)).comp_measurable
    (by fun_prop)

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- Truncating the path at time `n` does not change a sum over the steps `j < n`. -/
private theorem sum_range_comp_min (n : ℕ) (D : S → S → ℝ) (ω : ℕ → S) :
    ∑ j ∈ range n, D (ω (min j n)) (ω (min (j + 1) n)) = ∑ j ∈ range n, D (ω j) (ω (j + 1)) :=
  sum_congr rfl fun j hj => by
    rw [min_eq_left (mem_range.1 hj).le, min_eq_left (mem_range.1 hj)]

omit [MeasurableSpace S] [MeasurableSingletonClass S] in
/-- A sum over the first `n` steps of the path is a function of the prefix `(X 0, …, X n)`. -/
private theorem exists_comp_prefix (n : ℕ) (D : S → S → ℝ) :
    ∃ F : (Fin (n + 1) → S) → ℝ, ∀ ω : ℕ → S,
      F (fun i => ω i) = ∑ j ∈ range n, D (ω j) (ω (j + 1)) :=
  ⟨fun w => ∑ j ∈ range n, D (w ⟨min j n, by omega⟩) (w ⟨min (j + 1) n, by omega⟩),
    fun ω => sum_range_comp_min n D ω⟩

/-- **Exponential moments of the Poisson martingale.** For a Markov kernel on a finite type and a
function `g` of oscillation at most `c`, the martingale
`M n = ∑_(j < n) (g (X (j + 1)) - (P g) (X j))` satisfies
`E exp (s M n) ≤ exp (n c ^ 2 s ^ 2 / 8)` for every real `s` and every initial probability. -/
theorem integral_exp_mul_sum_sub_transitionMatrix_mulVec_le [Fintype S] (κ : Kernel S S)
    [IsMarkovKernel κ] (ν : Measure S) [IsProbabilityMeasure ν] (g : S → ℝ) {c : ℝ}
    (hc : ∀ x y, |g x - g y| ≤ c) (s : ℝ) (n : ℕ) :
    ∫ ω, exp (s * ∑ j ∈ range n, (g (ω (j + 1)) - (κ.transitionMatrix *ᵥ g) (ω j)))
        ∂markovChainLaw ν κ ≤ exp (n * (c ^ 2 * s ^ 2 / 8)) := by
  set P := κ.transitionMatrix *ᵥ g
  have hstep : ∀ x, ∫ y, exp (s * (g y - P x)) ∂κ x ≤ exp (c ^ 2 * s ^ 2 / 8) := fun x => by
    have h := (κ x).integral_exp_mul_sub_integral_le_of_abs_sub_le
      (measurable_of_finite g).aemeasurable hc s
    rw [show P x = ∫ y, g y ∂κ x from congrFun (κ.transitionMatrix_mulVec g) x]
    exact h.trans_eq (by ring_nf)
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨F, hF⟩ := exists_comp_prefix n fun x y => g y - P x
    have hsplit : ∀ ω : ℕ → S,
        exp (s * ∑ j ∈ range (n + 1), (g (ω (j + 1)) - P (ω j))) =
          exp (s * F fun i => ω i) * exp (s * (g (ω (n + 1)) - P (ω n))) := fun ω => by
      rw [sum_range_succ, mul_add, exp_add, hF]
    simp_rw [hsplit]
    rw [integral_mul_comp_eval_succ_markovChainLaw ν κ n (fun w => exp (s * F w))
      fun x y => exp (s * (g y - P x))]
    calc ∫ ω, exp (s * F fun i => ω i) * ∫ y, exp (s * (g y - P (ω n))) ∂κ (ω n)
            ∂markovChainLaw ν κ
        ≤ ∫ ω, exp (s * F fun i => ω i) * exp (c ^ 2 * s ^ 2 / 8) ∂markovChainLaw ν κ := by
          refine integral_mono (integrable_comp_prefix n fun w => exp (s * F w) *
            ∫ y, exp (s * (g y - P (w (Fin.last n)))) ∂κ (w (Fin.last n)))
            ((integrable_comp_prefix n fun w => exp (s * F w)).mul_const _) fun ω => ?_
          exact mul_le_mul_of_nonneg_left (hstep _) (exp_pos _).le
      _ ≤ exp (n * (c ^ 2 * s ^ 2 / 8)) * exp (c ^ 2 * s ^ 2 / 8) := by
          rw [integral_mul_const]
          refine mul_le_mul_of_nonneg_right (le_of_eq_of_le ?_ ih) (exp_pos _).le
          simp only [hF]
      _ = exp ((n + 1 : ℕ) * (c ^ 2 * s ^ 2 / 8)) := by
          rw [← exp_add]
          push_cast
          ring_nf

/-- **Hoeffding's inequality for finite Markov chains.** For every Markov kernel on a finite type,
every initial probability `ν`, every real `m` and every solution `g` of the Poisson equation
`g - P g = f - m` with `|g x - g y| ≤ c`, the centred sum `∑_(j < n) (f (X (B + j)) - m)` after a
burn-in of `B` steps satisfies
`P(∑_(j < n) (f (X (B + j)) - m) ≥ t) ≤ exp (-2 (t - c) ^ 2 / (n c ^ 2))` for every `t ≥ c`. At
`n = 0`, at `c = 0` and at `t = c` the bound is `1`. -/
theorem measureReal_le_sum_sub_le [Fintype S] (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) [IsProbabilityMeasure ν] (f g : S → ℝ) (m : ℝ)
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m) {c : ℝ}
    (hc : ∀ x y, |g x - g y| ≤ c) (B n : ℕ) {t : ℝ} (ht : c ≤ t) :
    (markovChainLaw ν κ).real {ω | t ≤ ∑ j ∈ range n, (f (ω (B + j)) - m)} ≤
      exp (-2 * (t - c) ^ 2 / (n * c ^ 2)) := by
  set P := κ.transitionMatrix *ᵥ g
  have hmeas : MeasurableSet {ω : ℕ → S | t ≤ ∑ j ∈ range n, (f (ω j) - m)} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ =>
      ((measurable_of_finite f).comp (measurable_pi_apply j)).sub_const m)
  have hshift : {ω : ℕ → S | t ≤ ∑ j ∈ range n, (f (ω (B + j)) - m)} =
      (shift S)^[B] ⁻¹' {ω | t ≤ ∑ j ∈ range n, (f (ω j) - m)} := by
    ext ω
    simp [shift_iterate_apply, add_comm]
  rw [hshift, ← map_measureReal_apply (measurable_shift_iterate B) hmeas,
    Measure.markovChainLaw_map_shift_iterate ν κ B]
  set μ := markovChainLaw ((κ ^ B : Kernel S S) ∘ₘ ν) κ
  rcases ht.eq_or_lt with rfl | htc
  · simp
  rcases (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg c)).eq_or_lt with hnc | hnc
  · simp [← hnc]
  set u := t - c
  set M : (ℕ → S) → ℝ := fun ω => ∑ j ∈ range n, (g (ω (j + 1)) - P (ω j))
  have hsub : {ω : ℕ → S | t ≤ ∑ j ∈ range n, (f (ω j) - m)} ⊆ {ω | u ≤ M ω} := fun ω hω => by
    have htel : ∑ j ∈ range n, (f (ω j) - m) = M ω + (g (ω 0) - g (ω n)) := by
      rw [← sum_range_sub' (fun j => g (ω j)), ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [← hg]; ring
    have hb := (le_abs_self _).trans (hc (ω 0) (ω n))
    simp only [Set.mem_ofPred_eq] at hω ⊢
    linarith
  obtain ⟨F, hF⟩ := exists_comp_prefix n fun x y => g y - P x
  set s := 4 * u / (n * c ^ 2)
  have hs : 0 ≤ s := (div_pos (by linarith) hnc).le
  have hint : Integrable (fun ω => exp (s * M ω)) μ := by
    simpa only [hF] using integrable_comp_prefix (μ := μ) n fun w => exp (s * F w)
  calc μ.real {ω | t ≤ ∑ j ∈ range n, (f (ω j) - m)}
      ≤ μ.real {ω | u ≤ M ω} := measureReal_mono hsub
    _ ≤ exp (-s * u) * mgf M μ s := measure_ge_le_exp_mul_mgf u hs hint
    _ ≤ exp (-s * u) * exp (n * (c ^ 2 * s ^ 2 / 8)) :=
        mul_le_mul_of_nonneg_left
          (integral_exp_mul_sum_sub_transitionMatrix_mulVec_le κ _ g hc s n) (exp_pos _).le
    _ = exp (-2 * (t - c) ^ 2 / (n * c ^ 2)) := by
        rw [← exp_add]
        congr 1
        simp only [s, u]
        field_simp
        ring

/-- **Two-sided Hoeffding inequality for finite Markov chains.** Under the hypotheses of
`measureReal_le_sum_sub_le`,
`P(|∑_(j < n) (f (X (B + j)) - m)| ≥ t) ≤ 2 exp (-2 (t - c) ^ 2 / (n c ^ 2))` for every `t ≥ c`;
the lower tail is the upper tail for `-f`, `-g` and `-m`. -/
theorem measureReal_le_abs_sum_sub_le [Fintype S] (κ : Kernel S S) [IsMarkovKernel κ]
    (ν : Measure S) [IsProbabilityMeasure ν] (f g : S → ℝ) (m : ℝ)
    (hg : ∀ x, g x - (κ.transitionMatrix *ᵥ g) x = f x - m) {c : ℝ}
    (hc : ∀ x y, |g x - g y| ≤ c) (B n : ℕ) {t : ℝ} (ht : c ≤ t) :
    (markovChainLaw ν κ).real {ω | t ≤ |∑ j ∈ range n, (f (ω (B + j)) - m)|} ≤
      2 * exp (-2 * (t - c) ^ 2 / (n * c ^ 2)) := by
  have hneg := measureReal_le_sum_sub_le κ ν (-f) (-g) (-m)
    (fun x => by simp only [Pi.neg_apply, Matrix.mulVec_neg]; linarith [hg x])
    (fun x y => by rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, abs_sub_comm]; exact hc x y) B n ht
  have hset : {ω : ℕ → S | t ≤ |∑ j ∈ range n, (f (ω (B + j)) - m)|} =
      {ω | t ≤ ∑ j ∈ range n, (f (ω (B + j)) - m)} ∪
        {ω | t ≤ ∑ j ∈ range n, ((-f) (ω (B + j)) - -m)} := by
    ext ω
    have hsum : -∑ j ∈ range n, (f (ω (B + j)) - m) =
        ∑ j ∈ range n, ((-f) (ω (B + j)) - -m) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by simp only [Pi.neg_apply]; ring
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs, hsum]
  rw [hset]
  refine (measureReal_union_le _ _).trans ?_
  linarith [measureReal_le_sum_sub_le κ ν f g m hg hc B n ht]

end TauCeti.Probability
