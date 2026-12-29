/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Uniform
public import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.Basic
public import TauCeti.Probability.MarkovChain.Mixing
public import TauCeti.Probability.MarkovChain.RandomWalk
import TauCeti.Probability.Distributions.Uniform.Finite.Basic
import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.LowerBound
import TauCeti.Probability.MarkovChain.Examples.RandomTransposition.UpperBound

/-!
# Cutoff for the random transposition walk

The mixing time of the random transposition walk on the permutations of `n` cards is
`(1/2) n log n` up to an error of order `n`. The upper side is the Diaconis–Shahshahani bound
(`TauCeti.Probability.exists_tvDist_mconvolutionPower_randomTransposition_le`), and the lower side
comes from counting fixed points (`TauCeti.Probability.ceil_le_mixingTime_randomTransposition`).

## Main statements

* `TauCeti.Probability.mixingTime_randomTransposition_window`: for `0 < ε < 1` there is a constant
  `C` with `⌈(1/2) n log n - C n⌉₊ ≤ t_mix(ε) ≤ ⌈(1/2) n log n + C n⌉₊` for every `n`.

## References

* P. Diaconis and M. Shahshahani, *Generating a random permutation with random transpositions*,
  Z. Wahrsch. Verw. Gebiete 57 (1981), 159–179.
* L. Saloff-Coste, *Random walks on finite groups*, in H. Kesten (ed.), *Probability on discrete
  structures*, Encyclopaedia Math. Sci. 110, Springer, 2004, pp. 263–346: p. 328, after
  Theorem 9.2.
-/

public section

open Equiv Finset MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- The lower bound `((n - 1)/2) log ((1 - ε) n / 6)` for the mixing time is at least
`(1/2) n log n - C n` for `C = 1/2 + (1/2) log (6 / (1 - ε))`. -/
private theorem mul_log_sub_le_mul_log {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) {n : ℕ} (hn : 0 < n) :
    n / 2 * Real.log n - (1 / 2 + Real.log (6 / (1 - ε)) / 2) * n ≤
      (n - 1) / 2 * Real.log ((1 - ε) * n / 6) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hε : 0 < 1 - ε := by linarith
  have hlog : Real.log ((1 - ε) * n / 6) = Real.log n - Real.log (6 / (1 - ε)) := by
    rw [← Real.log_div hn0.ne' (by positivity)]
    congr 1
    field_simp
  have hM : 0 ≤ Real.log (6 / (1 - ε)) :=
    Real.log_nonneg ((one_le_div hε).2 (by linarith))
  rw [hlog]
  linarith [Real.log_le_self hn0.le]

/-- **Cutoff for random transpositions.** For `0 < ε < 1` the mixing time `t_mix(ε)` of the random
transposition walk on the permutations of `n` cards is `(1/2) n log n` up to an error of at most
`C n`, where `C` depends only on `ε`. -/
theorem mixingTime_randomTransposition_window {ε : ℝ} (hε₀ : 0 < ε) (hε₁ : ε < 1) :
    ∃ C : ℝ, ∀ (n : ℕ) [MeasurableSpace (Perm (Fin n))] [MeasurableSingletonClass (Perm (Fin n))],
      (⌈n / 2 * Real.log n - C * n⌉₊ : ℕ∞) ≤
          (randomTransposition n).multiplicativeWalk.mixingTime (Measure.uniformOfFinset univ) ε ∧
        (randomTransposition n).multiplicativeWalk.mixingTime (Measure.uniformOfFinset univ) ε ≤
          ⌈n / 2 * Real.log n + C * n⌉₊ := by
  obtain ⟨A, hA⟩ := exists_tvDist_mconvolutionPower_randomTransposition_le
  -- The constants at which the upper bound is at most `2 ε` and the lower bound applies.
  set a := Real.log ((|A| + 1) / (2 * ε)) / 2 with ha
  set b := 1 / 2 + Real.log (6 / (1 - ε)) / 2
  refine ⟨max (max a 0) b, fun n _ _ ↦ ?_⟩
  have hU : (Measure.uniformOfFinset univ : Measure (Perm (Fin n))) = uniformOn Set.univ := by
    rw [← uniformOn_coe_finset_eq_uniformOfFinset, coe_univ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 := Kernel.mixingTime_le_of_tvToStationary_le
      (κ := (randomTransposition 0).multiplicativeWalk) (π := Measure.uniformOfFinset univ)
      (t := 0) (ε := ε) <| by
        rw [hU, Kernel.tvToStationary_zero]
        simpa [uniformOn_univ_real_singleton] using hε₀.le
    simpa using h0
  constructor
  · refine le_trans ?_ (ceil_le_mixingTime_randomTransposition n hε₁)
    refine Nat.cast_le.2 (Nat.ceil_le_ceil (le_trans ?_ (mul_log_sub_le_mul_log hε₀ hε₁ hn)))
    gcongr
    exact le_max_right _ _
  · refine Kernel.mixingTime_le_of_tvToStationary_le ?_
    set C := max (max a 0) b
    set k := ⌈n / 2 * Real.log n + C * n⌉₊
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hC0 : 0 ≤ C := (le_max_right a 0).trans (le_max_left _ b)
    have haC : a ≤ C := (le_max_left a 0).trans (le_max_left _ b)
    -- The time `k` is `(n/2) (log n + c)` with `c ≥ 2 C`.
    set c := 2 * k / n - Real.log n with hc
    have hk : (k : ℝ) = n / 2 * (Real.log n + c) := by
      rw [hc]
      field_simp
      ring
    have hcC : 2 * C ≤ c := by
      rw [hc, le_sub_iff_add_le, le_div_iff₀ hn0]
      linarith [Nat.le_ceil (n / 2 * Real.log n + C * n)]
    have hexp : (|A| + 1) * Real.exp (-(2 * a)) = 2 * ε := by
      rw [ha, mul_div_cancel₀ _ two_ne_zero, Real.exp_neg, Real.exp_log (by positivity)]
      field_simp
    have hbound : A * Real.exp (-c) ≤ 2 * ε := by
      rw [← hexp]
      gcongr
      · linarith [le_abs_self A]
      · linarith
    rw [hU, Measure.tvToStationary_multiplicativeWalk, ← hU]
    linarith [(hA n c k (by linarith) hk).1]

end TauCeti.Probability
