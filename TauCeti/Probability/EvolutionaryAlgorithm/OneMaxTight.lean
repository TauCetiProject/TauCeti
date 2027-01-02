/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Probability.EvolutionaryAlgorithm.OneMax
public import TauCeti.Probability.Kernel.Composition.Power
import Mathlib.NumberTheory.Harmonic.Bounds
import TauCeti.Logic.Equiv.BitFlip
import TauCeti.NumberTheory.Harmonic.Basic
import TauCeti.Probability.MarkovChain.MeanHittingTime.LinearSystem

/-!
# Tight OneMax runtime bounds for the (1+1) EA and random local search

This file completes the mean-hitting-time analysis of OneMax under two classical elitist mutation
operators on `Fin n → Bool`: standard bit mutation at rate `1 / n` (the `(1+1)` EA) and random
local search (RLS).

For the `(1+1)` EA at rate `1 / n`, `TauCeti.meanHittingTime_oneMax_le_harmonic` bounds the mean
hitting time from a string with `k = n - oneMax x` zeros by `n H_k / (1 - 1 / n) ^ (n - 1)`. Using
the elementary bound `(1 - 1 / n) ^ (n - 1) ≥ e⁻¹` (from `1 + 1 / (n - 1) ≤ exp (1 / (n - 1))`)
together with `H_k ≤ H_n ≤ 1 + log n`, we obtain the closed-form bounds `e n H_k` and
`e n (1 + log n)` for every starting state and every initial probability law.

For random local search (`TauCeti.rlsMask`), each step flips one uniformly chosen coordinate and
accepts iff that bit was `false`: one elitist step with the single-bit mask at `i` is simply
`Function.update x i true`. Consequently, every string with `k` zeros reaches the all-ones string
in `k` steps with positive probability, and the coupon-collector potential `x ↦ n H_(n - oneMax x)`
satisfies the first-step linear system of
`ProbabilityTheory.Kernel.meanHittingTime_ne_top_and_eq_iff`, yielding the exact mean hitting time
`n H_k` from every starting string.

## Main results

* `TauCeti.meanHittingTime_oneMax_le_exp_mul_harmonic` and
  `TauCeti.meanHittingTime_oneMax_le_exp_mul_one_add_log`: closed-form upper bounds `e n H_k` and
  `e n (1 + log n)` for the `(1+1)` EA on OneMax at rate `1 / n`.
* `TauCeti.meanHittingTime_oneMax_le`: combined harmonic and logarithmic upper bounds for the
  `(1+1)` EA on OneMax at rate `1 / n`.
* `TauCeti.meanHittingTime_oneMax_measure_le_exp_mul_harmonic` and
  `TauCeti.meanHittingTime_oneMax_measure_le_exp_mul_one_add_log`: bounds `e n H_n` and
  `e n (1 + log n)` from any initial probability measure.
* `TauCeti.elitistStep_oneMax_singleBit` and `TauCeti.elitistKernel_rlsMask_oneMax_apply_singleton`:
  explicit description of one RLS step on OneMax as setting a uniformly chosen bit to `true`.
* `TauCeti.meanHittingTime_rls_oneMax`: exact mean hitting time `n H_(n - oneMax x)` for random
  local search on OneMax from every starting string `x`.
* `TauCeti.meanHittingTime_rls_oneMax_allFalse` and `TauCeti.meanHittingTime_rls_oneMax_measure`:
  specialization to the all-zeros start (`n H_n`) and integral formula for any initial measure.

## References

* S. Droste, T. Jansen and I. Wegener, *On the analysis of the (1+1) evolutionary algorithm*,
  Theoretical Computer Science 276 (2002), 51–81.
* B. Doerr, *Probabilistic tools for the analysis of randomized optimization heuristics*,
  arXiv:1801.06733v6 (2021), Theorem 1.9.1 (coupon collector / RLS on OneMax) and Lemma 1.10.36(a)
  (OneMax upper bound for the `(1+1)` EA).
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped symmDiff ENNReal

namespace TauCeti

variable {n : ℕ}

/-! ### Tight upper bounds for the (1+1) EA on OneMax -/

/-- For every natural number `n`, `(Real.exp 1)⁻¹ ≤ (1 - 1 / n) ^ (n - 1)`. -/
private theorem inv_exp_one_le_one_sub_inv_pow (n : ℕ) :
    (Real.exp 1)⁻¹ ≤ (1 - 1 / (n : ℝ)) ^ (n - 1) := by
  rcases le_or_gt n 1 with hn | hn
  · rw [Nat.sub_eq_zero_of_le hn, pow_zero]
    exact inv_le_one_of_one_le₀ (Real.one_le_exp zero_le_one)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega)).symm⟩
    have hm : 0 < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbase : 1 - 1 / ((m + 1 : ℕ) : ℝ) = (1 + 1 / (m : ℝ))⁻¹ := by
      push_cast
      field_simp
      ring
    have hexp : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
      calc (1 + 1 / (m : ℝ)) ^ m
          ≤ (Real.exp (1 / (m : ℝ))) ^ m := by
            gcongr
            linarith [Real.add_one_le_exp (1 / (m : ℝ))]
        _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_natCast_mul _ _).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hm.ne']
    rw [Nat.add_sub_cancel, hbase, inv_pow]
    exact inv_anti₀ (pow_pos (by positivity) m) hexp

/-- For the `(1+1)` EA on OneMax with mutation rate `1 / n`, the mean time to reach the all-ones
string from a string `x` with `k = n - oneMax x` zeros is at most `e * n * H_k`. -/
theorem meanHittingTime_oneMax_le_exp_mul_harmonic (p : unitInterval) (hp : (p : ℝ) = 1 / n)
    (x : Fin n → Bool) :
    Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask n p)) (Measure.dirac x)
        {fun _ => true} ≤
      ENNReal.ofReal (Real.exp 1 * n * (harmonic (n - oneMax x) : ℝ)) := by
  refine (meanHittingTime_oneMax_le_harmonic p hp x).trans (ENNReal.ofReal_le_ofReal ?_)
  have hnum : 0 ≤ (n : ℝ) * (harmonic (n - oneMax x) : ℝ) :=
    mul_nonneg (Nat.cast_nonneg n) (Rat.cast_nonneg.mpr (harmonic_nonneg _))
  calc (n : ℝ) * (harmonic (n - oneMax x) : ℝ) / (1 - 1 / (n : ℝ)) ^ (n - 1)
      ≤ (n : ℝ) * (harmonic (n - oneMax x) : ℝ) / (Real.exp 1)⁻¹ :=
        div_le_div_of_nonneg_left hnum (inv_pos.mpr (Real.exp_pos 1))
          (inv_exp_one_le_one_sub_inv_pow n)
    _ = Real.exp 1 * n * (harmonic (n - oneMax x) : ℝ) := by
        rw [div_inv_eq_mul]
        ring

/-- For the `(1+1)` EA on OneMax with mutation rate `1 / n`, the mean time to reach the all-ones
string from any starting string `x` is at most `e * n * (1 + log n)`. -/
theorem meanHittingTime_oneMax_le_exp_mul_one_add_log (p : unitInterval) (hp : (p : ℝ) = 1 / n)
    (x : Fin n → Bool) :
    Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask n p)) (Measure.dirac x)
        {fun _ => true} ≤
      ENNReal.ofReal (Real.exp 1 * n * (1 + Real.log n)) := by
  refine (meanHittingTime_oneMax_le_exp_mul_harmonic p hp x).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : (harmonic (n - oneMax x) : ℝ) ≤ (harmonic n : ℝ) :=
    Rat.cast_le.mpr (harmonic_monotone (Nat.sub_le n (oneMax x)))
  exact hle.trans (harmonic_le_one_add_log n)

/-- **OneMax upper bound for the `(1+1)` EA.** At mutation rate `1 / n`, the mean time to reach
the all-ones string from a string `x` with `k = n - oneMax x` zeros is at most
`n * H_k / (1 - 1 / n) ^ (n - 1)`, and also at most `e * n * (1 + log n)`. -/
theorem meanHittingTime_oneMax_le (p : unitInterval) (hp : (p : ℝ) = 1 / n)
    (x : Fin n → Bool) :
    Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask n p)) (Measure.dirac x)
        {fun _ => true} ≤
      ENNReal.ofReal (n * (harmonic (n - oneMax x) : ℝ) / (1 - 1 / (n : ℝ)) ^ (n - 1)) ∧
    Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask n p)) (Measure.dirac x)
        {fun _ => true} ≤
      ENNReal.ofReal (Real.exp 1 * n * (1 + Real.log n)) :=
  ⟨meanHittingTime_oneMax_le_harmonic p hp x,
    meanHittingTime_oneMax_le_exp_mul_one_add_log p hp x⟩

/-- From any initial probability law `ν` (in particular, a uniform start), the `(1+1)` EA on
OneMax with mutation rate `1 / n` reaches the all-ones string in mean time at most
`e * n * H_n`. -/
theorem meanHittingTime_oneMax_measure_le_exp_mul_harmonic (p : unitInterval)
    (hp : (p : ℝ) = 1 / n) (ν : Measure (Fin n → Bool)) [IsProbabilityMeasure ν] :
    Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask n p)) ν {fun _ => true} ≤
      ENNReal.ofReal (Real.exp 1 * n * (harmonic n : ℝ)) := by
  rw [Kernel.meanHittingTime_eq_lintegral .of_discrete]
  calc ∫⁻ x, Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask n p))
          (Measure.dirac x) {fun _ => true} ∂ν
      ≤ ∫⁻ _, ENNReal.ofReal (Real.exp 1 * n * (harmonic n : ℝ)) ∂ν := by
        refine lintegral_mono fun x =>
          (meanHittingTime_oneMax_le_exp_mul_harmonic p hp x).trans (ENNReal.ofReal_le_ofReal ?_)
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact Rat.cast_le.mpr (harmonic_monotone (Nat.sub_le n (oneMax x)))
    _ = ENNReal.ofReal (Real.exp 1 * n * (harmonic n : ℝ)) := by
        simp [MeasureTheory.lintegral_const]

/-- From any initial probability law `ν` (in particular, a uniform start), the `(1+1)` EA on
OneMax with mutation rate `1 / n` reaches the all-ones string in mean time at most
`e * n * (1 + log n)`. -/
theorem meanHittingTime_oneMax_measure_le_exp_mul_one_add_log (p : unitInterval)
    (hp : (p : ℝ) = 1 / n) (ν : Measure (Fin n → Bool)) [IsProbabilityMeasure ν] :
    Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask n p)) ν {fun _ => true} ≤
      ENNReal.ofReal (Real.exp 1 * n * (1 + Real.log n)) :=
  (meanHittingTime_oneMax_measure_le_exp_mul_harmonic p hp ν).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n)
      (by positivity)))

/-! ### Random local search on OneMax -/

/-- Under OneMax, an elitist step with the single-bit mask flipping coordinate `i` sets bit `i`
to `true` and leaves all other bits unchanged. -/
theorem elitistStep_oneMax_singleBit (x : Fin n → Bool) (i : Fin n) :
    elitistStep oneMax x (fun j => decide (j = i)) = Function.update x i true := by
  have hm : ∀ j : Fin n, decide (j = i) = true ↔ j = i := fun j => by simp
  have hflip : x ∆ (fun j => decide (j = i)) = bitFlip i x := symmDiff_eq_bitFlip hm
  cases hx : x i with
  | false =>
    have hinc : oneMax (x ∆ fun j => decide (j = i)) = oneMax x + 1 :=
      oneMax_symmDiff_eq_add_one hx hm
    rw [elitistStep_of_le (by omega), hflip, bitFlip_apply, hx]
    rfl
  | true =>
    have hcard := card_false_bitFlip_of_true i hx
    have h1 := oneMax_add_card_eq_false x
    have h2 := oneMax_add_card_eq_false (bitFlip i x)
    have hdec : ¬oneMax x ≤ oneMax (x ∆ fun j => decide (j = i)) := by
      rw [hflip]
      omega
    rw [elitistStep_of_not_le hdec, Function.update_eq_self_iff.mpr hx.symm]

/-- Setting a `false` bit to `true` increases `oneMax` by one. -/
private theorem oneMax_update_true_of_false {x : Fin n → Bool} {i : Fin n} (hx : x i = false) :
    oneMax (Function.update x i true) = oneMax x + 1 := by
  have hm : ∀ j : Fin n, decide (j = i) = true ↔ j = i := fun j => by simp
  have hflip : x ∆ (fun j => decide (j = i)) = Function.update x i true := by
    rw [symmDiff_eq_bitFlip hm, bitFlip_apply, hx]
    rfl
  rw [← hflip]
  exact oneMax_symmDiff_eq_add_one hx hm

/-- Under random local search on OneMax, the probability of moving from `x` to `y` in one step
is the fraction of coordinates `i` for which setting bit `i` of `x` to `true` yields `y`. -/
theorem elitistKernel_rlsMask_oneMax_apply_singleton (x y : Fin n → Bool) :
    elitistKernel oneMax (rlsMask n) x {y} = #{i | Function.update x i true = y} / n := by
  classical
  rw [elitistKernel_apply_apply, rlsMask_apply]
  congr 3
  ext i
  simp [elitistStep_oneMax_singleBit]

/-- Averaging a real function `g` over one step of random local search on OneMax from `x` averages
`g (Function.update x i true)` uniformly over all coordinates `i : Fin n`. -/
theorem sum_elitistKernel_rlsMask_oneMax_real_mul (x : Fin n → Bool) (g : (Fin n → Bool) → ℝ) :
    ∑ y, (elitistKernel oneMax (rlsMask n) x).real {y} * g y =
      (∑ i : Fin n, g (Function.update x i true)) / n := by
  simp_rw [measureReal_def, elitistKernel_rlsMask_oneMax_apply_singleton, ENNReal.toReal_div,
    ENNReal.toReal_natCast, div_mul_eq_mul_div, ← Finset.sum_div]
  congr 1
  rw [← Finset.sum_fiberwise Finset.univ (fun i => Function.update x i true)
    (fun i => g (Function.update x i true))]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hterm : ∑ i ∈ Finset.univ.filter (fun i => Function.update x i true = y),
      g (Function.update x i true) =
      ∑ _i ∈ Finset.univ.filter (fun i => Function.update x i true = y), g y :=
    Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).right]
  rw [hterm, Finset.sum_const, nsmul_eq_mul]

/-- Under random local search on OneMax, every string `x` with `k = n - oneMax x` zeros reaches
the all-ones string in `k` steps with positive probability. -/
theorem pow_elitistKernel_rlsMask_oneMax_pos (x : Fin n → Bool) :
    0 < (elitistKernel oneMax (rlsMask n) ^ (n - oneMax x)) x {fun _ => true} := by
  generalize hk : n - oneMax x = k
  induction k generalizing x with
  | zero =>
    have hx : x = fun _ => true := funext (oneMax_eq_iff_forall_eq_true.mp
      (le_antisymm (oneMax_le x) (Nat.sub_eq_zero_iff_le.mp hk)))
    rw [pow_zero, Kernel.one_apply, hx]
    simp
  | succ m ih =>
    have hlt : oneMax x < n := by omega
    have hne : ¬∀ i, x i = true := fun h => hlt.ne (oneMax_eq_iff_forall_eq_true.mpr h)
    push Not at hne
    obtain ⟨i, hi⟩ := hne
    have hxi : x i = false := Bool.eq_false_iff.mpr hi
    set y := Function.update x i true
    have hy_oneMax : oneMax y = oneMax x + 1 := oneMax_update_true_of_false hxi
    have hyk : n - oneMax y = m := by omega
    have hstep : 0 < (elitistKernel oneMax (rlsMask n) ^ 1) x {y} := by
      rw [pow_one, elitistKernel_rlsMask_oneMax_apply_singleton]
      have hcard : 0 < #{j | Function.update x j true = y} :=
        Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
      exact ENNReal.div_pos (Nat.cast_ne_zero.mpr hcard.ne') (ENNReal.natCast_ne_top n)
    rw [Nat.add_comm]
    exact Kernel.pow_add_apply_pos hstep (ih y hyk)

/-- Summing `n * H_(n - oneMax (Function.update x i true))` over all coordinates `i : Fin n`
splits into `k = n - oneMax x` zero-bit flips (leaving `k - 1` zeros) and `oneMax x` one-bit
flips (leaving `k` zeros). -/
private theorem sum_harmonic_update_true (x : Fin n → Bool) :
    ∑ i : Fin n, (n : ℝ) * (harmonic (n - oneMax (Function.update x i true)) : ℝ) =
      (n : ℝ) * (((n - oneMax x : ℕ) : ℝ) * (harmonic (n - oneMax x - 1) : ℝ) +
        (oneMax x : ℝ) * (harmonic (n - oneMax x) : ℝ)) := by
  have hcard : #{i | x i = false} = n - oneMax x := by
    have := oneMax_add_card_eq_false x
    omega
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => x i = false)]
  have hfalse : ∑ i ∈ Finset.univ.filter (fun i => x i = false),
      (n : ℝ) * (harmonic (n - oneMax (Function.update x i true)) : ℝ) =
      ((n - oneMax x : ℕ) : ℝ) * ((n : ℝ) * (harmonic (n - oneMax x - 1) : ℝ)) := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i => x i = false),
        (n : ℝ) * (harmonic (n - oneMax (Function.update x i true)) : ℝ) =
        (n : ℝ) * (harmonic (n - oneMax x - 1) : ℝ) := fun i hi => by
      have hupd : n - oneMax (Function.update x i true) = n - oneMax x - 1 := by
        have := oneMax_update_true_of_false (Finset.mem_filter.mp hi).right
        omega
      rw [hupd]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hcard]
  have htrue : ∑ i ∈ Finset.univ.filter (fun i => ¬x i = false),
      (n : ℝ) * (harmonic (n - oneMax (Function.update x i true)) : ℝ) =
      (oneMax x : ℝ) * ((n : ℝ) * (harmonic (n - oneMax x) : ℝ)) := by
    have hcongr : ∀ i ∈ Finset.univ.filter (fun i => ¬x i = false),
        (n : ℝ) * (harmonic (n - oneMax (Function.update x i true)) : ℝ) =
        (n : ℝ) * (harmonic (n - oneMax x) : ℝ) := fun i hi => by
      have hxi : x i = true := Bool.eq_true_of_not_eq_false (Finset.mem_filter.mp hi).right
      rw [Function.update_eq_self_iff.mpr hxi.symm]
    have hct : #{i | ¬x i = false} = oneMax x := by simp [oneMax_def]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, hct]
  rw [hfalse, htrue]
  ring

/-- The coupon-collector potential `x ↦ n * H_(n - oneMax x)` satisfies the first-step equation
of random local search on OneMax at every non-optimal string `x`. -/
theorem one_add_sum_elitistKernel_rlsMask_oneMax_harmonic (x : Fin n → Bool)
    (hx : x ≠ fun _ => true) :
    (n : ℝ) * (harmonic (n - oneMax x) : ℝ) =
      1 + ∑ y, (elitistKernel oneMax (rlsMask n) x).real {y} *
        ((n : ℝ) * (harmonic (n - oneMax y) : ℝ)) := by
  set k := n - oneMax x
  have hlt : oneMax x < n := lt_of_le_of_ne (oneMax_le x) fun h =>
    hx (funext (oneMax_eq_iff_forall_eq_true.mp h))
  have hkpos : 0 < k := Nat.sub_pos_of_lt hlt
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
  have hrec : (harmonic (k - 1) : ℝ) = (harmonic k : ℝ) - (k : ℝ)⁻¹ := by
    have hsucc := congrArg ((↑) : ℚ → ℝ) (harmonic_succ (k - 1))
    rw [Nat.sub_add_cancel hkpos] at hsucc
    push_cast at hsucc
    linarith
  have hnk : (k : ℝ) + (oneMax x : ℝ) = (n : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (oneMax_le x)
  rw [sum_elitistKernel_rlsMask_oneMax_real_mul, sum_harmonic_update_true,
    mul_div_cancel_left₀ _ hn0, hrec]
  linear_combination -hnk * (harmonic k : ℝ) + mul_inv_cancel₀ hk0

/-- **Random local search on OneMax.** For `n ≥ 1`, the mean time for random local search on
OneMax to reach the all-ones string from a string `x` with `k = n - oneMax x` zeros is exactly
`n * H_k`. -/
theorem meanHittingTime_rls_oneMax [NeZero n] (x : Fin n → Bool) :
    Kernel.meanHittingTime (elitistKernel oneMax (rlsMask n)) (Measure.dirac x)
        {fun _ => true} =
      ENNReal.ofReal (n * (harmonic (n - oneMax x) : ℝ)) := by
  let κ := elitistKernel oneMax (rlsMask n)
  let A : Set (Fin n → Bool) := {fun _ => true}
  let h : (Fin n → Bool) → ℝ := fun y => (n : ℝ) * (harmonic (n - oneMax y) : ℝ)
  have hreach : ∀ y : Fin n → Bool, ∃ t : ℕ, 0 < (κ ^ t) y A := fun y =>
    ⟨n - oneMax y, pow_elitistKernel_rlsMask_oneMax_pos y⟩
  obtain ⟨hfin, hiff⟩ := Kernel.meanHittingTime_ne_top_and_eq_iff (κ := κ) (A := A) hreach
  have hsol : h = fun y => (κ.meanHittingTime (Measure.dirac y) A).toReal :=
    (hiff h).mp ⟨fun a ha => by
      rcases Set.mem_singleton_iff.mp ha with rfl
      simp [h, oneMax_eq_iff_forall_eq_true.mpr fun _ => rfl],
      fun y hy => one_add_sum_elitistKernel_rlsMask_oneMax_harmonic y
        (Set.mem_singleton_iff.not.mp hy)⟩
  rw [← ENNReal.ofReal_toReal (hfin x), ← congrFun hsol x]

/-- Started from the all-zeros string, random local search on OneMax reaches the all-ones string
in mean time `n * H_n` (the coupon-collector time). -/
theorem meanHittingTime_rls_oneMax_allFalse [NeZero n] :
    Kernel.meanHittingTime (elitistKernel oneMax (rlsMask n)) (Measure.dirac fun _ => false)
        {fun _ => true} =
      ENNReal.ofReal (n * (harmonic n : ℝ)) := by
  have h0 : oneMax (fun _ : Fin n => false) = 0 := by simp [oneMax_def]
  simpa [h0] using meanHittingTime_rls_oneMax (fun _ : Fin n => false)

/-- From any initial measure `ν`, the mean time for random local search on OneMax to reach the
all-ones string is the `ν`-integral of `n * H_(n - oneMax x)`. -/
theorem meanHittingTime_rls_oneMax_measure [NeZero n] (ν : Measure (Fin n → Bool)) :
    Kernel.meanHittingTime (elitistKernel oneMax (rlsMask n)) ν {fun _ => true} =
      ∫⁻ x, ENNReal.ofReal (n * (harmonic (n - oneMax x) : ℝ)) ∂ν := by
  rw [Kernel.meanHittingTime_eq_lintegral .of_discrete]
  exact lintegral_congr fun x => meanHittingTime_rls_oneMax x

/-- From any initial probability law `ν`, random local search on OneMax reaches the all-ones
string in mean time at most `n * H_n`. -/
theorem meanHittingTime_rls_oneMax_measure_le [NeZero n] (ν : Measure (Fin n → Bool))
    [IsProbabilityMeasure ν] :
    Kernel.meanHittingTime (elitistKernel oneMax (rlsMask n)) ν {fun _ => true} ≤
      ENNReal.ofReal (n * (harmonic n : ℝ)) := by
  rw [meanHittingTime_rls_oneMax_measure]
  calc ∫⁻ x, ENNReal.ofReal (n * (harmonic (n - oneMax x) : ℝ)) ∂ν
      ≤ ∫⁻ _, ENNReal.ofReal (n * (harmonic n : ℝ)) ∂ν := by
        refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
        exact Rat.cast_le.mpr (harmonic_monotone (Nat.sub_le n (oneMax x)))
    _ = ENNReal.ofReal (n * (harmonic n : ℝ)) := by
        simp [MeasureTheory.lintegral_const]

/-! ### Examples and sharpness -/

/-- Exactness of the harmonic upper bound at `n = 1`, rate `1`: from `0`, the `(1+1)` EA reaches
`1` in one deterministic step, matching `1 * H_1 / (1 - 1 / 1) ^ 0 = 1`. -/
example :
    Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask 1 1))
        (Measure.dirac fun _ => false) {fun _ => true} =
      ENNReal.ofReal ((1 : ℕ) * (harmonic (1 - oneMax (fun _ : Fin 1 => false)) : ℝ) /
        (1 - 1 / ((1 : ℕ) : ℝ)) ^ (1 - 1)) := by
  have hflip : ((fun _ => false) ∆ fun _ => true : Fin 1 → Bool) = fun _ => true := by decide
  have hnot : (fun _ : Fin 1 => false) ∉ ({fun _ => true} : Set (Fin 1 → Bool)) := by decide
  have h0 : oneMax (fun _ : Fin 1 => false) = 0 := by simp [oneMax_def]
  have hstep : elitistKernel oneMax (bitFlipMask 1 1) (fun _ => false) =
      Measure.dirac fun _ => true := by
    rw [bitFlipMask_one, elitistKernel_dirac_apply,
      elitistStep_of_le (by rw [h0]; exact Nat.zero_le _), hflip]
  rw [Kernel.meanHittingTime_dirac_of_notMem .of_discrete hnot, hstep,
    lintegral_dirac' _ (measurable_of_countable _),
    Kernel.meanHittingTime_dirac_of_mem .of_discrete rfl, add_zero, h0]
  simp

/-- Sharpness of the rate hypothesis `hp : (p : ℝ) = 1 / n` in `TauCeti.meanHittingTime_oneMax_le`:
at `n = 1` and rate `p = 0`, the chain stays at `false` forever, so its mean hitting time is `⊤`,
violating both finite upper bounds. -/
example :
    ¬Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask 1 0))
        (Measure.dirac fun _ => false) {fun _ => true} ≤
      ENNReal.ofReal (Real.exp 1 * (1 : ℕ) * (1 + Real.log (1 : ℕ))) := by
  have hnot : (fun _ : Fin 1 => false) ∉ ({fun _ => true} : Set (Fin 1 → Bool)) := by decide
  have habs : elitistKernel oneMax (bitFlipMask 1 0) (fun _ => false) =
      Measure.dirac fun _ => false := by
    have hflip : ((fun _ => false) ∆ fun _ => false : Fin 1 → Bool) = fun _ => false := by decide
    rw [bitFlipMask_zero, elitistKernel_dirac_apply,
      elitistStep_of_le (by rw [hflip]), hflip]
  rw [Kernel.meanHittingTime_dirac_eq_top_of_apply_eq_dirac .of_discrete hnot habs, top_le_iff]
  exact ENNReal.ofReal_ne_top

/-- Sharpness of `hp : (p : ℝ) = 1 / n` even for a positive rate `p ∈ (0, 1)`: at `n = 1` and
`p = 1 / 2`, the mean hitting time from `false` exceeds the `1 / n` harmonic bound `1`. -/
example :
    let p : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    ¬Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask 1 p))
        (Measure.dirac fun _ => false) {fun _ => true} ≤
      ENNReal.ofReal ((1 : ℕ) * (harmonic (1 - oneMax (fun _ : Fin 1 => false)) : ℝ) /
        (1 - 1 / ((1 : ℕ) : ℝ)) ^ (1 - 1)) := by
  intro p hle
  set κ := elitistKernel oneMax (bitFlipMask 1 p)
  set x₀ : Fin 1 → Bool := fun _ => false
  set x₁ : Fin 1 → Bool := fun _ => true
  have hnot : x₀ ∉ ({x₁} : Set (Fin 1 → Bool)) := by decide
  have h0 : oneMax x₀ = 0 := by simp [x₀, oneMax_def]
  rw [show ENNReal.ofReal ((1 : ℕ) * (harmonic (1 - oneMax x₀) : ℝ) /
      (1 - 1 / ((1 : ℕ) : ℝ)) ^ (1 - 1)) = 1 by simp [h0]] at hle
  have hstay : (2 : ℝ≥0∞)⁻¹ ≤ κ x₀ {x₀} := by
    have hflip : x₀ ∆ x₀ = x₀ := by decide
    have hsub : ({x₀} : Set (Fin 1 → Bool)) ⊆ elitistStep oneMax x₀ ⁻¹' {x₀} := by
      rintro m rfl
      rw [Set.mem_preimage, Set.mem_singleton_iff,
        elitistStep_of_le (by rw [hflip] : oneMax x₀ ≤ oneMax (x₀ ∆ x₀)), hflip]
    dsimp only [κ]
    rw [elitistKernel_apply_apply]
    refine le_trans ?_ (measure_mono hsub)
    rw [bitFlipMask_apply_singleton, show #{i : Fin 1 | x₀ i = true} = 0 by decide,
      show #{i : Fin 1 | x₀ i = false} = 1 by decide, pow_zero, one_mul, pow_one,
      ← ENNReal.ofReal_coe_nnreal,
      show (unitInterval.toNNReal (unitInterval.symm p) : ℝ) = (2 : ℝ)⁻¹ by
        simp [p, unitInterval.symm]; norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hlower : 1 + (2 : ℝ≥0∞)⁻¹ ≤ κ.meanHittingTime (Measure.dirac x₀) {x₁} := by
    rw [Kernel.meanHittingTime_dirac_of_notMem .of_discrete hnot]
    refine add_le_add le_rfl ?_
    calc (2 : ℝ≥0∞)⁻¹ = 1 * (2 : ℝ≥0∞)⁻¹ := (one_mul _).symm
      _ ≤ κ.meanHittingTime (Measure.dirac x₀) {x₁} * κ x₀ {x₀} :=
          mul_le_mul' (Kernel.one_le_meanHittingTime_dirac_of_notMem .of_discrete hnot) hstay
      _ = ∫⁻ y in ({x₀} : Set _), κ.meanHittingTime (Measure.dirac y) {x₁} ∂κ x₀ := by
          rw [lintegral_singleton' (measurable_of_countable _)]
      _ ≤ ∫⁻ y, κ.meanHittingTime (Measure.dirac y) {x₁} ∂κ x₀ := setLIntegral_le_lintegral _ _
  have hpos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ := ENNReal.inv_pos.mpr (by norm_num)
  exact (ENNReal.lt_add_right ENNReal.one_ne_top hpos.ne').not_ge (hlower.trans hle)

/-- Sharpness of `[IsProbabilityMeasure ν]` in
`TauCeti.meanHittingTime_oneMax_measure_le_exp_mul_one_add_log`: scaling a Dirac start by `5` at
`n = 1` and rate `1` gives mean hitting time `5 > e`. -/
example :
    ¬Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask 1 1))
        ((5 : ℝ≥0∞) • Measure.dirac fun _ => false) {fun _ => true} ≤
      ENNReal.ofReal (Real.exp 1 * (1 : ℕ) * (1 + Real.log (1 : ℕ))) := by
  have hflip : ((fun _ => false) ∆ fun _ => true : Fin 1 → Bool) = fun _ => true := by decide
  have hnot : (fun _ : Fin 1 => false) ∉ ({fun _ => true} : Set (Fin 1 → Bool)) := by decide
  have h0 : oneMax (fun _ : Fin 1 => false) = 0 := by simp [oneMax_def]
  have hstep : elitistKernel oneMax (bitFlipMask 1 1) (fun _ => false) =
      Measure.dirac fun _ => true := by
    rw [bitFlipMask_one, elitistKernel_dirac_apply,
      elitistStep_of_le (by rw [h0]; exact Nat.zero_le _), hflip]
  have hdirac : Kernel.meanHittingTime (elitistKernel oneMax (bitFlipMask 1 1))
      (Measure.dirac fun _ => false) {fun _ => true} = 1 := by
    rw [Kernel.meanHittingTime_dirac_of_notMem .of_discrete hnot, hstep,
      lintegral_dirac' _ (measurable_of_countable _),
      Kernel.meanHittingTime_dirac_of_mem .of_discrete rfl, add_zero]
  rw [Kernel.meanHittingTime_eq_lintegral .of_discrete, lintegral_smul_measure,
    lintegral_dirac' _ (measurable_of_countable _), hdirac, smul_eq_mul, mul_one]
  intro hle
  have hexp4 : Real.exp 1 ≤ 4 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
    have hsq : (1 / 4 : ℝ) ≤ Real.exp (-1) := by
      calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        _ ≤ Real.exp (-1 / 2) ^ 2 := by gcongr
        _ = Real.exp (-1) := by rw [← Real.exp_natCast_mul]; norm_num
    have hprod : Real.exp 1 * (1 / 4 : ℝ) ≤ 1 := by
      calc Real.exp 1 * (1 / 4 : ℝ) ≤ Real.exp 1 * Real.exp (-1) := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    linarith
  have hlt : ENNReal.ofReal (Real.exp 1 * (1 : ℕ) * (1 + Real.log (1 : ℕ))) < (5 : ℝ≥0∞) := by
    rw [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr
      (by simp only [Nat.cast_one, mul_one, Real.log_one, add_zero]; linarith)
  exact hlt.not_ge hle

/-- Sharpness of `hx : x ≠ fun _ => true` in
`TauCeti.one_add_sum_elitistKernel_rlsMask_oneMax_harmonic`: at the all-ones string of length `1`,
the potential is `0` while the right-hand side of the first-step equation is `1`. -/
example :
    ((1 : ℕ) : ℝ) * (harmonic (1 - oneMax (fun _ : Fin 1 => true)) : ℝ) ≠
      1 + ∑ y, (elitistKernel oneMax (rlsMask 1) (fun _ => true)).real {y} *
        (((1 : ℕ) : ℝ) * (harmonic (1 - oneMax y) : ℝ)) := by
  rw [sum_elitistKernel_rlsMask_oneMax_real_mul]
  have h1 : oneMax (fun _ : Fin 1 => true) = 1 :=
    oneMax_eq_iff_forall_eq_true.mpr fun _ => rfl
  simp [h1]

/-- For `n = 3`, random local search on OneMax started from all zeros has exact mean hitting time
`3 * H_3 = 11 / 2`. -/
example :
    Kernel.meanHittingTime (elitistKernel oneMax (rlsMask 3))
        (Measure.dirac fun _ => false) {fun _ => true} = ENNReal.ofReal (11 / 2) := by
  rw [meanHittingTime_rls_oneMax_allFalse]
  congr 1
  simp [harmonic_succ]
  norm_num

/-- For `n = 2`, random local search on OneMax started from `![true, false]` (one zero) has exact
mean hitting time `2 * H_1 = 2`. -/
example :
    Kernel.meanHittingTime (elitistKernel oneMax (rlsMask 2))
        (Measure.dirac ![true, false]) {fun _ => true} = ENNReal.ofReal 2 := by
  rw [meanHittingTime_rls_oneMax]
  have h1 : oneMax ![true, false] = 1 := by
    rw [oneMax_def]
    decide
  rw [h1]
  norm_num [harmonic_succ]

end TauCeti
