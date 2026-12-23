/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LocalLimit.UniformBound
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.CentralLimitTheorem
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Independence.Basic
import TauCeti.Probability.InfinitelyDivisible.Stable
import TauCeti.Probability.RandomWalk.Endpoints

/-!
# Examples for the uniform bound in a domain of attraction

* The bound for positive norming constants and intervals of a fixed length.
* For the simple random walk, whose step law is lattice, `√n P(S n = k)` is bounded in `n` and `k`.
* For standard Cauchy summands, whose law is nonlattice, `n P(x ≤ S n ≤ x + h)` is bounded by a
  constant times `1 + h`.
* For the simple random walk, `√100 P(S 100 = 0)` lies between `0.795` and `0.796`.
* The limit law must not be a point mass: for summands equal to `0` and the norming constants `n`,
  the sums divided by `n` converge to `0`, and `n P(S n = 0) = n` is unbounded.
-/

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability

namespace TauCeti.Examples.LocalLimitUniformBound

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The bound for positive norming constants and intervals of a fixed length `h`. -/
example (X : ℕ → Ω → ℝ) (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ¬ IsDegenerate ν)
    (hconv : TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / a n) atTop id
      (fun _ ↦ P) ν) {h : ℝ} (hh : 0 < h) :
    ∃ C, ∀ n x, a n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Set.Icc x (x + h)} ≤ C := by
  obtain ⟨C, hC⟩ := hindep.exists_abs_mul_measureReal_Icc_le hident hν hconv
  exact ⟨C * (1 + h), fun n x ↦ by simpa only [abs_of_pos (ha n)] using hC n x h hh.le⟩

/-- For the simple random walk, `√n P(S n = k)` is bounded in `n` and `k`. -/
example {ξ : ℕ → Ω → ℤ} (h : IsSimpleRandomWalk P ξ) :
    ∃ C, ∀ (n : ℕ) (k : ℤ), √n * P.real {ω | ∑ i ∈ Finset.range n, ξ i ω = k} ≤ C := by
  have hlaw (i : ℕ) : HasLaw (fun ω ↦ (ξ i ω : ℝ)) rademacherMeasure P :=
    (⟨Measurable.of_discrete.aemeasurable, signLaw_map_intCast⟩ :
      HasLaw (Int.cast : ℤ → ℝ) rademacherMeasure signLaw).fun_comp (h.hasLaw i)
  have hindep : iIndepFun (fun i ω ↦ (ξ i ω : ℝ)) P :=
    h.indep.comp (fun _ ↦ (Int.cast : ℤ → ℝ)) fun _ ↦ measurable_of_countable _
  have hident (i : ℕ) := (hlaw i).identDistrib (hlaw 0)
  have hclt := tendstoInDistribution_inv_sqrt_mul_sum (Y := id) (P' := gaussianReal 0 1)
    HasLaw.id ((hlaw 0).integral_eq.trans integral_id_rademacherMeasure)
    ((hlaw 0).integral_comp (f := fun x ↦ x ^ 2) (by fun_prop) |>.trans
      (by simp [integral_pow_rademacherMeasure])) hindep hident
  obtain ⟨C, hC⟩ := hindep.exists_abs_mul_measureReal_Icc_le hident (a := fun n ↦ √n)
    (b := fun _ ↦ 0) (isStableLawWithIndex_two_gaussianReal 0 one_ne_zero).not_isDegenerate
    (by simpa only [sub_zero, div_eq_inv_mul] using hclt)
  refine ⟨C, fun n k ↦ ?_⟩
  have := hC n k 0 le_rfl
  simp only [abs_of_nonneg (Real.sqrt_nonneg _), add_zero, Set.Icc_self, Set.mem_singleton_iff,
    mul_one] at this
  exact_mod_cast this

/-- For standard Cauchy summands, `n P(x ≤ S n ≤ x + h)` is at most a constant times `1 + h`. -/
example (X : ℕ → Ω → ℝ) (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) (cauchyMeasure 0 1) P) :
    ∃ C, ∀ (n : ℕ) (x h : ℝ), 0 ≤ h →
      n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Set.Icc x (x + h)} ≤ C * (1 + h) := by
  have hconv : TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - 0) / n) atTop
      id (fun _ ↦ P) (cauchyMeasure 0 1) := by
    have hX (i : ℕ) := (hlaw i).aemeasurable
    refine (tendstoInDistribution_iff_tendsto_charFun (by fun_prop) aemeasurable_id).2 fun t ↦
      tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    -- For `n ≠ 0`, the average `S n / n` is again standard Cauchy.
    have : NeZero n := ⟨hn⟩
    have havg := (hindep.precomp Fin.val_injective).hasLaw_average_cauchyMeasure
      fun i : Fin n ↦ hlaw i
    simp_rw [sub_zero, div_eq_inv_mul, Finset.sum_range]
    rw [Measure.map_id, ← havg.map_eq, Fintype.card_fin]
  obtain ⟨C, hC⟩ := hindep.exists_abs_mul_measureReal_Icc_le
    (fun i ↦ (hlaw i).identDistrib (hlaw 0)) (a := fun n ↦ n) (b := fun _ ↦ 0)
    (isStableLawWithIndex_one_cauchyMeasure 0 one_ne_zero).not_isDegenerate hconv
  exact ⟨C, fun n x h hh ↦ by simpa only [Nat.abs_cast] using hC n x h hh⟩

/-- For the simple random walk at time `100`, `√100 P(S 100 = 0)` lies between `0.795` and `0.796`.
The normal approximation gives `2 / √(2 π) ≈ 0.798`. -/
example {ξ : ℕ → Ω → ℤ} (h : IsSimpleRandomWalk P ξ) :
    √100 * P.real {ω | ∑ i ∈ Finset.range 100, ξ i ω = 0} ∈ Set.Ioo 0.795 0.796 := by
  have h0 := h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_div 50
  simp only [partialSum_apply] at h0
  have h10 : √(100 : ℝ) = 10 := by
    rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [measureReal_def, h0, h10, ENNReal.toReal_div, ENNReal.toReal_natCast,
    Nat.centralBinom_eq_two_mul_choose]
  norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial, Nat.factorial]

/-- The limit law must not be a point mass: for summands `X i = 0`, `(S n - 0) / n` converges in
distribution to `0`, while `n P(0 ≤ S n ≤ 0 + 0) = n` is unbounded. The summands are independent and
identically distributed. -/
example (X : ℕ → Ω → ℝ) (hX : ∀ i ω, X i ω = 0) :
    iIndepFun X P ∧ (∀ i, IdentDistrib (X i) (X 0) P P) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦ (∑ i ∈ Finset.range n, X i ω - 0) / n) atTop id
        (fun _ ↦ P) (Measure.dirac 0) ∧
      ¬ ∃ C, ∀ (n : ℕ) (x h : ℝ), 0 ≤ h →
        n * P.real {ω | ∑ i ∈ Finset.range n, X i ω ∈ Set.Icc x (x + h)} ≤ C * (1 + h) := by
  obtain rfl : X = fun _ _ ↦ 0 := funext₂ hX
  refine ⟨iIndepFun_of_ae_eq_const_outside_subsingleton Set.subsingleton_empty
    fun _ _ ↦ ⟨0, .rfl⟩, fun _ ↦ .refl aemeasurable_const, ?_, ?_⟩
  · refine (tendstoInDistribution_iff_tendsto_charFun (fun n ↦ by simp) aemeasurable_id).2
      fun t ↦ ?_
    simp [Measure.map_const]
  · rintro ⟨C, hC⟩
    obtain ⟨n, hn⟩ := exists_nat_gt C
    have := hC n 0 0 le_rfl
    simp only [Finset.sum_const_zero, add_zero, Set.Icc_self, Set.mem_singleton_iff,
      Set.ofPred_true, probReal_univ, mul_one] at this
    linarith

end TauCeti.Examples.LocalLimitUniformBound
