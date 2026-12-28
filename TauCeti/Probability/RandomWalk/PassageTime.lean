/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Dynamics.HittingTime
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import TauCeti.Probability.IndependentSeries.PartialSum
public import TauCeti.Probability.LocalLimit.MaximalSpan.Basic
public import TauCeti.Probability.RandomWalk.Simple
import TauCeti.Analysis.SpecialFunctions.Complex.OneSubSqrt
import TauCeti.MeasureTheory.Measure.NatCast
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability
import TauCeti.Probability.Process.HittingTime.Basic
import TauCeti.Probability.Process.PathLaw.Filtration
import TauCeti.Probability.RandomWalk.Endpoints
import TauCeti.Probability.RandomWalk.FirstHit
import TauCeti.Probability.RandomWalk.HittingTime

/-!
# Passage times of the simple random walk

Let `Tₙ` be the first time at which the simple random walk started at `0` is at the level `n ∈ ℕ`.
It is written `Function.hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0`, a value in `ℕ ∪ {∞}`, and
`.untopD 0` turns it into a natural number.

By the hitting-time theorem `m · P(Tₙ = m) = n · P(Sₘ = n)`, so that `P(Tₙ = n + 2 j)` is
`n / (n + 2 j)` times a binomial probability. By the decomposition of a path at its first visits to
`1, 2, …, n`, the law of `Tₙ` is the `n`-fold convolution power of the law of `T₁`. After a first
step up the level `1` is reached, and after a first step down it is two levels away, so the
generating function `G` of `T₁` satisfies `G(z) = z (1 + G(z)²) / 2`. At `z = 1` this gives
`G(1) = 1`: the level `1`, and with it every level, is reached almost surely.

## Main results

Each theorem is in the namespace `TauCeti.Probability.IsSimpleRandomWalk`.

* `natCast_mul_measure_hittingAfter_natCast_eq`,
  `natCast_mul_measureReal_hittingAfter_natCast_eq`: the hitting-time theorem.
* `measureReal_hittingAfter_natCast_eq_add_two_mul`, `measure_hittingAfter_natCast_eq_eq_zero`: the
  law of `Tₙ`.
* `ae_hittingAfter_singleton_ne_top`: the walk visits every `x : ℤ` almost surely.
* `measureReal_untopD_hittingAfter_singleton_eq`: `.untopD 0` does not change `P(Tₙ = m)`.
* `map_untopD_hittingAfter_natCast`, `identDistrib_sum_range_untopD_hittingAfter`: `Tₙ` is
  distributed as a sum of `n` independent copies of `T₁`.
* `integral_pow_untopD_hittingAfter_one`: the generating function of `T₁` is
  `(1 - √(1 - z²)) / z` on the closed unit disc of `ℂ`.
* `hasMaximalSpan_map_untopD_hittingAfter`: for `n ≥ 1` the law of `Tₙ` has maximal span `2`.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press, 2019,
  §4.9 for the law of the passage times, and Example 3.8.5, p. 190, for the decomposition into
  independent copies.
* R. van der Hofstad, *Random Graphs and Complex Networks*, Volume 1, Theorem 3.14, for the
  hitting-time theorem.
-/

public section

open Finset Function MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace TauCeti.Probability.IsSimpleRandomWalk

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → ℤ}

/-- The negated steps are at least `-1` almost surely. -/
private theorem ae_neg_one_le_neg (h : IsSimpleRandomWalk P ξ) (i : ℕ) :
    ∀ᵐ ω ∂P, -1 ≤ (-ξ) i ω := by
  filter_upwards [(h.hasLaw i).ae_eq_one_or_eq_neg_one_of_signLaw] with ω hω
  simp only [Pi.neg_apply]
  omega

/-- The negated steps are identically distributed. -/
private theorem identDistrib_neg (h : IsSimpleRandomWalk P ξ) (i : ℕ) :
    IdentDistrib ((-ξ) i) ((-ξ) 0) P P :=
  (h.neg.hasLaw i).identDistrib (h.neg.hasLaw 0)

/-- The passage time to `n` equals `m` exactly when the walk started at `n` with the negated steps
first hits `0` at time `m`. -/
private theorem setOf_hittingAfter_ae_eq (h : IsSimpleRandomWalk P ξ) (n m : ℕ) :
    {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} =ᵐ[P]
      {ω | (∀ s < m, 0 < (n : ℤ) + ∑ i ∈ range s, (-ξ) i ω) ∧
        (n : ℤ) + ∑ i ∈ range m, (-ξ) i ω = 0} := by
  refine Filter.eventuallyEqSet_iff.2 ?_
  filter_upwards [ae_all_iff.2 h.ae_neg_one_le_neg] with ω hω
  have hsum (s : ℕ) : ∑ i ∈ range s, (-ξ) i ω = -partialSum ξ s ω := by
    simp [partialSum_apply]
  rw [hittingAfter_singleton_eq_iff_of_le_succ (by simp)]
  · simp only [zero_le, true_and, Set.mem_Ico, and_comm (a := partialSum ξ m ω = n), hsum,
      ← sub_eq_add_neg, sub_pos, sub_eq_zero, eq_comm (a := (n : ℤ))]
  · intro i _
    have := hω i
    rw [partialSum_succ, Order.succ_eq_add_one]
    simp only [Pi.neg_apply] at this
    omega

/-- **The hitting-time theorem for the simple random walk.** For all `n, m ∈ ℕ`, `m` times the
probability that the walk is at `n` for the first time at time `m` equals `n` times the probability
that it is at `n` at time `m`. -/
theorem natCast_mul_measure_hittingAfter_natCast_eq (h : IsSimpleRandomWalk P ξ) (n m : ℕ) :
    (m : ℝ≥0∞) * P {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} =
      n * P {ω | partialSum ξ m ω = n} := by
  rw [measure_congr (h.setOf_hittingAfter_ae_eq n m),
    natCast_mul_measure_firstHit_eq h.neg.indep h.identDistrib_neg
      (h.ae_neg_one_le_neg 0)]
  congr 3 with ω
  simp only [partialSum_apply, Pi.neg_apply, sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero,
    eq_comm (a := (n : ℤ))]

/-- **The hitting-time theorem for the simple random walk**, with real-valued probabilities. -/
theorem natCast_mul_measureReal_hittingAfter_natCast_eq (h : IsSimpleRandomWalk P ξ) (n m : ℕ) :
    (m : ℝ) * P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} =
      n * P.real {ω | partialSum ξ m ω = n} := by
  simpa [measureReal_def] using
    congrArg ENNReal.toReal (h.natCast_mul_measure_hittingAfter_natCast_eq n m)

/-- The passage time to `n` takes no finite value outside `{n, n + 2, n + 4, …}`: it is at least
`n` and has the parity of `n`. -/
theorem measure_hittingAfter_natCast_eq_eq_zero (h : IsSimpleRandomWalk P ξ) {n m : ℕ}
    (hnm : ∀ j, m ≠ n + 2 * j) :
    P {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} = 0 := by
  have hzero : P {ω | partialSum ξ m ω = n} = 0 := by
    rw [h.measure_partialSum_eq, ite_eq_right]
    rintro ⟨hle, heven⟩
    rw [Nat.abs_cast, Nat.cast_le] at hle
    rw [Int.even_iff] at heven
    exact hnm ((m - n) / 2) (by omega)
  refine measure_mono_null (fun ω hω ↦ ?_) hzero
  rw [Set.mem_ofPred_eq, Nat.cast_withTop, hittingAfter_eq_iff] at hω
  exact Set.mem_singleton_iff.1 hω.2.1

/-- **The law of the passage times.** For `n ≥ 1`, the walk first reaches `n` at time `n + 2 j` with
probability `n / (n + 2 j) · C(n + 2 j, j) / 2 ^ (n + 2 j)`. For `n = 0` the passage time is `0`,
and the formula fails at `j = 0`, where `n / (n + 2 j)` is `0` in Lean. -/
theorem measureReal_hittingAfter_natCast_eq_add_two_mul (h : IsSimpleRandomWalk P ξ) {n : ℕ}
    (hn : n ≠ 0) (j : ℕ) :
    P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = (n + 2 * j : ℕ)} =
      n / (n + 2 * j) * ((n + 2 * j).choose j / 2 ^ (n + 2 * j)) := by
  have hbin : P.real {ω | partialSum ξ (n + 2 * j) ω = n} =
      (n + 2 * j).choose j / 2 ^ (n + 2 * j) := by
    have := h.measure_partialSum_eq_sub_two_mul (n + 2 * j) j
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_two, add_sub_cancel_right] at this
    rw [measureReal_def, this]
    simp
  have key := h.natCast_mul_measureReal_hittingAfter_natCast_eq n (n + 2 * j)
  rw [hbin, Nat.cast_add, Nat.cast_mul, Nat.cast_two] at key
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity), mul_comm, key]

/-- The passage time to `0` is `0`. -/
private theorem measure_hittingAfter_zero_eq (h : IsSimpleRandomWalk P ξ) (m : ℕ) :
    P {ω | hittingAfter (partialSum ξ · ω) {((0 : ℕ) : ℤ)} 0 = m} = if m = 0 then 1 else 0 := by
  have := (h.hasLaw 0).isProbabilityMeasure
  have hzero (ω : Ω) : hittingAfter (partialSum ξ · ω) {((0 : ℕ) : ℤ)} 0 = (0 : ℕ) :=
    (hittingAfter_eq_start (by simp)).trans (Nat.cast_withTop 0).symm
  simp only [hzero, Nat.cast_inj, eq_comm (a := 0)]
  split_ifs with hm <;> simp [hm]

/-- The formula for the law of `Tₙ` at `n + 2 (i + 1)` also holds for `n = 0`, where both sides
vanish. -/
private theorem measureReal_hittingAfter_natCast_eq_add_two_mul_add_one
    (h : IsSimpleRandomWalk P ξ) (n i : ℕ) :
    P.real {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = (n + 2 * (i + 1) : ℕ)} =
      n / (n + 2 * (i + 1 : ℕ)) *
        ((n + 2 * (i + 1)).choose (i + 1) / 2 ^ (n + 2 * (i + 1))) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [measureReal_def, h.measure_hittingAfter_zero_eq, ite_eq_right (by omega)]
    simp
  · exact h.measureReal_hittingAfter_natCast_eq_add_two_mul hn (i + 1)

/-- **First-step decomposition**: `P(Tₙ₊₁ = m + 1) = (P(Tₙ = m) + P(Tₙ₊₂ = m)) / 2` for all
`n, m ∈ ℕ`. The level `n + 1` is `n` levels away after a first step up, and `n + 2` levels away
after a first step down. For `n = 0` the first term is the indicator of `m = 0`, since `T₀ = 0`. -/
theorem measure_hittingAfter_add_one_eq_add_one (h : IsSimpleRandomWalk P ξ) (n m : ℕ) :
    P {ω | hittingAfter (partialSum ξ · ω) {((n + 1 : ℕ) : ℤ)} 0 = (m + 1 : ℕ)} =
      2⁻¹ * (P {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} +
        P {ω | hittingAfter (partialSum ξ · ω) {((n + 2 : ℕ) : ℤ)} 0 = m}) := by
  have := (h.hasLaw 0).isProbabilityMeasure
  -- Both sides are finite, and they are compared through the binomial formula.
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_inv,
    ENNReal.toReal_ofNat]
  obtain ⟨j, rfl⟩ | hodd := em (∃ j, m = n + 2 * j)
  · have h₁ := h.measureReal_hittingAfter_natCast_eq_add_two_mul n.succ_ne_zero j
    rw [measureReal_def, Nat.succ_eq_add_one, show n + 1 + 2 * j = n + 2 * j + 1 by ring] at h₁
    rw [h₁]
    cases j with
    | zero =>
      rw [h.measure_hittingAfter_natCast_eq_eq_zero (n := n + 2) (m := n + 2 * 0) (by omega)]
      rcases eq_or_ne n 0 with rfl | hn
      · rw [h.measure_hittingAfter_zero_eq]
        norm_num
      · have h₀ := h.measureReal_hittingAfter_natCast_eq_add_two_mul hn 0
        rw [measureReal_def] at h₀
        rw [h₀]
        push_cast
        simp only [mul_zero, add_zero, Nat.choose_zero_right, ENNReal.toReal_zero, pow_succ]
        field_simp
    | succ i =>
      have h₀ := h.measureReal_hittingAfter_natCast_eq_add_two_mul_add_one n i
      have h₂ := h.measureReal_hittingAfter_natCast_eq_add_two_mul (n + 1).succ_ne_zero i
      rw [measureReal_def] at h₀
      rw [measureReal_def, Nat.succ_eq_add_one, show n + 1 + 1 + 2 * i = n + 2 * (i + 1) by ring,
        show n + 1 + 1 = n + 2 by ring] at h₂
      rw [h₀, h₂]
      -- `A` and `B` are consecutive binomial coefficients, with `(i + 1) B = (n + i + 2) A`.
      have hAB : ((n + 2 * (i + 1)).choose (i + 1) : ℝ) * (i + 1) =
          (n + 2 * (i + 1)).choose i * (n + i + 2) := by
        have := Nat.choose_succ_right_eq (n + 2 * (i + 1)) i
        rw [show n + 2 * (i + 1) - i = n + i + 2 by omega] at this
        exact_mod_cast this
      rw [Nat.choose_succ_succ', pow_succ]
      push_cast
      generalize ((n + 2 * (i + 1)).choose (i + 1) : ℝ) = B at *
      generalize ((n + 2 * (i + 1)).choose i : ℝ) = A at *
      field_simp
      linear_combination (2 * n + 4 * i + 4 : ℝ) * hAB
  · rw [h.measure_hittingAfter_natCast_eq_eq_zero fun j hj ↦ hodd ⟨j, by omega⟩,
      h.measure_hittingAfter_natCast_eq_eq_zero fun j hj ↦ hodd ⟨j, hj⟩,
      h.measure_hittingAfter_natCast_eq_eq_zero fun j hj ↦ hodd ⟨j + 1, by omega⟩]
    simp

/-- The first-step decomposition as an identity between laws. -/
private theorem eq_smul_dirac_add_map (h : IsSimpleRandomWalk P ξ) {ν : Measure ℕ}
    (hν : ∀ m : ℕ, ν {m} = P {ω | hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0 = m})
    (hν₂ : ∀ m : ℕ, ν.convolutionPower 2 {m} =
      P {ω | hittingAfter (partialSum ξ · ω) {(2 : ℤ)} 0 = m}) :
    ν = (2⁻¹ : ℝ≥0∞) • (Measure.dirac 1 + (ν.convolutionPower 2).map (· + 1)) := by
  refine Measure.ext_of_singleton fun m ↦ ?_
  rw [hν, smul_apply, add_apply, smul_eq_mul,
    Measure.map_apply (by fun_prop) (measurableSet_singleton m)]
  cases m with
  | zero =>
    have h₁ := h.measure_hittingAfter_natCast_eq_eq_zero (n := 1) (m := 0) (by omega)
    rw [Nat.cast_one] at h₁
    have hpre : (· + 1) ⁻¹' {0} = (∅ : Set ℕ) := by ext; simp
    simp only [h₁, hpre, measure_empty, add_zero]
    simp
  | succ m =>
    have hstep := h.measure_hittingAfter_add_one_eq_add_one 0 m
    rw [h.measure_hittingAfter_zero_eq, zero_add, zero_add, Nat.cast_one, Nat.cast_two,
      ← hν₂] at hstep
    rw [hstep]
    have hpre : (· + 1) ⁻¹' {m + 1} = {m} := by ext; simp
    simp [hpre, Set.indicator]

/-- If `ν` is the law of `T₁` on `ℕ`, then the atoms of `Tₙ` are those of the `n`-fold convolution
power of `ν`. -/
private theorem measure_eq_convolutionPower (h : IsSimpleRandomWalk P ξ) {ν : Measure ℕ}
    (hν : ∀ m : ℕ, ν {m} = P {ω | hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0 = m}) (n m : ℕ) :
    P {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} = ν.convolutionPower n {m} := by
  rw [measure_congr (h.setOf_hittingAfter_ae_eq n m)]
  refine (h.neg.indep.convolutionPower_singleton_eq_measure_firstHit h.identDistrib_neg
    (h.ae_neg_one_le_neg 0) (fun t ↦ ?_) n m).symm
  have h₁ := measure_congr (h.setOf_hittingAfter_ae_eq 1 t)
  rw [Nat.cast_one] at h₁
  rw [hν, h₁]

/-- The first visit to `s` at or after time `k` is almost everywhere measurable. -/
theorem aemeasurable_hittingAfter (h : IsSimpleRandomWalk P ξ) (s : Set ℤ) (k : ℕ) :
    AEMeasurable (fun ω ↦ hittingAfter (partialSum ξ · ω) s k) P :=
  (measurable_hittingAfter_coord .of_discrete k).comp_aemeasurable
    (.of_eval h.aemeasurable_partialSum)

/-- The first visit to `s` at or after time `k`, with the value `d` in place of `⊤`, is almost
everywhere measurable. -/
theorem aemeasurable_untopD_hittingAfter (h : IsSimpleRandomWalk P ξ) (s : Set ℤ) (k d : ℕ) :
    AEMeasurable (fun ω ↦ (hittingAfter (partialSum ξ · ω) s k).untopD d) P :=
  (WithTop.measurable_untopD d).comp_aemeasurable (h.aemeasurable_hittingAfter s k)

/-- The law on `ℕ` of the passage time to `1`, as a finite measure. -/
private theorem exists_law_one (h : IsSimpleRandomWalk P ξ) :
    ∃ ν : Measure ℕ, IsFiniteMeasure ν ∧
      ∀ m : ℕ, ν {m} = P {ω | hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0 = m} := by
  have := (h.hasLaw 0).isProbabilityMeasure
  have hT := h.aemeasurable_hittingAfter {1} 0
  refine ⟨(P.map fun ω ↦ hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0).comap
    ((↑) : ℕ → WithTop ℕ), inferInstance, fun m ↦ ?_⟩
  rw [Measure.comap_apply _ Nat.cast_injective (fun _ _ ↦ .of_discrete) _ .of_discrete,
    Measure.map_apply_of_aemeasurable hT .of_discrete, Set.image_singleton]
  simp only [Set.preimage, Set.mem_singleton_iff]

/-- A measure on `ℕ` with the atoms of the passage time to `1` is finite. -/
private theorem isFiniteMeasure_of_singleton_eq (h : IsSimpleRandomWalk P ξ) {ν : Measure ℕ}
    (hν : ∀ m : ℕ, ν {m} = P {ω | hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0 = m}) :
    IsFiniteMeasure ν := by
  obtain ⟨ν', _, hν'⟩ := h.exists_law_one
  rwa [Measure.ext_of_singleton fun m ↦ (hν m).trans (hν' m).symm]

/-- The quadratic equation for the generating function of the passage time to `1`. -/
private theorem integral_pow_eq (h : IsSimpleRandomWalk P ξ) {ν : Measure ℕ}
    (hν : ∀ m : ℕ, ν {m} = P {ω | hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0 = m})
    {𝕜 : Type*} [RCLike 𝕜] {z : 𝕜} (hz : ‖z‖ ≤ 1) :
    ∫ k, z ^ k ∂ν = z * (1 + (∫ k, z ^ k ∂ν) ^ 2) / 2 := by
  have := h.isFiniteMeasure_of_singleton_eq hν
  have hint (ρ : Measure ℕ) [IsFiniteMeasure ρ] : Integrable (fun k : ℕ ↦ z ^ k) ρ :=
    integrable_pow_of_norm_le_one aemeasurable_id' hz
  conv_lhs => rw [h.eq_smul_dirac_add_map hν fun m ↦
    (h.measure_eq_convolutionPower hν 2 m).symm]
  rw [integral_smul_measure, integral_add_measure (hint _) (hint _), integral_dirac,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [fun k : ℕ ↦ pow_succ z k, integral_mul_const,
    Measure.integral_pow_convolutionPower ν 2 z, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    RCLike.real_smul_eq_coe_mul, pow_zero]
  push_cast
  ring

/-- A measure on `ℕ` with the atoms of the passage time to `1` has mass `1`: its generating function
at `1` solves `G = (1 + G²) / 2`. -/
private theorem isProbabilityMeasure_of_singleton_eq (h : IsSimpleRandomWalk P ξ) {ν : Measure ℕ}
    (hν : ∀ m : ℕ, ν {m} = P {ω | hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0 = m}) :
    IsProbabilityMeasure ν := by
  have hmass := h.integral_pow_eq hν (z := (1 : ℝ)) (by simp)
  simp only [one_pow, integral_const, smul_eq_mul, mul_one, one_mul] at hmass
  have hone : ν.real Set.univ = 1 := by nlinarith [sq_nonneg (ν.real Set.univ - 1)]
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at hone
  exact ⟨hone⟩

/-- The law of the passage time to `n` on `ℕ ∪ {∞}` is carried by `ℕ`, and is there the `n`-fold
convolution power of the law of the passage time to `1`. -/
private theorem map_hittingAfter_eq (h : IsSimpleRandomWalk P ξ) {ν : Measure ℕ}
    (hν : ∀ m : ℕ, ν {m} = P {ω | hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0 = m}) (n : ℕ) :
    P.map (fun ω ↦ hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0) =
      (ν.convolutionPower n).map ((↑) : ℕ → WithTop ℕ) := by
  have := (h.hasLaw 0).isProbabilityMeasure
  have := h.isProbabilityMeasure_of_singleton_eq hν
  have hT := h.aemeasurable_hittingAfter {(n : ℤ)} 0
  refine Measure.ext_of_singleton_of_ne ⊤ fun x hx ↦ ?_
  obtain ⟨m, rfl⟩ := WithTop.ne_top_iff_exists.1 hx
  rw [Measure.map_apply_of_aemeasurable hT (measurableSet_singleton _), ← Nat.cast_withTop,
    Measure.map_natCast_singleton]
  simp only [Set.preimage, Set.mem_singleton_iff]
  exact h.measure_eq_convolutionPower hν n m

/-- The simple random walk visits every `x : ℤ` almost surely. -/
theorem ae_hittingAfter_singleton_ne_top (h : IsSimpleRandomWalk P ξ) (x : ℤ) :
    ∀ᵐ ω ∂P, hittingAfter (partialSum ξ · ω) {x} 0 ≠ ⊤ := by
  have hnat {ζ : ℕ → Ω → ℤ} (hζ : IsSimpleRandomWalk P ζ) (n : ℕ) :
      ∀ᵐ ω ∂P, hittingAfter (partialSum ζ · ω) {(n : ℤ)} 0 ≠ ⊤ := by
    obtain ⟨ν, _, hν⟩ := hζ.exists_law_one
    refine ae_of_ae_map (hζ.aemeasurable_hittingAfter _ 0) (p := fun x ↦ x ≠ ⊤) ?_
    rw [hζ.map_hittingAfter_eq hν, ae_map_iff (by fun_prop) .of_discrete]
    exact ae_of_all _ fun m ↦ WithTop.natCast_ne_top m
  obtain ⟨n, rfl | rfl⟩ := x.eq_nat_or_neg
  · exact hnat h n
  -- The walk visits `-n` when the reflected walk visits `n`.
  · filter_upwards [hnat h.neg n] with ω hω
    rw [← congrFun (neg_injective.hittingAfter_singleton (partialSum ξ) (-n) 0) ω, neg_neg]
    simpa only [partialSum_neg, Pi.neg_apply] using hω

/-- `map_hittingAfter_eq` for the passage time as a natural number. -/
private theorem map_untopD_eq (h : IsSimpleRandomWalk P ξ) {ν : Measure ℕ}
    (hν : ∀ m : ℕ, ν {m} = P {ω | hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0 = m}) (n : ℕ) :
    P.map (fun ω ↦ (hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0) =
      ν.convolutionPower n := by
  have hT := h.aemeasurable_hittingAfter {(n : ℤ)} 0
  have hcomp := AEMeasurable.map_map_of_aemeasurable
    (WithTop.measurable_untopD (0 : ℕ)).aemeasurable hT
  rw [Function.comp_def] at hcomp
  rw [← hcomp, h.map_hittingAfter_eq hν,
    Measure.map_map (WithTop.measurable_untopD 0) (by fun_prop)]
  have hid : (fun x : WithTop ℕ ↦ x.untopD 0) ∘ ((↑) : ℕ → WithTop ℕ) = id :=
    funext fun m ↦ by rw [Function.comp_apply, Nat.cast_withTop, WithTop.untopD_coe, id]
  rw [hid, Measure.map_id]

/-- The natural-number version of the passage time to `x : ℤ`, which is `0` if `x` is never reached,
is equal to `m` with the same probability as the passage time itself, also for `m = 0`. -/
theorem measureReal_untopD_hittingAfter_singleton_eq (h : IsSimpleRandomWalk P ξ) (x : ℤ) (m : ℕ) :
    P.real {ω | (hittingAfter (partialSum ξ · ω) {x} 0).untopD 0 = m} =
      P.real {ω | hittingAfter (partialSum ξ · ω) {x} 0 = m} := by
  refine measureReal_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [h.ae_hittingAfter_singleton_ne_top x] with ω hω
  simp [WithTop.untopD_eq_iff, hω]

/-- The law of the passage time to `n` is the `n`-fold convolution power of the law of the passage
time to `1`. -/
theorem map_untopD_hittingAfter_natCast (h : IsSimpleRandomWalk P ξ) (n : ℕ) :
    P.map (fun ω ↦ (hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0) =
      (P.map fun ω ↦ (hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0).untopD 0).convolutionPower
        n := by
  obtain ⟨ν, _, hν⟩ := h.exists_law_one
  have h₁ := h.map_untopD_eq hν 1
  rw [Measure.convolutionPower_one, Nat.cast_one] at h₁
  rw [h.map_untopD_eq hν, h₁]

/-- The atoms of the law on `ℕ` of the passage time to `n`. -/
theorem map_untopD_hittingAfter_natCast_singleton (h : IsSimpleRandomWalk P ξ) (n m : ℕ) :
    P.map (fun ω ↦ (hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0) {m} =
      P {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} := by
  obtain ⟨ν, _, hν⟩ := h.exists_law_one
  rw [h.map_untopD_eq hν, h.measure_eq_convolutionPower hν]

/-- **The passage time to `n` is distributed as the sum of `n` independent copies of the passage
time to `1`.** The copies `X 0, …, X (n - 1)` may live on another probability space. -/
theorem identDistrib_sum_range_untopD_hittingAfter (h : IsSimpleRandomWalk P ξ) {Ω' : Type*}
    [MeasurableSpace Ω'] {P' : Measure Ω'} {X : ℕ → Ω' → ℕ} (hX : iIndepFun X P')
    (hident : ∀ i, IdentDistrib (X i)
      (fun ω ↦ (hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0).untopD 0) P' P) (n : ℕ) :
    IdentDistrib (fun ω ↦ ∑ i ∈ range n, X i ω)
      (fun ω ↦ (hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0) P' P where
  aemeasurable_fst := by
    have (i : ℕ) : AEMeasurable (X i) P' := (hident i).aemeasurable_fst
    fun_prop
  aemeasurable_snd := h.aemeasurable_untopD_hittingAfter {(n : ℤ)} 0 0
  map_eq := by
    have hsum := (hX.hasLaw_finset_sum_convolutionPower
      (fun i ↦ ⟨(hident i).aemeasurable_fst, (hident i).map_eq⟩) (range n)).map_eq
    rw [card_range, ← h.map_untopD_hittingAfter_natCast, Finset.sum_fn] at hsum
    exact hsum

/-- **The generating function of the passage time `T₁` to `1`**: for complex `‖z‖ ≤ 1`,
`E[z ^ T₁] = (1 - √(1 - z²)) / z`, with the principal square root. At `z = 0` both sides are `0`. -/
theorem integral_pow_untopD_hittingAfter_one (h : IsSimpleRandomWalk P ξ) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    ∫ ω, z ^ (hittingAfter (partialSum ξ · ω) {(1 : ℤ)} 0).untopD 0 ∂P =
      (1 - Complex.sqrt (1 - z ^ 2)) / z := by
  obtain ⟨ν, _, hν⟩ := h.exists_law_one
  have := h.isProbabilityMeasure_of_singleton_eq hν
  have h₁ := h.map_untopD_eq hν 1
  rw [Measure.convolutionPower_one, Nat.cast_one] at h₁
  rw [← integral_map (h.aemeasurable_untopD_hittingAfter {1} 0 0) (f := fun k ↦ z ^ k)
    (by fun_prop), h₁]
  exact Complex.eq_one_sub_sqrt_div_of_eq_mul_one_add_sq_div_two hz
    (norm_integral_pow_le_one (fun k ↦ k) hz) (h.integral_pow_eq hν hz)

/-- For `n ≥ 1` the law of the passage time to `n` has maximal span `2` on `n + 2ℤ`. For `n = 0` the
law is the point mass at `0`, which has no maximal span. -/
theorem hasMaximalSpan_map_untopD_hittingAfter (h : IsSimpleRandomWalk P ξ) {n : ℕ} (hn : n ≠ 0) :
    ((P.map fun ω ↦ (hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0).map
      ((↑) : ℕ → ℤ)).HasMaximalSpan n 2 := by
  have hatom (m : ℕ) : ((P.map fun ω ↦ (hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0).untopD 0).map
      ((↑) : ℕ → ℤ)) {(m : ℤ)} = P {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = m} := by
    rw [Measure.map_natCast_singleton, h.map_untopD_hittingAfter_natCast_singleton]
  have hne (j : ℕ) : P {ω | hittingAfter (partialSum ξ · ω) {(n : ℤ)} 0 = (n + 2 * j : ℕ)} ≠ 0 := by
    intro h0
    have hreal := h.measureReal_hittingAfter_natCast_eq_add_two_mul hn j
    rw [measureReal_def, h0, ENNReal.toReal_zero] at hreal
    have : 0 < (n + 2 * j).choose j := Nat.choose_pos (by omega)
    have : (0 : ℝ) < n / (n + 2 * j) * ((n + 2 * j).choose j / 2 ^ (n + 2 * j)) := by positivity
    linarith
  rw [Measure.hasMaximalSpan_iff_exists_measure_singleton_ne_zero]
  refine ⟨two_pos, fun k hk ↦ ?_, fun b l hl ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := ae_iff_of_countable.1
      (ae_map_mem_range (f := (Nat.cast : ℕ → ℤ)) .of_discrete .of_discrete) k hk
    rw [hatom] at hk
    by_contra hdvd
    exact hk (h.measure_hittingAfter_natCast_eq_eq_zero fun j hj ↦ hdvd ⟨j, by omega⟩)
  · by_contra! H
    have h₀ := H (n + 2 * 0 : ℕ) (by rw [hatom]; exact hne 0)
    have h₁ := H (n + 2 * 1 : ℕ) (by rw [hatom]; exact hne 1)
    have h₂ : (l : ℤ) ∣ 2 := by
      convert dvd_sub h₁ h₀ using 1
      push_cast
      ring
    have := Int.le_of_dvd two_pos h₂
    omega

end TauCeti.Probability.IsSimpleRandomWalk
