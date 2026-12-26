/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.CentralLimitTheorem
public import TauCeti.Probability.InfinitelyDivisible.DomainOfAttraction.Norming
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Stable.Classification
import TauCeti.Probability.Distributions.Stable.Levy
import TauCeti.Probability.LocalLimit.Stable.PassageTime

/-!
# Norming constants: examples

For independent identically distributed summands whose normalized sums `(S n - b n) / a n`, with
`a n > 0` for all sufficiently large `n`, converge in distribution to a stable law with index `α`,
`ProbabilityTheory.iIndepFun.exists_isRegularlyVarying_zero_norming` writes
`a n = n ^ (1 / α) L(n)` for `n ≥ 1`, with `L` slowly varying. The examples are the following.

* Summands with variance `σ² > 0` have the norming constants `σ √n` for the limit `N(0, 1)`, so
  `α = 2` and `L = σ`.
* Standard Cauchy summands have the norming constants `n` for the standard Cauchy limit, so `α = 1`
  and `L = 1`.
* The first time at which the simple random walk is at the level `n` is distributed as a sum of `n`
  independent copies of the first time at which it is at `1`. It has the norming constants `n²` for
  the Lévy limit, so `α = 1 / 2` and `L = 1`.
* A power `n ^ γ` can only be a sequence of norming constants for a stable law with index `α` when
  `γ = 1 / α`.
* The form `a n = n ^ (1 / α) L(n)` fails at `n = 0` when `a 0 ≠ 0`.
-/

open MeasureTheory ProbabilityTheory TauCeti Filter
open scoped Topology

namespace TauCeti.Examples.Norming

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- For summands with nonzero variance `σ²` (so with a finite second moment, as `Var` is zero
otherwise), the normalized sums
`(S n - n E[X 0]) / (√n σ)` converge in distribution to `N(0, 1)`. -/
example (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hvar : Var[X 0; P] ≠ 0) :
    TendstoInDistribution
      (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - n * P[X 0]) / (√n * √Var[X 0; P])) atTop id
      (fun _ ↦ P) (gaussianReal 0 1) := by
  have hX : MemLp (X 0) 2 P :=
    memLp_two_of_variance_ne_zero (hident 0).aemeasurable_fst.aestronglyMeasurable hvar
  have hσ : 0 < √Var[X 0; P] := Real.sqrt_pos.2 ((variance_nonneg _ _).lt_of_ne' hvar)
  have hY : HasLaw (fun y ↦ √Var[X 0; P] * y) (gaussianReal 0 Var[X 0; P].toNNReal)
      (gaussianReal 0 1) :=
    ⟨by fun_prop, Probability.gaussianReal_zero_one_map_const_mul _ (by
      rw [Real.sq_sqrt (variance_nonneg _ _), Real.coe_toNNReal _ (variance_nonneg _ _)])⟩
  have h := (tendstoInDistribution_inv_sqrt_mul_sum_sub hY hX hindep hident).continuous_comp
    (continuous_id.div_const √Var[X 0; P])
  convert h using 2
  · ext ω
    simp only [Function.comp_apply, id_eq]
    ring
  · ext y
    simp [mul_div_cancel_left₀ y hσ.ne']

/-- With norming constants `√n σ`, the slowly varying factor is the constant `σ`. -/
example {σ : ℝ} (hσ : 0 < σ) :
    IsRegularlyVarying 0 (fun _ ↦ σ) ∧ ∀ n : ℕ, √n * σ = (n : ℝ) ^ (2 : ℝ)⁻¹ * σ :=
  ⟨isRegularlyVarying_const hσ, fun n ↦ by
    rw [Real.sqrt_eq_rpow, one_div]⟩

/-- For standard Cauchy summands, `S n / n` converges in distribution to the standard Cauchy law,
which is stable with index `1`; the norming constants are `n = n ^ (1 / 1) * 1`. -/
example (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX : P.map (X 0) = cauchyMeasure 0 1) :
    TendstoInDistribution (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - 0) / n) atTop id
      (fun _ ↦ P) (cauchyMeasure 0 1) := by
  refine (hindep.tendstoInDistribution_sum_range_sub_div_iff (b := 0) hident).2
    fun t ↦ tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp only [hX, Probability.charFun_cauchyMeasure, ← Complex.exp_natCast_mul, abs_div,
    Nat.abs_cast, ← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  simp

/-- For the passage times `T n` of the simple random walk, `T n / n²` converges in distribution to
a random variable `Z` with the Lévy law, which is stable with index `1 / 2`, and
`n² = n ^ (1 / (1 / 2)) * 1`. -/
example {ξ : ℕ → Ω → ℤ} (h : Probability.IsSimpleRandomWalk P ξ) {Z : Ω → ℝ}
    (hZ : HasLaw Z (Probability.levyMeasure 0 1) P) :
    IsStableLawWithIndex 2⁻¹ (P.map Z) ∧
      TendstoInDistribution (fun (n : ℕ) ω ↦
        (((Function.hittingAfter (Probability.partialSum ξ · ω) {(n : ℤ)} 0).untopD 0 : ℕ) : ℝ) /
          (n : ℝ) ^ 2) atTop Z (fun _ ↦ P) P ∧
      ∀ n : ℕ, (n : ℝ) ^ 2 = (n : ℝ) ^ (2⁻¹ : ℝ)⁻¹ * 1 := by
  refine ⟨?_, h.tendstoInDistribution_hittingAfter_div_sq hZ, fun n ↦ by simp⟩
  have hstable : Probability.stableMeasure 2⁻¹ 1 1 1 = Probability.levyMeasure 0 1 := by simp
  rw [hZ.map_eq, ← hstable]
  exact Probability.isStableLawWithIndex_stableMeasure (by norm_num) (by norm_num) one_pos 1

/-- A power `n ^ γ` is a sequence of norming constants for a stable law with index `α` only when
`γ = 1 / α`. In particular `n ^ γ` with `γ ≠ 1 / 2` never gives a nondegenerate normal limit. -/
example {ν : Measure ℝ} [IsProbabilityMeasure ν] {α γ : ℝ} {b : ℕ → ℝ} (hindep : iIndepFun X P)
    (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (hν : IsStableLawWithIndex α ν)
    (hconv : TendstoInDistribution
      (fun n ω ↦ (∑ i ∈ Finset.range n, X i ω - b n) / (n : ℝ) ^ γ) atTop id (fun _ ↦ P) ν) :
    γ = α⁻¹ := by
  have ha : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ γ := (eventually_gt_atTop 0).mono fun n hn ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.2 hn) γ
  -- The ratio of the constants at `2 n` and `n` is `2 ^ γ`.
  have hratio : Tendsto (fun n : ℕ ↦ ((2 * n : ℕ) : ℝ) / n) atTop (𝓝 2) :=
    tendsto_const_nhds.congr' <| (eventually_gt_atTop 0).mono fun n hn ↦ by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      push_cast
      field_simp
  have hlim : Tendsto (fun n : ℕ ↦ ((2 * n : ℕ) : ℝ) ^ γ / (n : ℝ) ^ γ) atTop (𝓝 (2 ^ γ)) :=
    (hratio.rpow_const (Or.inl two_ne_zero)).congr fun n ↦
      Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) γ
  have := tendsto_nhds_unique hlim (hindep.tendsto_norming_div hident ha hν hconv tendsto_id hratio)
  exact (Real.rpow_right_inj two_pos (by norm_num)).1 this

/-- The form `a n = n ^ (1 / α) L(n)` fails at `n = 0` when `a 0 ≠ 0`. -/
example {α : ℝ} (hα : α ≠ 0) {a : ℕ → ℝ} (ha : a 0 ≠ 0) :
    ¬ ∃ L : ℝ → ℝ, ∀ n : ℕ, a n = (n : ℝ) ^ α⁻¹ * L n :=
  fun ⟨L, hL⟩ ↦ ha (by simpa [Real.zero_rpow (inv_ne_zero hα)] using hL 0)

end TauCeti.Examples.Norming
