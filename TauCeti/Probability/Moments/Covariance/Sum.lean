/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import TauCeti.Data.ENNReal.Holder

/-!
# Bounds between covariances and variances, and covariances of sums

For square-integrable `X` and `Y` under a finite measure, `|cov[X, Y]| ≤ (Var X + Var Y) / 2`,
since both `Var (X + Y)` and `Var (X - Y)` are nonnegative. Rescaling `X` gives the weighted form
`2 |cov[X, Y]| ≤ Var X / r + r Var Y` for `r > 0`. It also gives
`Var (X - Y) ≤ 2 (Var X + Var Y)`, whatever the correlation of `X` and `Y`.
Subtracting from `Y` a suitable multiple of `X` gives the Cauchy–Schwarz bound
`cov[X, Y]² / (v + Var X) ≤ Var Y` for `v ≥ 0`.

The first bound has the following consequence. If a finite family `(Y k)_{k ∈ s}` is such that
`Y k` is uncorrelated with every `Y l` with `l ∉ t k`, then `Var (∑ₖ Yₖ) ≤ ∑ₖ |t k| Var Yₖ`:
expanding the variance into covariances, each pair `(k, l)` with nonzero covariance has `l ∈ t k`
and `k ∈ t l`, and its covariance is charged half to `Y k` and half to `Y l`. This is the variance
bound behind normal approximation under local dependence, where `t k` is a neighbourhood of `k`
outside of which the variables are independent of `Y k`.

For pairwise independent variables with finite fourth moments, the squares are pairwise
uncorrelated, so `Var (∑ₖ Yₖ²) = ∑ₖ Var (Yₖ²)`.

If the variables `X i` are square-integrable and pairwise uncorrelated, the covariance of two
weighted sums of them has only diagonal terms:
`cov[∑ᵢ aᵢ Xᵢ, ∑ᵢ bᵢ Xᵢ] = ∑ᵢ aᵢ bᵢ Var Xᵢ`.

## Main results

* `TauCeti.abs_covariance_le_add_variance`: `|cov[X, Y]| ≤ (Var X + Var Y) / 2`;
* `TauCeti.two_mul_abs_covariance_le`: `2 |cov[X, Y]| ≤ Var X / r + r Var Y` for `r > 0`;
* `TauCeti.variance_sub_le_two_mul_add`: `Var (X - Y) ≤ 2 (Var X + Var Y)`;
* `TauCeti.variance_sub_sq_covariance_div_nonneg`: `0 ≤ Var Y - cov[X, Y]² / (v + Var X)` for
  `v ≥ 0`;
* `TauCeti.variance_sum_le_sum_card_mul_variance`: the bound `Var (∑ₖ Yₖ) ≤ ∑ₖ |t k| Var Yₖ`;
* `TauCeti.variance_sum_sq_of_pairwise_indepFun`: `Var (∑ₖ Yₖ²) = ∑ₖ Var (Yₖ²)` for pairwise
  independent `Yₖ`;
* `TauCeti.Probability.covariance_weighted_coordinate_sum_of_covariance_eq_zero`: the covariance of
  two weighted sums of pairwise uncorrelated variables.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The covariance of two square-integrable random variables is at most the mean of their
variances in absolute value. -/
theorem abs_covariance_le_add_variance [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) : |cov[X, Y; μ]| ≤ (Var[X; μ] + Var[Y; μ]) / 2 := by
  have hadd := variance_add hX hY
  have hsub := variance_sub hX hY
  have h₁ := variance_nonneg (X + Y) μ
  have h₂ := variance_nonneg (X - Y) μ
  rw [abs_le]
  constructor <;> linarith

/-- The weighted form of `TauCeti.abs_covariance_le_add_variance`: for square-integrable `X` and `Y`
and `r > 0`, `2 |cov[X, Y]| ≤ Var X / r + r Var Y`. -/
theorem two_mul_abs_covariance_le [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) {r : ℝ} (hr : 0 < r) :
    2 * |cov[X, Y; μ]| ≤ Var[X; μ] / r + r * Var[Y; μ] := by
  have h := abs_covariance_le_add_variance (hX.const_mul r⁻¹) hY
  rw [covariance_const_mul_left, variance_const_mul, abs_mul, abs_of_pos (inv_pos.2 hr)] at h
  calc 2 * |cov[X, Y; μ]| = r * (2 * (r⁻¹ * |cov[X, Y; μ]|)) := by field_simp
    _ ≤ r * (r⁻¹ ^ 2 * Var[X; μ] + Var[Y; μ]) := by gcongr; linarith
    _ = Var[X; μ] / r + r * Var[Y; μ] := by field_simp

/-- The variance of the difference of two square-integrable random variables is at most twice the
sum of their variances. -/
theorem variance_sub_le_two_mul_add [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) : Var[X - Y; μ] ≤ 2 * (Var[X; μ] + Var[Y; μ]) := by
  rw [variance_sub hX hY]
  linarith [neg_le_of_abs_le (abs_covariance_le_add_variance hX hY)]

/-- The variance `Var Y - cov(X, Y)² / (v + Var X)` left in `Y` after regression on `X` plus an
uncorrelated noise of variance `v ≥ 0` is nonnegative. For `v = 0` this is the Cauchy–Schwarz
inequality for the covariance. -/
theorem variance_sub_sq_covariance_div_nonneg [IsFiniteMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ)
    (hY : MemLp Y 2 μ) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ Var[Y; μ] - cov[X, Y; μ] ^ 2 / (v + Var[X; μ]) := by
  have hXnn := variance_nonneg X μ
  obtain hw | hw := (add_nonneg hv hXnn).eq_or_lt'
  · simp [hw, variance_nonneg]
  -- The variance of `Y - r X` is nonnegative for `r = cov(X, Y) / (v + Var X)`.
  set r := cov[X, Y; μ] / (v + Var[X; μ]) with hr
  have hvar := variance_nonneg (fun ω ↦ Y ω + -r * X ω) μ
  rw [variance_fun_add hY (hX.const_mul _), covariance_const_mul_right, variance_const_mul,
    covariance_comm Y X] at hvar
  have hcov : cov[X, Y; μ] = r * (v + Var[X; μ]) := (div_mul_cancel₀ _ hw.ne').symm
  have hsq : cov[X, Y; μ] ^ 2 / (v + Var[X; μ]) = r * cov[X, Y; μ] := by rw [hr]; ring
  rw [hsq]
  rw [hcov] at hvar ⊢
  nlinarith [mul_nonneg (sq_nonneg r) hv]

/-- **The variance of a sum with few correlated pairs.** If `Y k` is uncorrelated with `Y l`
whenever `k, l ∈ s` and `l ∉ t k`, then `Var (∑_{k ∈ s} Y k) ≤ ∑_{k ∈ s} |t k| Var (Y k)`. -/
theorem variance_sum_le_sum_card_mul_variance [IsFiniteMeasure μ] {κ : Type*} {s : Finset κ}
    {Y : κ → Ω → ℝ} (hY : ∀ k ∈ s, MemLp (Y k) 2 μ) (t : κ → Finset κ)
    (ht : ∀ k ∈ s, ∀ l ∈ s, l ∉ t k → cov[Y k, Y l; μ] = 0) :
    Var[fun ω ↦ ∑ k ∈ s, Y k ω; μ] ≤ ∑ k ∈ s, ((t k).card : ℝ) * Var[Y k; μ] := by
  classical
  -- each covariance is charged half to each of its two variables
  have hterm : ∀ k ∈ s, ∀ l ∈ s, cov[Y k, Y l; μ] ≤
      (if l ∈ t k then Var[Y k; μ] / 2 else 0) + (if k ∈ t l then Var[Y l; μ] / 2 else 0) := by
    intro k hk l hl
    by_cases hlk : l ∈ t k
    · by_cases hkl : k ∈ t l
      · simp only [hlk, hkl, ite_true]
        linarith [le_abs_self cov[Y k, Y l; μ], abs_covariance_le_add_variance (hY k hk) (hY l hl)]
      · rw [covariance_comm, ht l hl k hk hkl]
        positivity
    · rw [ht k hk l hl hlk]
      positivity
  have hhalf : ∀ k ∈ s, ∑ l ∈ s, (if l ∈ t k then Var[Y k; μ] / 2 else 0) ≤
      (t k).card * Var[Y k; μ] / 2 := by
    intro k _
    rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
    gcongr
    exact Finset.inter_subset_right
  calc Var[fun ω ↦ ∑ k ∈ s, Y k ω; μ] = ∑ k ∈ s, ∑ l ∈ s, cov[Y k, Y l; μ] :=
        variance_fun_sum' hY
    _ ≤ ∑ k ∈ s, ∑ l ∈ s, ((if l ∈ t k then Var[Y k; μ] / 2 else 0) +
          (if k ∈ t l then Var[Y l; μ] / 2 else 0)) :=
        Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun l hl ↦ hterm k hk l hl
    _ = ∑ k ∈ s, ∑ l ∈ s, (if l ∈ t k then Var[Y k; μ] / 2 else 0) +
          ∑ l ∈ s, ∑ k ∈ s, (if k ∈ t l then Var[Y l; μ] / 2 else 0) := by
        simp only [Finset.sum_add_distrib]
        congr 1
        exact Finset.sum_comm
    _ ≤ ∑ k ∈ s, ((t k).card * Var[Y k; μ] / 2) + ∑ l ∈ s, ((t l).card * Var[Y l; μ] / 2) :=
        add_le_add (Finset.sum_le_sum hhalf) (Finset.sum_le_sum hhalf)
    _ = ∑ k ∈ s, ((t k).card : ℝ) * Var[Y k; μ] := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **The variance of a sum of squares.** For pairwise independent variables with finite fourth
moments, the variance of the sum of the squares is the sum of the variances of the squares. -/
theorem variance_sum_sq_of_pairwise_indepFun {κ : Type*} {s : Finset κ} {Y : κ → Ω → ℝ}
    (hY : ∀ k ∈ s, MemLp (Y k) 4 μ)
    (hind : Set.Pairwise ↑s fun k l ↦ IndepFun (Y k) (Y l) μ) :
    Var[fun ω ↦ ∑ k ∈ s, Y k ω ^ 2; μ] = ∑ k ∈ s, Var[fun ω ↦ Y k ω ^ 2; μ] := by
  have h := IndepFun.variance_sum (X := fun k ω ↦ Y k ω ^ 2)
    (fun k hk ↦ by simpa only [sq, Pi.mul_def] using (hY k hk).mul (hY k hk) (r := 2))
    fun k hk l hl hkl ↦ (hind hk hl hkl).comp (φ := (· ^ 2)) (ψ := (· ^ 2))
      (by fun_prop) (by fun_prop)
  rwa [Finset.sum_fn] at h

/-- The covariance of two weighted sums of pairwise uncorrelated square-integrable variables on a
finite measure space. -/
theorem Probability.covariance_weighted_coordinate_sum_of_covariance_eq_zero {ι : Type*}
    [IsFiniteMeasure μ] {X : ι → Ω → ℝ} {s : Finset ι} (a b : ι → ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hcov : (s : Set ι).Pairwise fun i j ↦ cov[X i, X j; μ] = 0) :
    cov[fun ω ↦ ∑ i ∈ s, a i * X i ω, fun ω ↦ ∑ i ∈ s, b i * X i ω; μ] =
      ∑ i ∈ s, a i * b i * Var[X i; μ] := by
  rw [covariance_fun_sum_fun_sum' (fun i hi ↦ (hX i hi).const_mul (a i))
    fun i hi ↦ (hX i hi).const_mul (b i)]
  simp only [covariance_const_mul_left, covariance_const_mul_right]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single_of_mem i hi fun j hj hji ↦ by
      rw [hcov hi hj hji.symm, mul_zero, mul_zero],
    covariance_self (hX i hi).aemeasurable]
  ring

end TauCeti
