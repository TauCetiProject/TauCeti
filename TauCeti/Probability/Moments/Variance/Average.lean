/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.InnerProductSpace.NearlyOrthogonalAverage
import TauCeti.Probability.Moments.Covariance.Basic

/-!
# The variance of averages of weakly correlated random variables

For an array `X i j`, `j < N i`, of square-integrable random variables, the variance of the average
of the `i`-th row tends to `0` if the rows get longer, the variances are bounded, and the
covariances at every fixed positive lag tend to `0`, uniformly along the row. This is a weak law of
large numbers for triangular arrays. No stationarity is needed, and nothing is assumed about the
covariances at lags that grow with the length of the row.

## Main results

* `ProbabilityTheory.tendsto_variance_average_zero`: the variances of the row averages tend to `0`.
-/

public section

open MeasureTheory Filter Finset Topology
open scoped RealInnerProductSpace

namespace ProbabilityTheory

/-- **Averages of weakly correlated variables have vanishing variance.** Let the lengths `N i`
tend to infinity along `l`. If eventually the `X i j` with `j < N i` are square-integrable with
`Var (X i j) ≤ B` and, for every lag `k > 0` and every `ε > 0`, eventually
`|cov(X i j, X i (j + k))| ≤ ε` for all `j` with `j + k < N i`, then the variance of
`(N i)⁻¹ ∑ j < N i, X i j` tends to `0`. -/
theorem tendsto_variance_average_zero {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] {l : Filter ι} {N : ι → ℕ} (hN : Tendsto N l atTop) {X : ι → ℕ → Ω → ℝ}
    (hX : ∀ᶠ i in l, ∀ j < N i, MemLp (X i j) 2 P) {B : ℝ}
    (hB : ∀ᶠ i in l, ∀ j < N i, Var[X i j; P] ≤ B)
    (h : ∀ k, 0 < k → ∀ ε > 0, ∀ᶠ i in l, ∀ j, j + k < N i →
      |cov[X i j, X i (j + k); P]| ≤ ε) :
    Tendsto (fun i ↦ Var[fun ω ↦ (N i : ℝ)⁻¹ * ∑ j ∈ range (N i), X i j ω; P]) l (𝓝 0) := by
  classical
  -- The centred variables, as vectors of `L²(P)`, have the covariances as inner products.
  let v (i : ι) (j : ℕ) : Lp ℝ 2 P :=
    if hij : MemLp (X i j) 2 P then (hij.sub (memLp_const P[X i j])).toLp else 0
  have hv {i : ι} {j k : ℕ} (hj : MemLp (X i j) 2 P) (hk : MemLp (X i k) 2 P) :
      ⟪v i j, v i k⟫ = cov[X i j, X i k; P] := by
    simp only [v, dite_eq_left hj, dite_eq_left hk]
    exact TauCeti.inner_toLp_sub_integral hj hk
  have hlim := TauCeti.tendsto_average_zero_of_norm_inner_le ℝ hN (v := v) (B := √B)
    (by
      filter_upwards [hB, hX] with i hi hXi j hj
      refine Real.le_sqrt_of_sq_le ?_
      rw [← real_inner_self_eq_norm_sq, hv (hXi j hj) (hXi j hj),
        covariance_self (hXi j hj).aemeasurable]
      exact hi j hj)
    (fun k hk ε hε ↦ by
      filter_upwards [h k hk ε hε, hX] with i hi hXi j hj
      rw [hv (hXi j (by lia)) (hXi _ hj), Real.norm_eq_abs]
      exact hi j hj)
  refine (by simpa using hlim.norm.pow 2 : Tendsto _ l (𝓝 (0 : ℝ))).congr' ?_
  filter_upwards [hX] with i hXi
  rw [variance_const_mul, variance_fun_sum' fun j hj ↦ hXi j (mem_range.1 hj),
    ← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, sum_inner,
    sum_congr rfl fun j hj ↦ (inner_sum _ _ _).trans <| sum_congr rfl fun k hk ↦
      hv (hXi j (mem_range.1 hj)) (hXi k (mem_range.1 hk))]
  ring

end ProbabilityTheory
