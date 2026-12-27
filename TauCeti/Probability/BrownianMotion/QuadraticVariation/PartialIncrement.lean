/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.QuadraticVariation.Basic

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Distributions.Gaussian.MixedMoments
import TauCeti.Probability.Moments.Variance

/-!
# Sums of partial Brownian increments against full increments

Let `B` be a Brownian motion, `t₀ ≤ t₁ ≤ … ≤ tₙ` a grid and `mᵢ` a time in `[tᵢ, tᵢ₊₁]`. The sum
`∑ (B(mᵢ) - B(tᵢ)) * (B(tᵢ₊₁) - B(tᵢ))` is the difference between the sums for the stochastic
integral of `B` against itself that evaluate the integrand at `mᵢ` and at `tᵢ`. Its mean is
`∑ (mᵢ - tᵢ)`, and its variance is `∑ (mᵢ - tᵢ) * ((mᵢ - tᵢ) + (tᵢ₊₁ - tᵢ))`, which is at most
twice the mean times the mesh of the grid. So if along a family of grids the mesh tends to zero and
`∑ (mᵢ - tᵢ)` tends to a finite limit `c`, then the sums tend to `c` in mean square. The limit
depends on the position of the evaluation times in their intervals.

For `mᵢ = tᵢ₊₁` these are the estimates for the quadratic sums.

## Main results

For one interval, that is for times `r ≤ s ≤ v` and the product `(B s - B r) * (B v - B r)`:

* `ProbabilityTheory.IsPreBrownianReal.integral_sub_mul_sub`,
  `ProbabilityTheory.IsPreBrownianReal.variance_sub_mul_sub`: the mean `s - r` and the variance.
* `ProbabilityTheory.IsPreBrownianReal.indepFun_sub_mul_sub`: the products before and after a time
  are independent.

For the sum over a grid, with `tᵢ ≤ mᵢ ≤ tᵢ₊₁`:

* `ProbabilityTheory.IsPreBrownianReal.integral_sum_sub_mul_sub`: the mean.
* `ProbabilityTheory.IsPreBrownianReal.variance_sum_sub_mul_sub`: the variance.
* `ProbabilityTheory.IsPreBrownianReal.variance_sum_sub_mul_sub_le`: the variance is at most twice
  the mean times the mesh.
* `ProbabilityTheory.IsPreBrownianReal.tendsto_integral_sq_sum_sub_mul_sub_sub`: if the mesh tends
  to zero and `∑ (mᵢ - tᵢ)` tends to `c`, the sums tend to `c` in mean square.
* `ProbabilityTheory.IsPreBrownianReal.tendstoInMeasure_sum_mul_sub`: under the same two conditions,
  on grids of `[a, b]`, the limit in probability of the sums `∑ B(mᵢ) * (B(tᵢ₊₁) - B(tᵢ))`.

## References

* P. E. Protter, *Stochastic Integration and Differential Equations*, second edition, Springer,
  2005, Chapter V, §5.
-/

public section

open MeasureTheory Finset
open scoped NNReal Topology

namespace ProbabilityTheory.IsPreBrownianReal

open TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
  {n : ℕ} {t : Fin (n + 1) → ℝ≥0} {m : Fin n → ℝ≥0}

/-- The product of the increments from `r` to `s` and from `r` to `v` is square integrable. -/
theorem memLp_sub_mul_sub (hB : IsPreBrownianReal B P) (r s v : ℝ≥0) :
    MemLp (fun ω ↦ (B s ω - B r ω) * (B v ω - B r ω)) 2 P := by
  have h (a : ℝ≥0) : MemLp (fun ω ↦ B a ω - B r ω) 4 P := by
    simpa only [pow_one] using hB.memLp_pow_sub r a 1 ENNReal.ofNat_ne_top
  exact (h s).fun_mul (h v)

/-- For `r ≤ s ≤ v` the product of the increments from `r` to `s` and from `r` to `v` has mean
`s - r`. -/
theorem integral_sub_mul_sub (hB : IsPreBrownianReal B P) {r s v : ℝ≥0} (hrs : r ≤ s)
    (hsv : s ≤ v) : ∫ ω, (B s ω - B r ω) * (B v ω - B r ω) ∂P = (s : ℝ) - r := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  -- After the shift by `r` the mean is a covariance of a Brownian motion.
  obtain ⟨a, rfl⟩ := exists_add_of_le hrs
  obtain ⟨b, rfl⟩ := exists_add_of_le (hrs.trans hsv)
  have hW := hB.shift r
  have h := hW.covariance_eval a b
  rw [covariance_eq_sub (hW.isGaussianProcess.hasGaussianLaw_eval a).memLp_two
    (hW.isGaussianProcess.hasGaussianLaw_eval b).memLp_two] at h
  simpa [hW.integral_eval, min_eq_left (le_of_add_le_add_left hsv)] using h

/-- For `r ≤ s ≤ v` the product of the increments from `r` to `s` and from `r` to `v` has variance
`(s - r) * ((s - r) + (v - r))`. -/
theorem variance_sub_mul_sub (hB : IsPreBrownianReal B P) {r s v : ℝ≥0} (hrs : r ≤ s)
    (hsv : s ≤ v) :
    Var[fun ω ↦ (B s ω - B r ω) * (B v ω - B r ω); P] =
      ((s : ℝ) - r) * ((s - r) + (v - r)) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [variance_eq_sub (hB.memLp_sub_mul_sub r s v), hB.integral_sub_mul_sub hrs hsv]
  -- After the shift by `r` the product is `W a * W b` for a Brownian motion `W` and `a ≤ b`.
  obtain ⟨a, rfl⟩ := exists_add_of_le hrs
  obtain ⟨b, rfl⟩ := exists_add_of_le (hrs.trans hsv)
  have hW := hB.shift r
  have h :=
    (hW.isGaussianProcess.hasGaussianLaw_prodMk (s := a) (t := b)).integral_sub_sq_mul_sub_sq
  rw [← covariance_self (hW.aemeasurable a), ← covariance_self (hW.aemeasurable b)] at h
  simp only [hW.covariance_eval, hW.integral_eval, min_self,
    min_eq_left (le_of_add_le_add_left hsv), sub_zero] at h
  simp only [Pi.pow_apply, mul_pow, h, NNReal.coe_add]
  ring

/-- The product of two increments up to the time `u` which start at `r`, and the product of two
increments from the time `u` on, are independent. -/
theorem indepFun_sub_mul_sub (hB : IsPreBrownianReal B P) {r s v u s' v' : ℝ≥0}
    (hr : r ≤ u) (hs : s ≤ u) (hv : v ≤ u) (hs' : u ≤ s') (hv' : u ≤ v') :
    IndepFun (fun ω ↦ (B s ω - B r ω) * (B v ω - B r ω))
      (fun ω ↦ (B s' ω - B u ω) * (B v' ω - B u ω)) P := by
  have h := (hB.indepFun_shift u).symm.comp
    (φ := fun x : Set.Iic u → ℝ ↦ (x ⟨s, hs⟩ - x ⟨r, hr⟩) * (x ⟨v, hv⟩ - x ⟨r, hr⟩))
    (ψ := fun x : ℝ≥0 → ℝ ↦ x (s' - u) * x (v' - u)) (by fun_prop) (by fun_prop)
  simpa only [Function.comp_def, add_tsub_cancel_of_le hs', add_tsub_cancel_of_le hv'] using h

/-- The sum of the products of partial and full increments is square integrable. -/
theorem memLp_sum_sub_mul_sub (hB : IsPreBrownianReal B P) (t : Fin (n + 1) → ℝ≥0)
    (m : Fin n → ℝ≥0) :
    MemLp (fun ω ↦ ∑ i, (B (m i) ω - B (t i.castSucc) ω) * (B (t i.succ) ω - B (t i.castSucc) ω))
      2 P :=
  memLp_finsetSum _ fun _ _ ↦ hB.memLp_sub_mul_sub _ _ _

/-- For a grid `t` and times `m i` in its intervals, the sum of the products of the increments from
`t i` to `m i` and from `t i` to `t (i + 1)` has mean `∑ i, (m i - t i)`. -/
theorem integral_sum_sub_mul_sub (hB : IsPreBrownianReal B P) (hl : ∀ i, t i.castSucc ≤ m i)
    (hr : ∀ i, m i ≤ t i.succ) :
    ∫ ω, ∑ i, (B (m i) ω - B (t i.castSucc) ω) * (B (t i.succ) ω - B (t i.castSucc) ω) ∂P =
      ∑ i, ((m i : ℝ) - t i.castSucc) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  rw [integral_finsetSum _ fun i _ ↦ (hB.memLp_sub_mul_sub _ _ _).integrable one_le_two]
  exact sum_congr rfl fun i _ ↦ hB.integral_sub_mul_sub (hl i) (hr i)

/-- For a grid `t` and times `m i` in its intervals, the variance of the sum of the products of the
increments from `t i` to `m i` and from `t i` to `t (i + 1)`. -/
theorem variance_sum_sub_mul_sub (hB : IsPreBrownianReal B P) (hl : ∀ i, t i.castSucc ≤ m i)
    (hr : ∀ i, m i ≤ t i.succ) :
    Var[fun ω ↦ ∑ i, (B (m i) ω - B (t i.castSucc) ω) * (B (t i.succ) ω - B (t i.castSucc) ω); P] =
      ∑ i, ((m i : ℝ) - t i.castSucc) * ((m i - t i.castSucc) + (t i.succ - t i.castSucc)) := by
  have ht : Monotone t := Fin.monotone_iff_le_succ.2 fun i ↦ (hl i).trans (hr i)
  have hind {i j : Fin n} (hij : i < j) :=
    have hle := ht (Fin.succ_le_castSucc_iff.2 hij)
    hB.indepFun_sub_mul_sub (((hl i).trans (hr i)).trans hle) ((hr i).trans hle) hle (hl j)
      ((hl j).trans (hr j))
  have hv := IndepFun.variance_sum (s := univ) (fun i _ ↦ hB.memLp_sub_mul_sub (t i.castSucc) (m i)
    (t i.succ)) fun i _ j _ hij ↦ hij.lt_or_gt.elim hind fun h ↦ (hind h).symm
  simp only [sum_fn] at hv
  rw [hv]
  exact sum_congr rfl fun i _ ↦ hB.variance_sub_mul_sub (hl i) (hr i)

/-- For a grid `t` with mesh at most `δ` and times `m i` in its intervals, the variance of the sum
of the products of the increments from `t i` to `m i` and from `t i` to `t (i + 1)` is at most
twice its mean `∑ i, (m i - t i)` times `δ`. -/
theorem variance_sum_sub_mul_sub_le (hB : IsPreBrownianReal B P) (hl : ∀ i, t i.castSucc ≤ m i)
    (hr : ∀ i, m i ≤ t i.succ) {δ : ℝ}
    (hmesh : ∀ i : Fin n, (t i.succ : ℝ) - t i.castSucc ≤ δ) :
    Var[fun ω ↦ ∑ i, (B (m i) ω - B (t i.castSucc) ω) * (B (t i.succ) ω - B (t i.castSucc) ω); P] ≤
      2 * (∑ i, ((m i : ℝ) - t i.castSucc)) * δ := by
  rw [hB.variance_sum_sub_mul_sub hl hr, mul_sum, sum_mul]
  refine sum_le_sum fun i _ ↦ ?_
  have h1 : (t i.castSucc : ℝ) ≤ m i := hl i
  have h2 : (m i : ℝ) ≤ t i.succ := hr i
  have h := mul_le_mul_of_nonneg_left (a := (m i : ℝ) - t i.castSucc)
    (by linarith [hmesh i] : (m i - t i.castSucc) + (t i.succ - t i.castSucc) ≤ 2 * δ)
    (sub_nonneg.2 h1)
  linarith

section Limit

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {grid : ∀ k, Fin (N k + 1) → ℝ≥0}
  {mid : ∀ k, Fin (N k) → ℝ≥0} {a b : ℝ≥0} {δ : ι → ℝ} {c : ℝ}

/-- Along grids with vanishing mesh, and for times `mid k i` in their intervals such that
`∑ i, (mid k i - grid k i)` tends to `c`, the sums of the products of the increments from
`grid k i` to `mid k i` and from `grid k i` to `grid k (i + 1)` tend to `c` in mean square. -/
theorem tendsto_integral_sq_sum_sub_mul_sub_sub (hB : IsPreBrownianReal B P)
    (hl : ∀ k i, grid k i.castSucc ≤ mid k i) (hr : ∀ k i, mid k i ≤ grid k i.succ)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Filter.Tendsto δ l (𝓝 0))
    (hc : Filter.Tendsto (fun k ↦ ∑ i, ((mid k i : ℝ) - grid k i.castSucc)) l (𝓝 c)) :
    Filter.Tendsto (fun k ↦ ∫ ω, (∑ i, (B (mid k i) ω - B (grid k i.castSucc) ω) *
      (B (grid k i.succ) ω - B (grid k i.castSucc) ω) - c) ^ 2 ∂P) l (𝓝 0) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have hS (k : ι) := hB.memLp_sum_sub_mul_sub (grid k) (mid k)
  -- The mean square distance from `c` is the variance plus the squared distance of the mean.
  simp only [integral_sub_sq_eq_variance_add (hS _), hB.integral_sum_sub_mul_sub (hl _) (hr _)]
  have hv : Filter.Tendsto (fun k ↦ Var[fun ω ↦ ∑ i, (B (mid k i) ω - B (grid k i.castSucc) ω) *
      (B (grid k i.succ) ω - B (grid k i.castSucc) ω); P]) l (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ variance_nonneg _ _) (fun k ↦ ?_)
      (mul_zero (2 * c) ▸ (hc.const_mul 2).mul hδ)
    exact hB.variance_sum_sub_mul_sub_le (hl k) (hr k) (hmesh k)
  simpa using hv.add ((hc.sub_const c).pow 2)

/-- **The limit depends on the evaluation times.** Along grids of `[a, b]` with vanishing mesh, and
for times `mid k i` in their intervals such that `∑ i, (mid k i - grid k i)` tends to `c`, the sums
`∑ i, B (mid k i) * (B (grid k (i + 1)) - B (grid k i))` tend in probability to
`(B b ^ 2 - B a ^ 2) / 2 + (c - (b - a) / 2)`. -/
theorem tendstoInMeasure_sum_mul_sub (hB : IsPreBrownianReal B P)
    (hl : ∀ k i, grid k i.castSucc ≤ mid k i) (hr : ∀ k i, mid k i ≤ grid k i.succ)
    (ha : ∀ k, grid k 0 = a) (hb : ∀ k, grid k (Fin.last (N k)) = b)
    (hmesh : ∀ k (i : Fin (N k)), (grid k i.succ : ℝ) - grid k i.castSucc ≤ δ k)
    (hδ : Filter.Tendsto δ l (𝓝 0))
    (hc : Filter.Tendsto (fun k ↦ ∑ i, ((mid k i : ℝ) - grid k i.castSucc)) l (𝓝 c)) :
    TendstoInMeasure P
      (fun k ω ↦ ∑ i, B (mid k i) ω * (B (grid k i.succ) ω - B (grid k i.castSucc) ω)) l
      (fun ω ↦ (B b ω ^ 2 - B a ω ^ 2) / 2 + (c - ((b : ℝ) - a) / 2)) := by
  have : IsProbabilityMeasure P := (hB.hasLaw_eval 0).isProbabilityMeasure
  have ht (k : ι) : Monotone (grid k) :=
    Fin.monotone_iff_le_succ.2 fun i ↦ (hl k i).trans (hr k i)
  have hS := tendstoInMeasure_of_tendsto_integral_norm_sq (g := fun _ ↦ c)
    (Filter.Eventually.of_forall fun k ↦
      ((hB.memLp_sum_sub_mul_sub (grid k) (mid k)).sub (memLp_const c)).norm.integrable_sq)
    (by simpa only [Real.norm_eq_abs, sq_abs] using
      hB.tendsto_integral_sq_sum_sub_mul_sub_sub hl hr hmesh hδ hc)
  have hQ := hB.tendstoInMeasure_quadraticSum ht ha hb hmesh hδ
  have hC := tendstoInMeasure_const (μ := P) (l := l) fun ω ↦ (B b ω ^ 2 - B a ω ^ 2) / 2
  -- Twice the left-point sum is the increase of `B ^ 2` minus the quadratic sum.
  refine (hC.add (hS.sub (hQ.const_smul (2⁻¹ : ℝ)))).congr (fun k ↦ .of_forall fun ω ↦ ?_)
    (.of_forall fun ω ↦ ?_)
  · have h := Fin.sum_univ_succ_sub_castSucc (fun i ↦ B (grid k i) ω ^ 2)
    simp only [ha, hb] at h
    simp only [quadraticSum_def, smul_eq_mul, ← h]
    rw [mul_sum, sum_div, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  · simp only [smul_eq_mul]
    ring

end Limit

end ProbabilityTheory.IsPreBrownianReal
