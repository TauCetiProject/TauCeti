/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
import Mathlib.Analysis.Convex.Continuous
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Convex.Deriv
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.Probability.StochasticOrder.Integral

/-!
# The increasing convex order

For laws `μ, ν` on `ℝ` with finite first moment, `μ` is below `ν` in the increasing convex order,
`TauCeti.IncreasingConvexOrderLE μ ν`, when `∫ φ dμ ≤ ∫ φ dν` for every nondecreasing convex
`φ : ℝ → ℝ` integrable under both. It compares laws by size and variability at once, and it is
implied by the usual stochastic order.

The main result is the stop-loss characterisation `TauCeti.increasingConvexOrderLE_iff_stopLoss`:
for probability measures, the order holds exactly when both laws have finite first moment and the
stop-loss transforms are ordered, `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`. The test
functions `x ↦ (x - t)⁺` are nondecreasing and convex, which gives one direction. For the other,
a convex `φ` is the pointwise limit of the maxima of its tangent lines at the points of finer and
finer grids. If the grid points are `t₀ < ⋯ < t_K` with tangent lines `ℓ₀, …, ℓ_K`, the
maximum of the `ℓ_k` is `ℓ₀ + ∑ (ℓ_{k+1} - ℓ_k)⁺`, and each `ℓ_{k+1} - ℓ_k` is affine with
nonnegative slope, so its positive part is a nonnegative multiple of a stop-loss function or a
constant. The ordered stop-loss transforms then compare the approximants, and dominated
convergence passes to the limit. This argument is
`ConvexOn.integral_le_integral_of_integral_max_sub_zero_le`, which assumes of the affine parts only
that their expectations are ordered; it also serves the convex order, where the means agree.

## Main results

* `TauCeti.IncreasingConvexOrderLE`: the increasing convex order.
* `TauCeti.integral_id_le_of_integral_max_sub_zero_le`: ordered stop-loss transforms of
  probability measures with finite first moment order the means.
* `ConvexOn.integral_le_integral_of_integral_max_sub_zero_le`: ordered stop-loss transforms order
  the expectations of a convex function whose tangent lines have ordered expectations.
* `TauCeti.increasingConvexOrderLE_iff_stopLoss`: the stop-loss characterisation.
* `TauCeti.increasingConvexOrderLE_of_cdf_le`: the usual stochastic order implies the increasing
  convex order for laws with finite first moment.
* Reflexivity and transitivity of the increasing convex order.

## References

* M. Shaked and J. G. Shanthikumar, *Stochastic Orders*, Springer, 2007, (4.A.1), p. 181, and
  Theorem 4.A.2, p. 183.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace TauCeti

/-- The increasing convex order `μ ≤icx ν` between laws with finite first moment: every
nondecreasing convex `φ` integrable under both laws has `∫ φ dμ ≤ ∫ φ dν`. -/
def IncreasingConvexOrderLE (μ ν : Measure ℝ) : Prop :=
  Integrable id μ ∧ Integrable id ν ∧
    ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
      ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν

variable {μ ν ρ : Measure ℝ}

/-- Unfolds the increasing convex order. -/
theorem increasingConvexOrderLE_def : IncreasingConvexOrderLE μ ν ↔
    Integrable id μ ∧ Integrable id ν ∧
      ∀ φ : ℝ → ℝ, Monotone φ → ConvexOn ℝ univ φ → Integrable φ μ → Integrable φ ν →
        ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  Iff.rfl

/-- The left law in the increasing convex order has finite first moment. -/
theorem IncreasingConvexOrderLE.integrable_left (h : IncreasingConvexOrderLE μ ν) :
    Integrable id μ :=
  h.1

/-- The right law in the increasing convex order has finite first moment. -/
theorem IncreasingConvexOrderLE.integrable_right (h : IncreasingConvexOrderLE μ ν) :
    Integrable id ν :=
  h.2.1

/-- The comparison of expectations of a nondecreasing convex function defining the increasing
convex order. -/
theorem IncreasingConvexOrderLE.integral_le (h : IncreasingConvexOrderLE μ ν) {φ : ℝ → ℝ}
    (hmono : Monotone φ) (hconv : ConvexOn ℝ univ φ) (hφμ : Integrable φ μ)
    (hφν : Integrable φ ν) : ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν :=
  h.2.2 φ hmono hconv hφμ hφν

/-- The increasing convex order orders the means. -/
theorem IncreasingConvexOrderLE.integral_id_le (h : IncreasingConvexOrderLE μ ν) :
    ∫ x, x ∂μ ≤ ∫ x, x ∂ν :=
  h.integral_le monotone_id (convexOn_id convex_univ) h.integrable_left h.integrable_right

/-- The stop-loss function `x ↦ (x - t)⁺` is nondecreasing. -/
private theorem monotone_max_sub_zero (t : ℝ) : Monotone fun x : ℝ ↦ max (x - t) 0 :=
  fun _ _ hxy ↦ max_le_max (sub_le_sub_right hxy t) le_rfl

/-- The stop-loss function `x ↦ (x - t)⁺` is convex. -/
private theorem convexOn_max_sub_zero (t : ℝ) : ConvexOn ℝ univ fun x : ℝ ↦ max (x - t) 0 :=
  ((convexOn_id convex_univ).sub (concaveOn_const t convex_univ)).sup
    (convexOn_const 0 convex_univ)

/-- The increasing convex order orders the stop-loss transforms `∫ (x - t)⁺`, when the larger
law is a finite measure. -/
theorem IncreasingConvexOrderLE.integral_max_sub_zero_le [IsFiniteMeasure ν]
    (h : IncreasingConvexOrderLE μ ν) (t : ℝ) :
    ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν := by
  by_cases hμt : Integrable (fun x ↦ max (x - t) 0) μ
  · exact h.integral_le (monotone_max_sub_zero t) (convexOn_max_sub_zero t) hμt
      (h.integrable_right.max_sub_zero (measure_ne_top _ _))
  · rw [integral_undef hμt]
    exact integral_nonneg fun _ ↦ le_max_right _ _

/-- The increasing convex order is reflexive on laws with finite first moment. -/
theorem increasingConvexOrderLE_refl (hμ : Integrable id μ) : IncreasingConvexOrderLE μ μ :=
  ⟨hμ, hμ, fun _ _ _ _ _ ↦ le_rfl⟩

/-! ### Ordered stop-loss transforms -/

private theorem add_max_sub_zero (a b : ℝ) : a + max (b - a) 0 = max a b := by
  rw [← max_add_add_left, add_sub_cancel, add_zero, max_comm]

/-- If the stop-loss transforms of two probability measures with finite first moment are ordered,
`∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`, then so are their means. -/
theorem integral_id_le_of_integral_max_sub_zero_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable id μ) (hν : Integrable id ν)
    (hstop : ∀ t, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν) :
    ∫ x, x ∂μ ≤ ∫ x, x ∂ν := by
  -- For every `t`, `E_μ X - t ≤ E_μ (X - t)⁺ ≤ E_ν (X - t)⁺ = E_ν X - t + E_ν (t - X)⁺`.
  have hsub {m : Measure ℝ} [IsProbabilityMeasure m] (hm : Integrable id m) (t : ℝ) :
      ∫ x, (x - t) ∂m = ∫ x, x ∂m - t := by
    rw [integral_sub (f := fun x ↦ x) hm (integrable_const t), integral_const, probReal_univ,
      one_smul]
  have hput (t : ℝ) : Integrable (fun x ↦ max (t - x) 0) ν := ((integrable_const t).sub hν).pos_part
  have hle (t : ℝ) : ∫ x, x ∂μ ≤ ∫ x, x ∂ν + ∫ x, max (t - x) 0 ∂ν := by
    have hμt : ∫ x, x ∂μ - t ≤ ∫ x, max (x - t) 0 ∂μ := by
      rw [← hsub hμ]
      exact integral_mono (hμ.sub (integrable_const t))
        (hμ.max_sub_zero (measure_ne_top _ _)) fun x ↦ le_max_left _ _
    have hνt : ∫ x, max (x - t) 0 ∂ν = ∫ x, x ∂ν - t + ∫ x, max (t - x) 0 ∂ν := by
      have hpt (x : ℝ) : max (x - t) 0 = (x - t) + max (t - x) 0 := by
        rw [show t - x = 0 - (x - t) by ring, add_max_sub_zero]
      simp_rw [hpt]
      rw [integral_add (f := fun x ↦ x - t) (hν.sub (integrable_const t)) (hput t), hsub hν]
    linarith [hstop t]
  -- The put transform `E_ν (t - X)⁺` vanishes as `t → -∞`, by dominated convergence.
  have hlim : Tendsto (fun t ↦ ∫ x, max (t - x) 0 ∂ν) atBot (𝓝 0) := by
    have := tendsto_integral_filter_of_dominated_convergence (μ := ν) (l := atBot)
      (F := fun t x ↦ max (t - x) 0) (f := fun _ ↦ (0 : ℝ)) (fun x ↦ |x|)
      (Eventually.of_forall fun t ↦ (hput t).aestronglyMeasurable) ?_ hν.abs
      (ae_of_all _ fun x ↦ ?_)
    · simpa using this
    · filter_upwards [eventually_le_atBot 0] with t ht
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [neg_abs_le x]) (abs_nonneg x)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_le_atBot x] with t ht
      exact (max_eq_right (sub_nonpos.2 ht)).symm
  have := hlim.const_add (∫ x, x ∂ν)
  rw [add_zero] at this
  exact ge_of_tendsto this (Eventually.of_forall hle)

/-- If the stop-loss transforms of two probability measures are ordered, then
`∫ (c x + e)⁺ dμ ≤ ∫ (c x + e)⁺ dν` for every `c ≥ 0` and every `e`. -/
private theorem integral_max_mul_add_zero_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hstop : ∀ t, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν) {c : ℝ} (hc : 0 ≤ c)
    (e : ℝ) : ∫ x, max (c * x + e) 0 ∂μ ≤ ∫ x, max (c * x + e) 0 ∂ν := by
  rcases hc.eq_or_lt with rfl | hc
  · simp
  have hpt : (fun x ↦ max (c * x + e) 0) = fun x ↦ c * max (x - (-e / c)) 0 := by
    funext x
    rw [mul_max_of_nonneg _ _ hc.le, mul_zero, mul_sub, mul_div_cancel₀ _ hc.ne']
    ring_nf
  rw [hpt, integral_const_mul, integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hstop _) hc.le

end TauCeti

namespace ConvexOn

open TauCeti

variable {μ ν : Measure ℝ} {φ : ℝ → ℝ}

/-- The tangent line of `φ` at `t`, with the right derivative as slope, evaluated at `y`. -/
private noncomputable def tangent (φ : ℝ → ℝ) (t y : ℝ) : ℝ :=
  φ t + derivWithin φ (Ioi t) t * (y - t)

private theorem tangent_le (hφ : ConvexOn ℝ univ φ) (t y : ℝ) : tangent φ t y ≤ φ y :=
  hφ.add_rightDeriv_mul_sub_le (by simp) (mem_univ y)

private theorem rightDeriv_mono (hφ : ConvexOn ℝ univ φ) :
    Monotone fun t ↦ derivWithin φ (Ioi t) t :=
  fun a b hab ↦ hφ.monotoneOn_rightDeriv (by simp) (by simp) hab

/-- To the right of both tangency points, the tangent line at the larger point is the larger. -/
private theorem tangent_le_tangent_of_le (hφ : ConvexOn ℝ univ φ) {s u y : ℝ} (hsu : s ≤ u)
    (huy : u ≤ y) : tangent φ s y ≤ tangent φ u y := by
  have h₁ := hφ.tangent_le s u
  have h₂ := mul_le_mul_of_nonneg_right (hφ.rightDeriv_mono hsu) (sub_nonneg.2 huy)
  simp only [tangent] at h₁ ⊢
  nlinarith

/-- To the left of both tangency points, the tangent line at the smaller point is the larger. -/
private theorem tangent_le_tangent_of_le_left (hφ : ConvexOn ℝ univ φ) {s u y : ℝ} (hsu : s ≤ u)
    (hys : y ≤ s) : tangent φ u y ≤ tangent φ s y := by
  have h₁ := hφ.tangent_le u s
  have h₂ := mul_le_mul_of_nonneg_right (hφ.rightDeriv_mono hsu) (sub_nonneg.2 hys)
  simp only [tangent] at h₁ ⊢
  nlinarith

/-- The maximum of the tangent lines of `φ` at `p 0 ≤ ⋯ ≤ p K`, written as the first tangent line
plus the positive parts of the differences of consecutive ones. -/
private noncomputable def approx (φ : ℝ → ℝ) (p : ℕ → ℝ) (K : ℕ) (y : ℝ) : ℝ :=
  tangent φ (p 0) y + ∑ i ∈ Finset.range K, max (tangent φ (p (i + 1)) y - tangent φ (p i) y) 0

/-- `approx φ p K` is the maximum of the tangent lines at `p 0, …, p K`: it lies above each of
them and below `φ`, and to the right of `p K` it is the last tangent line. -/
private theorem approx_spec (hφ : ConvexOn ℝ univ φ) {p : ℕ → ℝ} (hp : Monotone p) (y : ℝ)
    (K : ℕ) : (∀ k ≤ K, tangent φ (p k) y ≤ approx φ p K y) ∧ approx φ p K y ≤ φ y ∧
      (p K ≤ y → approx φ p K y = tangent φ (p K) y) := by
  induction K with
  | zero =>
    simp only [approx, Finset.range_zero, Finset.sum_empty, add_zero, nonpos_iff_eq_zero,
      forall_eq, le_refl, implies_true, and_true, true_and]
    exact hφ.tangent_le _ y
  | succ K ih =>
    obtain ⟨ih₁, ih₂, ih₃⟩ := ih
    have hstep : approx φ p (K + 1) y =
        approx φ p K y + max (tangent φ (p (K + 1)) y - tangent φ (p K) y) 0 := by
      simp only [approx, Finset.sum_range_succ, add_assoc]
    by_cases hKy : p K ≤ y
    · rw [hstep, ih₃ hKy, add_max_sub_zero]
      refine ⟨fun k hk ↦ ?_, max_le (hφ.tangent_le _ y) (hφ.tangent_le _ y), fun h ↦
        max_eq_right (hφ.tangent_le_tangent_of_le (hp K.le_succ) h)⟩
      rcases (Nat.le_succ_iff.1 hk) with hk | rfl
      · exact (ih₃ hKy ▸ ih₁ k hk).trans (le_max_left _ _)
      · exact le_max_right _ _
    · have hlt : tangent φ (p (K + 1)) y ≤ tangent φ (p K) y :=
        hφ.tangent_le_tangent_of_le_left (hp K.le_succ) (le_of_not_ge hKy)
      rw [hstep, max_eq_right (sub_nonpos.2 hlt), add_zero]
      refine ⟨fun k hk ↦ ?_, ih₂, fun h ↦ absurd ((hp K.le_succ).trans h) hKy⟩
      rcases (Nat.le_succ_iff.1 hk) with hk | rfl
      · exact ih₁ k hk
      · exact hlt.trans (ih₁ K le_rfl)

/-- The difference of two tangent lines is affine, with slope the difference of the right
derivatives. -/
private theorem tangent_sub_tangent (φ : ℝ → ℝ) (s u y : ℝ) :
    tangent φ u y - tangent φ s y =
      (derivWithin φ (Ioi u) u - derivWithin φ (Ioi s) s) * y +
        (φ u - derivWithin φ (Ioi u) u * u - (φ s - derivWithin φ (Ioi s) s * s)) := by
  simp only [tangent]
  ring

private theorem integrable_tangent [IsFiniteMeasure μ] (hμ : Integrable id μ) (φ : ℝ → ℝ)
    (t : ℝ) : Integrable (tangent φ t) μ := by
  unfold tangent
  exact (integrable_const _).add ((hμ.sub (integrable_const t)).const_mul _)

private theorem integral_tangent [IsProbabilityMeasure μ] (hμ : Integrable id μ) (φ : ℝ → ℝ)
    (t : ℝ) :
    ∫ y, tangent φ t y ∂μ = φ t + derivWithin φ (Ioi t) t * (∫ y, y ∂μ - t) := by
  have hlin : Integrable (fun y ↦ derivWithin φ (Ioi t) t * (y - t)) μ :=
    (hμ.sub (integrable_const t)).const_mul _
  unfold tangent
  rw [integral_add (integrable_const _) hlin, integral_const_mul,
    integral_sub (f := fun y ↦ y) hμ (integrable_const t)]
  simp

private theorem integrable_approx [IsFiniteMeasure μ] (hμ : Integrable id μ) (p : ℕ → ℝ)
    (K : ℕ) : Integrable (approx φ p K) μ := by
  unfold approx
  exact (integrable_tangent hμ φ _).add (integrable_finsetSum _ fun i _ ↦
    ((integrable_tangent hμ φ _).sub (integrable_tangent hμ φ _)).pos_part)

/-- Ordered stop-loss transforms and ordered expectations of the tangent lines order the
expectations of the maxima of tangent lines. -/
private theorem integral_approx_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hφ : ConvexOn ℝ univ φ) (hμ : Integrable id μ) (hν : Integrable id ν)
    (hstop : ∀ t, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν)
    (hmean : ∀ t, derivWithin φ (Ioi t) t * ∫ x, x ∂μ ≤ derivWithin φ (Ioi t) t * ∫ x, x ∂ν)
    {p : ℕ → ℝ} (hp : Monotone p) (K : ℕ) :
    ∫ y, approx φ p K y ∂μ ≤ ∫ y, approx φ p K y ∂ν := by
  have hint {m : Measure ℝ} [IsProbabilityMeasure m] (hm : Integrable id m) :
      ∫ y, approx φ p K y ∂m = ∫ y, tangent φ (p 0) y ∂m +
        ∑ i ∈ Finset.range K, ∫ y, max (tangent φ (p (i + 1)) y - tangent φ (p i) y) 0 ∂m := by
    have hterm (i : ℕ) (_ : i ∈ Finset.range K) :
        Integrable (fun y ↦ max (tangent φ (p (i + 1)) y - tangent φ (p i) y) 0) m :=
      ((integrable_tangent hm φ _).sub (integrable_tangent hm φ _)).pos_part
    unfold approx
    rw [integral_add (integrable_tangent hm φ _) (integrable_finsetSum _ hterm),
      integral_finsetSum _ hterm]
  rw [hint hμ, hint hν]
  refine add_le_add ?_ (Finset.sum_le_sum fun i _ ↦ ?_)
  · rw [integral_tangent hμ, integral_tangent hν, mul_sub, mul_sub]
    linarith [hmean (p 0)]
  · simp_rw [tangent_sub_tangent]
    exact integral_max_mul_add_zero_le hstop
      (sub_nonneg.2 (hφ.rightDeriv_mono (hp i.le_succ))) _

/-- The grid `k / (N + 1) - N`, `k ≤ 2 N (N + 1)`, of mesh `1 / (N + 1)` on `[-N, N]`. -/
private noncomputable def grid (N k : ℕ) : ℝ := k / (N + 1) - N

private theorem monotone_grid (N : ℕ) : Monotone (grid N) := fun a b hab ↦ by
  unfold grid
  gcongr

private theorem grid_mul_add_one (N : ℕ) : grid N (N * (N + 1)) = 0 := by
  unfold grid
  push_cast
  rw [mul_div_assoc, div_self (by positivity), mul_one, sub_self]

/-- For `|y| ≤ N`, the grid point of index `⌊(y + N) (N + 1)⌋₊ ≤ 2 N (N + 1)` lies in
`(y - 1 / (N + 1), y]`. -/
private theorem grid_floor_spec {y : ℝ} {N : ℕ} (hyN : |y| ≤ N) :
    ⌊(y + N) * (N + 1)⌋₊ ≤ 2 * N * (N + 1) ∧ grid N ⌊(y + N) * (N + 1)⌋₊ ≤ y ∧
      y - 1 / ((N : ℝ) + 1) < grid N ⌊(y + N) * (N + 1)⌋₊ := by
  have hpos : (0 : ℝ) < N + 1 := by positivity
  have ha : 0 ≤ (y + N) * (N + 1) := mul_nonneg (by linarith [neg_abs_le y]) hpos.le
  have h₁ : (⌊(y + N) * (N + 1)⌋₊ : ℝ) ≤ (y + N) * (N + 1) := Nat.floor_le ha
  have h₂ : y + N < (⌊(y + N) * (N + 1)⌋₊ + 1) / (N + 1) := by
    rw [lt_div_iff₀ hpos]
    exact Nat.lt_floor_add_one _
  rw [add_div] at h₂
  refine ⟨Nat.floor_le_of_le ?_, ?_, ?_⟩
  · push_cast
    nlinarith [le_abs_self y]
  · rw [grid, sub_le_iff_le_add, div_le_iff₀ hpos]
    linarith
  · rw [grid]
    linarith

/-- The maxima of the tangent lines of a convex function at the points of the grids of mesh
`1 / (N + 1)` on `[-N, N]` converge pointwise to the function. -/
private theorem tendsto_approx_grid (hφ : ConvexOn ℝ univ φ) (y : ℝ) :
    Tendsto (fun N : ℕ ↦ approx φ (grid N) (2 * N * (N + 1)) y) atTop (𝓝 (φ y)) := by
  set D : ℝ → ℝ := fun t ↦ derivWithin φ (Ioi t) t
  -- The grid point `t N = grid N (k N)` satisfies `y - 1 / (N + 1) < t N ≤ y` once `|y| ≤ N`.
  set k : ℕ → ℕ := fun N ↦ ⌊(y + N) * (N + 1)⌋₊
  set t : ℕ → ℝ := fun N ↦ grid N (k N)
  have hk : ∀ᶠ N : ℕ in atTop,
      k N ≤ 2 * N * (N + 1) ∧ t N ≤ y ∧ y - 1 / ((N : ℝ) + 1) < t N := by
    filter_upwards [eventually_ge_atTop ⌈|y|⌉₊] with N hN
    exact grid_floor_spec ((Nat.le_ceil _).trans (by exact_mod_cast hN))
  have hinv : Tendsto (fun N : ℕ ↦ 1 / ((N : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht : Tendsto t atTop (𝓝 y) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℕ ↦ y - 1 / ((N : ℝ) + 1))
      (by simpa using (tendsto_const_nhds (x := y)).sub hinv) tendsto_const_nhds ?_ ?_
    · filter_upwards [hk] with N hN using hN.2.2.le
    · filter_upwards [hk] with N hN using hN.2.1
  -- The tangent lines at `t N`, evaluated at `y`, converge to `φ y`.
  have hcont : Continuous φ := continuousOn_univ.1 (ConvexOn.continuousOn isOpen_univ hφ)
  have hslope : Tendsto (fun N ↦ D (t N) * (y - t N)) atTop (𝓝 0) := by
    have hgap : Tendsto (fun N ↦ y - t N) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := y)).sub ht
    refine squeeze_zero_norm' ?_ (by simpa using hgap.const_mul (|D (y - 1)| + |D y|))
    filter_upwards [hk] with N hN
    have hinv₁ : 1 / ((N : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [N.cast_nonneg (α := ℝ)]
    have hlo := hφ.rightDeriv_mono (show y - 1 ≤ t N by linarith [hN.2.2])
    have hhi := hφ.rightDeriv_mono hN.2.1
    rw [norm_mul, Real.norm_of_nonneg (sub_nonneg.2 hN.2.1)]
    refine mul_le_mul_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (sub_nonneg.2 hN.2.1)
    · linarith [neg_abs_le (D (y - 1)), abs_nonneg (D y)]
    · linarith [le_abs_self (D y), abs_nonneg (D (y - 1))]
  have htan : Tendsto (fun N ↦ tangent φ (t N) y) atTop (𝓝 (φ y)) := by
    simpa [tangent] using (hcont.continuousAt.tendsto.comp ht).add hslope
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' htan tendsto_const_nhds ?_ ?_
  · filter_upwards [hk] with N hN
    exact (approx_spec hφ (monotone_grid N) y _).1 _ hN.1
  · exact Eventually.of_forall fun N ↦ (approx_spec hφ (monotone_grid N) y _).2.1

/-- **Convex functions and ordered stop-loss transforms.** Let `μ, ν` be probability measures on
`ℝ` with finite first moment whose stop-loss transforms are ordered,
`∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`. If `φ` is convex, integrable under both laws, and
its tangent lines have ordered expectations, in the sense that `φ'₊(t) E_μ X ≤ φ'₊(t) E_ν X` for
the right derivative `φ'₊` of `φ` at every `t`, then `∫ φ dμ ≤ ∫ φ dν`.

The condition on the tangent lines holds when the means agree, and when `φ` is nondecreasing and
`E_μ X ≤ E_ν X`. -/
theorem integral_le_integral_of_integral_max_sub_zero_le [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hφ : ConvexOn ℝ univ φ) (hμ : Integrable id μ)
    (hν : Integrable id ν) (hstop : ∀ t, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν)
    (hmean : ∀ t, derivWithin φ (Ioi t) t * ∫ x, x ∂μ ≤ derivWithin φ (Ioi t) t * ∫ x, x ∂ν)
    (hφμ : Integrable φ μ) (hφν : Integrable φ ν) : ∫ x, φ x ∂μ ≤ ∫ x, φ x ∂ν := by
  set F : ℕ → ℝ → ℝ := fun N ↦ approx φ (grid N) (2 * N * (N + 1))
  -- The approximants lie between `φ` and its tangent line at `0`, a point of every grid.
  have hbound (N : ℕ) (y : ℝ) : ‖F N y‖ ≤ |φ y| + |tangent φ 0 y| := by
    obtain ⟨h₁, h₂, -⟩ := approx_spec hφ (monotone_grid N) y (2 * N * (N + 1))
    have h₀ := h₁ (N * (N + 1)) (Nat.mul_le_mul_right (N + 1) (by omega))
    rw [grid_mul_add_one] at h₀
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [neg_abs_le (tangent φ 0 y), le_abs_self (φ y),
      abs_nonneg (φ y), abs_nonneg (tangent φ 0 y)]
  have hlim {m : Measure ℝ} [IsProbabilityMeasure m] (hm : Integrable id m)
      (hφm : Integrable φ m) : Tendsto (fun N ↦ ∫ y, F N y ∂m) atTop (𝓝 (∫ y, φ y ∂m)) :=
    tendsto_integral_of_dominated_convergence _
      (fun N ↦ (integrable_approx hm _ _).aestronglyMeasurable)
      (hφm.abs.add (integrable_tangent hm φ 0).abs) (fun N ↦ ae_of_all _ (hbound N))
      (ae_of_all _ (tendsto_approx_grid hφ))
  exact le_of_tendsto_of_tendsto' (hlim hμ hφμ) (hlim hν hφν) fun N ↦
    integral_approx_le hφ hμ hν hstop hmean (monotone_grid N) _

end ConvexOn

namespace TauCeti

variable {μ ν ρ : Measure ℝ}

/-- **Stop-loss characterisation of the increasing convex order.** Probability measures on `ℝ` are
in the increasing convex order exactly when both have finite first moment and their stop-loss
transforms are ordered, `∫ (x - t)⁺ dμ ≤ ∫ (x - t)⁺ dν` for every `t`. -/
theorem increasingConvexOrderLE_iff_stopLoss [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IncreasingConvexOrderLE μ ν ↔ Integrable id μ ∧ Integrable id ν ∧
      ∀ t : ℝ, ∫ x, max (x - t) 0 ∂μ ≤ ∫ x, max (x - t) 0 ∂ν := by
  refine ⟨fun h ↦ ⟨h.integrable_left, h.integrable_right, h.integral_max_sub_zero_le⟩, ?_⟩
  rintro ⟨hμ, hν, hstop⟩
  have hmean := integral_id_le_of_integral_max_sub_zero_le hμ hν hstop
  exact ⟨hμ, hν, fun φ hmono hconv hφμ hφν ↦
    hconv.integral_le_integral_of_integral_max_sub_zero_le hμ hν hstop
      (fun _ ↦ mul_le_mul_of_nonneg_left hmean (hmono.monotoneOn _).derivWithin_nonneg) hφμ hφν⟩

/-- The increasing convex order is transitive on probability measures. -/
theorem IncreasingConvexOrderLE.trans [IsProbabilityMeasure μ] [IsFiniteMeasure ν]
    [IsProbabilityMeasure ρ] (h₁ : IncreasingConvexOrderLE μ ν)
    (h₂ : IncreasingConvexOrderLE ν ρ) : IncreasingConvexOrderLE μ ρ :=
  increasingConvexOrderLE_iff_stopLoss.2 ⟨h₁.integrable_left, h₂.integrable_right, fun t ↦
    (h₁.integral_max_sub_zero_le t).trans (h₂.integral_max_sub_zero_le t)⟩

/-- The usual stochastic order implies the increasing convex order between probability measures
with finite first moment. -/
theorem increasingConvexOrderLE_of_cdf_le [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ x, cdf ν x ≤ cdf μ x) (hμ : Integrable id μ) (hν : Integrable id ν) :
    IncreasingConvexOrderLE μ ν :=
  ⟨hμ, hν, fun φ hmono _ hφμ hφν ↦
    Measure.cdf_le_iff_integral_le_of_monotone.1 h φ hmono hφμ hφν⟩

end TauCeti
