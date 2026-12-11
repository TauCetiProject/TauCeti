/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.SecondOrderExpansion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Calculus.MeanValue.Quadratic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Normed.Group.UniformContinuity
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RiemannSums

/-!
# Second-order Taylor sums of maps between normed spaces

For a map `f : E → F` between real normed spaces, write
`R(x, y) = f y - f x - Df(x) (y - x) - ½ D²f(x) (y - x) (y - x)` for its second-order Taylor
remainder. This file controls `R` uniformly and sums it along finite grids.

* `TauCeti.norm_sub_taylor_two_le_of_forall_mem_segment`: if `f` is `C²` on the segment `[x, y]`
  and `D²f` stays within `ε` of `D²f(x)` there, then `‖R(x, y)‖ ≤ ε / 2 * ‖y - x‖²`.
* `TauCeti.exists_pos_forall_norm_sub_taylor_two_le_of_isCompact`: near a compact set on which
  `f` is `C²`, `‖R(x, y)‖ ≤ ε ‖y - x‖²` once `‖y - x‖` is small, uniformly in `x`.
* `TauCeti.tendsto_sub_sum_fderiv_sub_sum_fderiv_fderiv`: along grids in a compact set with
  vanishing increments and bounded quadratic sums `∑ ‖Δx‖²`, the accumulated remainder
  `f (x_n) - f (x_0) - ∑ Df(x_i) Δx_i - ½ ∑ D²f(x_i) Δx_i Δx_i` tends to zero.
* `TauCeti.tendsto_sub_sum_fderiv_sub_sum_fderiv_fderiv_of_eq_add_integral`: for a path
  `x s = x a + σ (w s - w a) + ∫_a^s v` with a continuous driver `w` of bounded quadratic sums
  and an integrable drift `v`, the expansion with respect to the increments of `w` alone,
  `f (x b) - f (x a) - σ ∑ Df(x_i) Δw_i - σ²/2 ∑ D²f(x_i) Δw_i Δw_i`, converges to the drift
  term `∫_a^b Df(x r) (v r) dr`.

These are the deterministic, pathwise steps of Itô's formula for a Brownian motion with an
absolutely continuous drift in several dimensions: there `w` is a Brownian path, whose quadratic
sums are bounded along a subsequence, and the first- and second-order sums are identified with
the stochastic integral and the time integral of the trace of `D²f`. The real one-dimensional
versions, without drift, are in `TauCeti.Analysis.Calculus.Taylor.Partitions`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.
-/

public section

open Set Filter Finset MeasureTheory
open scoped Topology NNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **A second-order Taylor bound along a segment.** If `f` is `C²` at every point of the
segment `[x, y]` and its second derivative stays within `ε` of `D²f(x)` there, then
`‖f y - f x - Df(x) (y - x) - ½ D²f(x) (y - x) (y - x)‖ ≤ ε / 2 * ‖y - x‖ ^ 2`. -/
theorem norm_sub_taylor_two_le_of_forall_mem_segment {f : E → F} {x y : E} {ε : ℝ}
    (hf : ∀ z ∈ segment ℝ x y, ContDiffAt ℝ 2 f z)
    (hε : ∀ z ∈ segment ℝ x y, ‖fderiv ℝ (fderiv ℝ f) z - fderiv ℝ (fderiv ℝ f) x‖ ≤ ε) :
    ‖f y - f x - fderiv ℝ f x (y - x) - (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) x (y - x) (y - x)‖ ≤
      ε / 2 * ‖y - x‖ ^ 2 := by
  have hx : x ∈ segment ℝ x y := left_mem_segment ℝ x y
  set S := fderiv ℝ (fderiv ℝ f) x
  have hsymm : ∀ v w, S v w = S w v := fun v w ↦ ((hf x hx).isSymmSndFDerivAt (by simp)).eq v w
  have hS (w : E) : HasFDerivAt (fun w ↦ S (w - x)) S w := by
    have h := S.hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const x)
    rwa [ContinuousLinearMap.comp_id] at h
  -- The derivative of the remainder, `Df(z) - Df(x) - S (z - x)`, is at most `ε ‖z - x‖`.
  have hD (z : E) (hz : z ∈ segment ℝ x y) :
      ‖fderiv ℝ f z - fderiv ℝ f x - S (z - x)‖ ≤ ε * ‖z - x‖ := by
    have hsub : segment ℝ x z ⊆ segment ℝ x y := (convex_segment x y).segment_subset hx hz
    have h := (convex_segment x z).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun w ↦ fderiv ℝ f w - S (w - x)) (f' := fun w ↦ fderiv ℝ (fderiv ℝ f) w - S)
      (fun w hw ↦ (((hf w (hsub hw)).hasFDerivAt_fderiv le_rfl).sub (hS w)).hasFDerivWithinAt)
      (fun w hw ↦ hε w (hsub hw)) (left_mem_segment ℝ x z) (right_mem_segment ℝ x z)
    simpa [sub_right_comm] using h
  have h := (convex_segment x y).norm_image_sub_sub_le_of_norm_hasFDerivWithin_sub_le
    (f := fun z ↦ f z - f x - fderiv ℝ f x (z - x) - (2⁻¹ : ℝ) • S (z - x) (z - x))
    (f' := fun z ↦ fderiv ℝ f z - fderiv ℝ f x - S (z - x)) (φ := 0) (z := x) (L := ε)
    (fun z hz ↦ (hasFDerivAt_sub_taylor_two hsymm
      ((hf z hz).differentiableAt (by norm_num)).hasFDerivAt).hasFDerivWithinAt)
    (fun z hz ↦ by simpa using hD z hz) hx (right_mem_segment ℝ x y)
  simp only [sub_self, map_zero, zero_apply, smul_zero, sub_zero,
    norm_zero, zero_add] at h
  exact h.trans_eq (by ring)

/-- **A uniform second-order Taylor bound near a compact set.** If `f` is `C²` at every point of
the compact set `s`, then for every `ε > 0` there is `δ > 0` such that
`‖f y - f x - Df(x) (y - x) - ½ D²f(x) (y - x) (y - x)‖ ≤ ε ‖y - x‖ ^ 2` whenever `x ∈ s` and
`‖y - x‖ < δ`; the point `y` need not lie in `s`. -/
theorem exists_pos_forall_norm_sub_taylor_two_le_of_isCompact {f : E → F} {s : Set E}
    (hs : IsCompact s) (hf : ∀ z ∈ s, ContDiffAt ℝ 2 f z) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ s, ∀ y, ‖y - x‖ < δ →
      ‖f y - f x - fderiv ℝ f x (y - x) -
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) x (y - x) (y - x)‖ ≤ ε * ‖y - x‖ ^ 2 := by
  -- `f` is `C²` on an open set containing a uniform thickening of `s`.
  have hU : IsOpen {z | ContDiffAt ℝ 2 f z} :=
    isOpen_iff_mem_nhds.2 fun z hz ↦ hz.eventually (by simp)
  obtain ⟨r, hr, hrU⟩ := hs.exists_thickening_subset_open hU hf
  -- The second derivative is uniformly continuous at `s`.
  have hεU : {p : (E →L[ℝ] E →L[ℝ] F) × (E →L[ℝ] E →L[ℝ] F) | dist p.1 p.2 < ε} ∈
      uniformity (E →L[ℝ] E →L[ℝ] F) := by
    exact Metric.dist_mem_uniformity (α := E →L[ℝ] E →L[ℝ] F) hε
  obtain ⟨η, hη, hosc⟩ := (Metric.mem_uniformity_dist (α := E)).1
    (hs.uniformContinuousAt_of_continuousAt (fderiv ℝ (fderiv ℝ f))
      (fun z hz ↦ (hf z hz).continuousAt_fderiv_fderiv le_rfl) hεU)
  refine ⟨min r η, lt_min hr hη, fun x hx y hy ↦ ?_⟩
  have hseg {z : E} (hz : z ∈ segment ℝ x y) : dist z x < min r η := by
    calc dist z x ≤ dist x y := Metric.mem_closedBall.1 (segment_subset_closedBall_left x y hz)
      _ = ‖y - x‖ := by rw [dist_comm, dist_eq_norm]
      _ < min r η := hy
  refine (norm_sub_taylor_two_le_of_forall_mem_segment (ε := ε)
    (fun z hz ↦ hrU (Metric.mem_thickening_iff.2 ⟨x, hx, (hseg hz).trans_le (min_le_left _ _)⟩))
    fun z hz ↦ ?_).trans (by nlinarith [sq_nonneg ‖y - x‖])
  have h : dist (fderiv ℝ (fderiv ℝ f) x) (fderiv ℝ (fderiv ℝ f) z) < ε :=
    hosc (a := x) (b := z) (by rw [dist_comm]; exact (hseg hz).trans_le (min_le_right _ _)) hx
  rw [dist_comm] at h
  exact (dist_eq_norm (E := E →L[ℝ] E →L[ℝ] F) _ _ ▸ h).le

/-- The endpoint increment minus the first- and second-order Taylor sums is the sum of the
individual second-order Taylor remainders. No regularity or ordering of the grid is needed. -/
theorem sub_sum_fderiv_sub_sum_fderiv_fderiv_eq_sum (f : E → F) (x : ℕ → E) (n : ℕ) :
    f (x n) - f (x 0) - ∑ i ∈ range n, fderiv ℝ f (x i) (x (i + 1) - x i) -
      (2⁻¹ : ℝ) • ∑ i ∈ range n, fderiv ℝ (fderiv ℝ f) (x i) (x (i + 1) - x i) (x (i + 1) - x i) =
      ∑ i ∈ range n, (f (x (i + 1)) - f (x i) - fderiv ℝ f (x i) (x (i + 1) - x i) -
        (2⁻¹ : ℝ) • fderiv ℝ (fderiv ℝ f) (x i) (x (i + 1) - x i) (x (i + 1) - x i)) := by
  rw [← sum_range_sub (fun i ↦ f (x i)), smul_sum, ← sum_sub_distrib, ← sum_sub_distrib]

/-- **Accumulated second-order Taylor remainders.** For `f` that is `C²` at every point of a
compact set and grids eventually confined to that set, with vanishing increments and eventually
bounded quadratic sums `∑ ‖Δx‖²`, the endpoint increment minus the first- and second-order Taylor
sums tends to zero. The grid family may be indexed by any filter, and the grids need not be nested
or ordered. -/
theorem tendsto_sub_sum_fderiv_sub_sum_fderiv_fderiv {f : E → F} {s : Set E} {K : ℝ}
    (hf : ∀ z ∈ s, ContDiffAt ℝ 2 f z) (hs : IsCompact s)
    {ι : Type*} {l : Filter ι} {x : ι → ℕ → E} {n : ι → ℕ} {δ : ι → ℝ}
    (hx : ∀ᶠ k in l, ∀ i < n k, x k i ∈ s)
    (hδ : ∀ᶠ k in l, ∀ i < n k, ‖x k (i + 1) - x k i‖ ≤ δ k)
    (hδ0 : Tendsto δ l (𝓝 0))
    (hQ : ∀ᶠ k in l, ∑ i ∈ range (n k), ‖x k (i + 1) - x k i‖ ^ 2 ≤ K) :
    Tendsto (fun k ↦ f (x k (n k)) - f (x k 0) -
      ∑ i ∈ range (n k), fderiv ℝ f (x k i) (x k (i + 1) - x k i) -
      (2⁻¹ : ℝ) • ∑ i ∈ range (n k),
        fderiv ℝ (fderiv ℝ f) (x k i) (x k (i + 1) - x k i) (x k (i + 1) - x k i)) l (𝓝 0) := by
  simp_rw [sub_sum_fderiv_sub_sum_fderiv_fderiv_eq_sum]
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hε' : 0 < ε / (max K 0 + 1) := by positivity
  obtain ⟨η, hη, hTaylor⟩ := exists_pos_forall_norm_sub_taylor_two_le_of_isCompact hs hf hε'
  filter_upwards [(tendsto_order.1 hδ0).2 η hη, hx, hδ, hQ] with k hk hxk hδk hQk
  rw [dist_zero_right]
  calc _ ≤ ∑ i ∈ range (n k), ε / (max K 0 + 1) * ‖x k (i + 1) - x k i‖ ^ 2 :=
        norm_sum_le_of_le _ fun i hi ↦ hTaylor _ (hxk i (mem_range.1 hi)) _
          ((hδk i (mem_range.1 hi)).trans_lt hk)
    _ ≤ ε / (max K 0 + 1) * max K 0 := by
        rw [← mul_sum]
        gcongr
        exact hQk.trans (le_max_left _ _)
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [le_max_right K 0]

/-- Splitting the increments `Δx = σ Δw + v` of a grid path: the expansion of `f` with respect to
`σ Δw` alone differs from the full second-order expansion by the first-order drift sum
`∑ Df(x_i) v_i` and the second-order cross terms. -/
private theorem sub_smul_sum_fderiv_sub_smul_sum_fderiv_fderiv_eq (f : E → F) (x w v : ℕ → E)
    (σ : ℝ) (n : ℕ) (hx : ∀ i < n, x (i + 1) - x i = σ • (w (i + 1) - w i) + v i) :
    f (x n) - f (x 0) - σ • ∑ i ∈ range n, fderiv ℝ f (x i) (w (i + 1) - w i) -
      (σ ^ 2 / 2) • ∑ i ∈ range n, fderiv ℝ (fderiv ℝ f) (x i) (w (i + 1) - w i) (w (i + 1) - w i) =
    (f (x n) - f (x 0) - ∑ i ∈ range n, fderiv ℝ f (x i) (x (i + 1) - x i) -
      (2⁻¹ : ℝ) • ∑ i ∈ range n, fderiv ℝ (fderiv ℝ f) (x i) (x (i + 1) - x i) (x (i + 1) - x i)) +
    ∑ i ∈ range n, fderiv ℝ f (x i) (v i) +
    ∑ i ∈ range n, (2⁻¹ : ℝ) • (fderiv ℝ (fderiv ℝ f) (x i) (σ • (w (i + 1) - w i)) (v i) +
      fderiv ℝ (fderiv ℝ f) (x i) (v i) (x (i + 1) - x i)) := by
  have h1 : ∑ i ∈ range n, fderiv ℝ f (x i) (x (i + 1) - x i) =
      σ • ∑ i ∈ range n, fderiv ℝ f (x i) (w (i + 1) - w i) +
        ∑ i ∈ range n, fderiv ℝ f (x i) (v i) := by
    rw [smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [hx i (mem_range.1 hi), map_add, map_smul]
  have h2 : ∑ i ∈ range n, fderiv ℝ (fderiv ℝ f) (x i) (x (i + 1) - x i) (x (i + 1) - x i) =
      σ ^ 2 • ∑ i ∈ range n, fderiv ℝ (fderiv ℝ f) (x i) (w (i + 1) - w i) (w (i + 1) - w i) +
      ∑ i ∈ range n, (fderiv ℝ (fderiv ℝ f) (x i) (σ • (w (i + 1) - w i)) (v i) +
        fderiv ℝ (fderiv ℝ f) (x i) (v i) (x (i + 1) - x i)) := by
    rw [smul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi ↦ ?_
    rw [hx i (mem_range.1 hi)]
    simp only [map_add, map_smul, add_apply, smul_apply]
    module
  rw [h1, h2, ← smul_sum]
  module

/-- The second-order cross terms between the increments `σ Δw` and the drift increments `v`
vanish when the increments of `w` and of `x` vanish uniformly and `∑ ‖v_i‖` stays bounded. -/
private theorem tendsto_sum_cross_terms {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {D : ι → ℕ → E →L[ℝ] E →L[ℝ] F} {x w v : ι → ℕ → E} {C V σ : ℝ}
    (hD : ∀ k, ∀ i < n k, ‖D k i‖ ≤ C) (hV : ∀ k, ∑ i ∈ range (n k), ‖v k i‖ ≤ V)
    (hw : Tendsto (fun k ↦ ‖fun i : Fin (n k) ↦ w k (i + 1) - w k i‖) l (𝓝 0))
    (hx : Tendsto (fun k ↦ ‖fun i : Fin (n k) ↦ x k (i + 1) - x k i‖) l (𝓝 0)) :
    Tendsto (fun k ↦ ∑ i ∈ range (n k), (2⁻¹ : ℝ) • (D k i (σ • (w k (i + 1) - w k i)) (v k i) +
      D k i (v k i) (x k (i + 1) - x k i))) l (𝓝 0) := by
  set DW := fun k ↦ ‖fun i : Fin (n k) ↦ w k (i + 1) - w k i‖
  set DX := fun k ↦ ‖fun i : Fin (n k) ↦ x k (i + 1) - x k i‖
  refine squeeze_zero_norm (a := fun k ↦ 2⁻¹ * max C 0 * (|σ| * DW k + DX k) * max V 0)
    (fun k ↦ ?_) ?_
  · have hterm (i : ℕ) (hi : i ∈ range (n k)) :
        ‖(2⁻¹ : ℝ) • (D k i (σ • (w k (i + 1) - w k i)) (v k i) +
          D k i (v k i) (x k (i + 1) - x k i))‖ ≤
          2⁻¹ * max C 0 * (|σ| * DW k + DX k) * ‖v k i‖ := by
      have hi := mem_range.1 hi
      have hW : ‖w k (i + 1) - w k i‖ ≤ DW k :=
        norm_le_pi_norm (fun j : Fin (n k) ↦ w k (j + 1) - w k j) ⟨i, hi⟩
      have hX : ‖x k (i + 1) - x k i‖ ≤ DX k :=
        norm_le_pi_norm (fun j : Fin (n k) ↦ x k (j + 1) - x k j) ⟨i, hi⟩
      have hDi : ‖D k i‖ ≤ max C 0 := (hD k i hi).trans (le_max_left _ _)
      have h1 := (D k i).le_opNorm₂ (σ • (w k (i + 1) - w k i)) (v k i)
      have h2 := (D k i).le_opNorm₂ (v k i) (x k (i + 1) - x k i)
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)).trans ?_
      have hv := norm_nonneg (v k i)
      have hD0 := norm_nonneg (D k i)
      have hσ := abs_nonneg σ
      have hw0 := norm_nonneg (w k (i + 1) - w k i)
      have hx0 := norm_nonneg (x k (i + 1) - x k i)
      calc 2⁻¹ * (‖D k i (σ • (w k (i + 1) - w k i)) (v k i)‖ +
            ‖D k i (v k i) (x k (i + 1) - x k i)‖)
          ≤ 2⁻¹ * (‖D k i‖ * (|σ| * ‖w k (i + 1) - w k i‖) * ‖v k i‖ +
            ‖D k i‖ * ‖v k i‖ * ‖x k (i + 1) - x k i‖) := by
            rw [norm_smul, Real.norm_eq_abs] at h1
            gcongr
        _ ≤ 2⁻¹ * (max C 0 * (|σ| * DW k) * ‖v k i‖ + max C 0 * ‖v k i‖ * DX k) := by
            gcongr
        _ = _ := by ring
    calc _ ≤ ∑ i ∈ range (n k), 2⁻¹ * max C 0 * (|σ| * DW k + DX k) * ‖v k i‖ :=
          norm_sum_le_of_le _ hterm
      _ = 2⁻¹ * max C 0 * (|σ| * DW k + DX k) * ∑ i ∈ range (n k), ‖v k i‖ := by
          rw [mul_sum]
      _ ≤ _ := by
          have : 0 ≤ |σ| * DW k + DX k := by positivity
          gcongr
          exact (hV k).trans (le_max_left _ _)
  · simpa using (((hw.const_mul |σ|).add hx).const_mul (2⁻¹ * max C 0)).mul_const (max V 0)

omit [NormedSpace ℝ E] in
/-- Increments of a function continuous on `[a, b]` along vanishing-mesh grids in `[a, b]`
vanish uniformly. -/
private theorem tendsto_norm_sub_of_continuousOn {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    {t : ι → ℕ → ℝ≥0} {a b : ℝ≥0} {y : ℝ≥0 → E} (hy : ContinuousOn y (Icc a b))
    (ht : ∀ k, MonotoneOn (t k) (Set.Iic (n k))) (hmem : ∀ k, ∀ i ≤ n k, t k i ∈ Icc a b)
    {δ : ι → ℝ} (hmesh : ∀ k, ∀ i < n k, (t k (i + 1) : ℝ) - t k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) :
    Tendsto (fun k ↦ ‖fun i : Fin (n k) ↦ y (t k ((i : ℕ) + 1)) - y (t k i)‖) l (𝓝 0) :=
  (isCompact_Icc.uniformContinuousOn_of_continuous hy).tendsto_norm_sub_of_dist_le
    (x := fun k (i : Fin (n k)) ↦ t k i) (y := fun k (i : Fin (n k)) ↦ t k ((i : ℕ) + 1))
    (.of_forall fun k i ↦ hmem k i i.isLt.le) (.of_forall fun k i ↦ hmem k (i + 1) i.isLt)
    (.of_forall fun k i ↦ by
      have hle : t k i ≤ t k (i + 1) :=
        ht k (Set.mem_Iic.2 i.isLt.le) (Set.mem_Iic.2 i.isLt) (Nat.le_succ i)
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (by exact_mod_cast hle))]
      exact hmesh k i i.isLt) hδ

/-- The integrals of a function over the cells of a monotone grid of `[a, b]` have total norm at
most the integral of its norm over `[a, b]`. -/
private theorem sum_norm_integral_le {v : ℝ≥0 → E} {a b : ℝ≥0}
    (hv : IntervalIntegrable (fun r : ℝ ↦ v r.toNNReal) volume a b) {n : ℕ} {t : ℕ → ℝ≥0}
    (ht : MonotoneOn t (Set.Iic n)) (ha : t 0 = a) (hb : t n = b) :
    ∑ i ∈ range n, ‖∫ r in (t i : ℝ)..t (i + 1), v r.toNNReal‖ ≤
      ∫ r in (a : ℝ)..b, ‖v r.toNNReal‖ := by
  calc _ ≤ ∑ i ∈ range n, ∫ r in (t i : ℝ)..t (i + 1), ‖v r.toNNReal‖ :=
        sum_le_sum fun i hi ↦ by
          have hle : t i ≤ t (i + 1) :=
            ht (Set.mem_Iic.2 (mem_range.1 hi).le) (Set.mem_Iic.2 (mem_range.1 hi)) (Nat.le_succ i)
          exact intervalIntegral.norm_integral_le_integral_norm (by exact_mod_cast hle)
    _ = _ := sum_integral_adjacent_intervals_of_monotoneOn hv.norm ht ha hb

/-- Quadratic sums of the increments `Δx = σ Δw + Δv` are bounded by those of `Δw` and the
total norm of `Δv`. -/
private theorem sum_norm_sq_le_of_eq_smul_add {n : ℕ} {Δx Δw Δv : ℕ → E} {σ K V : ℝ}
    (h : ∀ i < n, Δx i = σ • Δw i + Δv i) (hK : ∑ i ∈ range n, ‖Δw i‖ ^ 2 ≤ K)
    (hV : ∑ i ∈ range n, ‖Δv i‖ ≤ V) :
    ∑ i ∈ range n, ‖Δx i‖ ^ 2 ≤ 2 * σ ^ 2 * K + 2 * V ^ 2 := by
  have hV0 : 0 ≤ V := (sum_nonneg fun i _ ↦ norm_nonneg (Δv i)).trans hV
  calc ∑ i ∈ range n, ‖Δx i‖ ^ 2
      ≤ ∑ i ∈ range n, (2 * σ ^ 2 * ‖Δw i‖ ^ 2 + 2 * V * ‖Δv i‖) :=
        sum_le_sum fun i hi ↦ by
          have h1 := norm_add_le (σ • Δw i) (Δv i)
          have h2 : ‖Δv i‖ ≤ V := (single_le_sum (fun j _ ↦ norm_nonneg (Δv j)) hi).trans hV
          rw [norm_smul, Real.norm_eq_abs] at h1
          rw [h i (mem_range.1 hi)]
          have h3 := norm_nonneg (σ • Δw i + Δv i)
          nlinarith [sq_abs σ, norm_nonneg (Δv i), abs_nonneg σ, norm_nonneg (Δw i),
            sq_nonneg (|σ| * ‖Δw i‖ - ‖Δv i‖)]
    _ = 2 * σ ^ 2 * ∑ i ∈ range n, ‖Δw i‖ ^ 2 + 2 * V * ∑ i ∈ range n, ‖Δv i‖ := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ 2 * σ ^ 2 * K + 2 * V ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left hK (by positivity : (0 : ℝ) ≤ 2 * σ ^ 2)
        have h2 := mul_le_mul_of_nonneg_left hV (by positivity : 0 ≤ 2 * V)
        nlinarith

/-- A path `x s = x a + σ (w s - w a) + ∫_a^s v` on `[a, b]` with a continuous driver and an
interval integrable drift is continuous, and its increments split into driver and drift
increments. -/
private theorem continuousOn_and_sub_eq_of_eq_add_integral {x w v : ℝ≥0 → E}
    {σ : ℝ} {a b : ℝ≥0} (hab : a ≤ b) (hw : ContinuousOn w (Icc a b))
    (hv : IntervalIntegrable (fun r : ℝ ↦ v r.toNNReal) volume a b)
    (hx : ∀ s ∈ Icc a b, x s = x a + σ • (w s - w a) + ∫ r in (a : ℝ)..s, v r.toNNReal) :
    ContinuousOn x (Icc a b) ∧ ∀ c ∈ Icc a b, ∀ d ∈ Icc a b,
      x d - x c = σ • (w d - w c) + ∫ r in (c : ℝ)..d, v r.toNNReal := by
  have huIcc {s : ℝ≥0} (hs : s ∈ Icc a b) : (s : ℝ) ∈ uIcc (a : ℝ) b := by
    rw [Set.uIcc_of_le (by exact_mod_cast hab)]
    exact ⟨by exact_mod_cast hs.1, by exact_mod_cast hs.2⟩
  have hint {c d : ℝ≥0} (hc : c ∈ Icc a b) (hd : d ∈ Icc a b) :
      IntervalIntegrable (fun r : ℝ ↦ v r.toNNReal) volume c d :=
    hv.mono_set (uIcc_subset_uIcc (huIcc hc) (huIcc hd))
  refine ⟨ContinuousOn.congr ?_ hx, fun c hc d hd ↦ ?_⟩
  · exact (continuousOn_const.add (continuousOn_const.smul (hw.sub continuousOn_const))).add
      ((intervalIntegral.continuousOn_primitive_interval' hv left_mem_uIcc).comp
        NNReal.continuous_coe.continuousOn fun s hs ↦ huIcc hs)
  · have hsub := intervalIntegral.integral_interval_sub_left
      (hint (left_mem_Icc.2 hab) hd) (hint (left_mem_Icc.2 hab) hc)
    rw [hx _ hd, hx _ hc, ← hsub]
    module

/-- **Second-order Taylor sums along a path with an absolutely continuous drift.** Let
`x s = x a + σ (w s - w a) + ∫_a^s v` on `[a, b]`, where the driver `w` is continuous and the drift
`v` is interval integrable, and let `f` be `C²` at every point of the path. Along vanishing-mesh
partitions of `[a, b]` on which the quadratic sums `∑ ‖Δw‖²` of the driver are eventually bounded,
the expansion of `f` with respect to the driver increments alone,

`f (x b) - f (x a) - σ ∑ᵢ Df(x tᵢ) Δwᵢ - σ² / 2 ∑ᵢ D²f(x tᵢ) Δwᵢ Δwᵢ`,

converges to the drift term `∫_a^b Df(x r) (v r) dr`. -/
theorem tendsto_sub_sum_fderiv_sub_sum_fderiv_fderiv_of_eq_add_integral
    [CompleteSpace E] [CompleteSpace F] {f : E → F} {x w v : ℝ≥0 → E} {σ : ℝ} {a b : ℝ≥0}
    (hf : ∀ s ∈ Icc a b, ContDiffAt ℝ 2 f (x s)) (hw : ContinuousOn w (Icc a b))
    (hv : IntervalIntegrable (fun r : ℝ ↦ v r.toNNReal) volume a b)
    (hx : ∀ s ∈ Icc a b, x s = x a + σ • (w s - w a) + ∫ r in (a : ℝ)..s, v r.toNNReal)
    {ι : Type*} {l : Filter ι} {n : ι → ℕ} {t : ι → ℕ → ℝ≥0}
    (ht : ∀ k, MonotoneOn (t k) (Set.Iic (n k))) (ha : ∀ k, t k 0 = a) (hb : ∀ k, t k (n k) = b)
    {δ : ι → ℝ} (hmesh : ∀ k, ∀ i < n k, (t k (i + 1) : ℝ) - t k i ≤ δ k)
    (hδ : Tendsto δ l (𝓝 0)) {K : ℝ}
    (hQ : ∀ᶠ k in l, ∑ i ∈ range (n k), ‖w (t k (i + 1)) - w (t k i)‖ ^ 2 ≤ K) :
    Tendsto (fun k ↦ f (x b) - f (x a) -
      σ • ∑ i ∈ range (n k), fderiv ℝ f (x (t k i)) (w (t k (i + 1)) - w (t k i)) -
      (σ ^ 2 / 2) • ∑ i ∈ range (n k), fderiv ℝ (fderiv ℝ f) (x (t k i))
        (w (t k (i + 1)) - w (t k i)) (w (t k (i + 1)) - w (t k i))) l
      (𝓝 (∫ r in (a : ℝ)..b, fderiv ℝ f (x r.toNNReal) (v r.toNNReal))) := by
  by_cases hab : a ≤ b
  swap
  · have : IsEmpty ι := ⟨fun k ↦ hab (by
      simpa [ha k, hb k] using ht k (mem_Iic.mpr (Nat.zero_le _)) self_mem_Iic (Nat.zero_le _))⟩
    simp [Subsingleton.elim l ⊥]
  have hmem k i (hi : i ≤ n k) : t k i ∈ Icc a b :=
    ⟨by simpa [ha k] using ht k (mem_Iic.mpr (Nat.zero_le _)) (mem_Iic.mpr hi) (Nat.zero_le i),
      by simpa [hb k] using ht k (mem_Iic.mpr hi) self_mem_Iic hi⟩
  -- The path is continuous, and its increments split into driver and drift increments.
  obtain ⟨hxc, hsplit⟩ := continuousOn_and_sub_eq_of_eq_add_integral hab hw hv hx
  set ΔV : ι → ℕ → E := fun k i ↦ ∫ r in (t k i : ℝ)..t k (i + 1), v r.toNNReal
  have hΔ k i (hi : i < n k) :
      x (t k (i + 1)) - x (t k i) = σ • (w (t k (i + 1)) - w (t k i)) + ΔV k i :=
    hsplit _ (hmem k i hi.le) _ (hmem k (i + 1) hi)
  -- The drift increments have total norm at most `V = ∫_a^b ‖v‖`.
  set V := ∫ r in (a : ℝ)..b, ‖v r.toNNReal‖
  have hVsum k : ∑ i ∈ range (n k), ‖ΔV k i‖ ≤ V := sum_norm_integral_le hv (ht k) (ha k) (hb k)
  -- The second-order Taylor remainders with respect to the full increments vanish.
  have hT := tendsto_sub_sum_fderiv_sub_sum_fderiv_fderiv (f := f) (s := x '' Icc a b)
    (K := 2 * σ ^ 2 * K + 2 * V ^ 2) (x := fun k i ↦ x (t k i)) (n := n)
    (fun _ ⟨s, hs, hsx⟩ ↦ hsx ▸ hf s hs) (isCompact_Icc.image_of_continuousOn hxc)
    (.of_forall fun k i hi ↦ mem_image_of_mem x (hmem k i hi.le))
    (.of_forall fun k i hi ↦
      norm_le_pi_norm (fun j : Fin (n k) ↦ x (t k ((j : ℕ) + 1)) - x (t k j)) ⟨i, hi⟩)
    (tendsto_norm_sub_of_continuousOn hxc ht hmem hmesh hδ)
    (hQ.mono fun k hk ↦ sum_norm_sq_le_of_eq_smul_add (hΔ k) hk (hVsum k))
  -- The first-order drift sums are Riemann sums for the drift term.
  have hR := ContinuousOn.tendsto_sum_apply_integral_toNNReal (φ := fun s ↦ fderiv ℝ f (x s))
    (fun s hs ↦ ((hf s hs).continuousAt_fderiv (by norm_num)).comp_continuousWithinAt (hxc s hs))
    hv ht ha hb (ξ := t)
    (fun k i hi ↦ ⟨le_rfl, ht k (Set.mem_Iic.2 hi.le) (Set.mem_Iic.2 hi) (Nat.le_succ i)⟩)
    hmesh hδ
  -- The second-order cross terms between driver and drift increments vanish.
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun s ↦ fderiv ℝ (fderiv ℝ f) (x s))
    (fun s hs ↦ by
      exact ((hf s hs).continuousAt_fderiv_fderiv le_rfl).comp_continuousWithinAt (hxc s hs))
  have hM := tendsto_sum_cross_terms (D := fun k i ↦ fderiv ℝ (fderiv ℝ f) (x (t k i)))
    (x := fun k i ↦ x (t k i)) (w := fun k i ↦ w (t k i)) (v := ΔV) (σ := σ)
    (fun k i hi ↦ hC _ (hmem k i hi.le)) hVsum
    (tendsto_norm_sub_of_continuousOn hw ht hmem hmesh hδ)
    (tendsto_norm_sub_of_continuousOn hxc ht hmem hmesh hδ)
  have key k := sub_smul_sum_fderiv_sub_smul_sum_fderiv_fderiv_eq f (fun i ↦ x (t k i))
    (fun i ↦ w (t k i)) (ΔV k) σ (n k) (hΔ k)
  simp only [ha, hb] at key hT
  have hlim := (hT.add hR).add hM
  rw [zero_add, add_zero] at hlim
  exact hlim.congr fun k ↦ (key k).symm

end TauCeti
