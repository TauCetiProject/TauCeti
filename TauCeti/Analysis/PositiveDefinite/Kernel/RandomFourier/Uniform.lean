/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Analysis.PositiveDefinite.Kernel.RandomFourier.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Normed.Module.CoveringNumber
import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.Probability.Moments.Sample.Mean

/-!
# The uniform error of random Fourier features

Let `Λ` be a probability measure on a real inner product space `E` of finite dimension `d`, with
`σ² = ∫ ‖ω‖² dΛ < ∞`, and `k(x, y) = ∫ cos ⟪ω, x - y⟫ dΛ(ω)`. For a bounded set `M` and
`0 < ε ≤ σ diam M`, the random Fourier feature kernel of `D` independent features satisfies

`P (∃ x y ∈ M, ε ≤ |rffKernel s x y - k(x, y)|) ≤ 98 (σ diam M / ε)² exp (-D ε² / (32 (d + 1)))`.

## Main results

* `TauCeti.measureReal_exists_le_abs_rffKernel_sub_le`: the uniform bound, for
  `0 < ε ≤ σ diam M`.

## Implementation notes

The random kernel is not a function of `x - y`, so the net consists of the pairs of points of an
`r`-net of `M`. If the error is less than `3 ε / 4` at these pairs, and the Lipschitz constant
`2 D⁻¹ ∑ⱼ ‖ωⱼ‖ + ∫ ‖ω‖ dΛ` of the error is less than `ε / (8 r)`, then the error is less than `ε` on
`M × M`. Hoeffding's inequality bounds the probability of the first exception, and Markov's
inequality for the square of the Lipschitz constant that of the second.

The proof of Sutherland and Schneider splits `ε` into two halves, bounds the second moment of the
Lipschitz constant by `3 σ²`, and optimizes `r`. In that second moment, the mean over the phases is
taken with the points `x` and `y` fixed, while the points at which the gradient is largest depend on
the phases. Here the second moment is bounded by `9 σ²` without this step. The uneven split of `ε`
compensates for the larger constant: at `3 ε / 4` the exponent of Hoeffding's inequality is
`(9 / 4) (d + 1)` times the exponent of the claim, which leaves room for a net of radius
`r = ε √(q / 6) / σ`, where `q` is the claimed bound divided by `98`.

## References

* A. Rahimi and B. Recht, *Random features for large-scale kernel machines*, Advances in Neural
  Information Processing Systems 20 (2007), Claim 1.
* D. J. Sutherland and J. Schneider, *On the error of random Fourier features*, Proceedings of the
  31st Conference on Uncertainty in Artificial Intelligence (2015), arXiv:1506.02785,
  Proposition 2.
-/

public section

open Metric MeasureTheory Module Real
open TauCeti.Probability
open scoped NNReal RealInnerProductSpace

namespace TauCeti

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] {Λ : Measure E}

omit [InnerProductSpace ℝ E] in
/-- The second moment of `2 ‖ω‖ + m`, for `m` the mean of `‖ω‖`, is at most nine times the second
moment of `‖ω‖`. -/
private theorem integral_two_mul_norm_add_sq_le [IsProbabilityMeasure Λ]
    (hΛ : MemLp (fun ω : E ↦ ‖ω‖) 2 Λ) :
    ∫ ω, (2 * ‖ω‖ + ∫ ω', ‖ω'‖ ∂Λ) ^ 2 ∂Λ ≤ 9 * ∫ ω, ‖ω‖ ^ 2 ∂Λ := by
  set m := ∫ ω, ‖ω‖ ∂Λ
  have h₁ : Integrable (fun ω : E ↦ ‖ω‖) Λ := hΛ.integrable one_le_two
  have h₂ : Integrable (fun ω : E ↦ ‖ω‖ ^ 2) Λ := hΛ.integrable_sq
  have hexp (a b : ℝ) : ∫ ω, (a * ‖ω‖ + b) ^ 2 ∂Λ =
      a ^ 2 * ∫ ω, ‖ω‖ ^ 2 ∂Λ + 2 * a * b * m + b ^ 2 := by
    have h (ω : E) : (a * ‖ω‖ + b) ^ 2 =
        a ^ 2 * ‖ω‖ ^ 2 + (2 * a * b * ‖ω‖ + b ^ 2) := by ring
    have h₃ : Integrable (fun ω : E ↦ 2 * a * b * ‖ω‖ + b ^ 2) Λ :=
      (h₁.const_mul _).add (integrable_const _)
    simp only [h]
    rw [integral_add (h₂.const_mul _) h₃,
      integral_add (h₁.const_mul _) (integrable_const _), integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, one_smul, add_assoc]
  -- The variance of `‖ω‖` is nonnegative.
  have hvar : 0 ≤ ∫ ω, (1 * ‖ω‖ + -m) ^ 2 ∂Λ := integral_nonneg fun ω ↦ sq_nonneg _
  rw [hexp] at hvar ⊢
  nlinarith

omit [InnerProductSpace ℝ E] in
/-- Markov's inequality for the square of the Lipschitz constant of the error. -/
private theorem measureReal_le_two_mul_finiteMean_norm_add_le [Nonempty ι]
    [IsProbabilityMeasure Λ] (hΛ : MemLp (fun ω : E ↦ ‖ω‖) 2 Λ) {t : ℝ} (ht : 0 < t) :
    (Measure.pi fun _ : ι ↦ Λ.prod (uniformMeasure 0 (2 * π))).real
        {s | t ≤ 2 * finiteMean ℝ (fun j ↦ ‖(s j).1‖) + ∫ ω, ‖ω‖ ∂Λ} ≤
      9 * (∫ ω, ‖ω‖ ^ 2 ∂Λ) / t ^ 2 := by
  have := isProbabilityMeasure_uniformMeasure two_pi_pos
  set m := ∫ ω, ‖ω‖ ∂Λ
  set P := Λ.prod (uniformMeasure 0 (2 * π))
  have hD : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hint : Integrable (fun p : E × ℝ ↦ (2 * ‖p.1‖ + m) ^ 2) P :=
    ((hΛ.const_mul 2).add (memLp_const m)).integrable_sq.comp_fst _
  -- The square of the mean is at most the mean of the squares.
  have hsq (s : ι → E × ℝ) : (2 * finiteMean ℝ (fun j ↦ ‖(s j).1‖) + m) ^ 2 ≤
      finiteMean ℝ fun j ↦ (2 * ‖(s j).1‖ + m) ^ 2 := by
    have h : 2 * finiteMean ℝ (fun j ↦ ‖(s j).1‖) + m =
        (Fintype.card ι : ℝ)⁻¹ * ∑ j, (2 * ‖(s j).1‖ + m) := by
      rw [finiteMean_eq_inv_smul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul, smul_eq_mul]
      field_simp
    rw [h, finiteMean_eq_inv_smul_sum, smul_eq_mul, mul_pow, sq (Fintype.card ι : ℝ)⁻¹, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [inv_mul_le_iff₀ hD]
    exact sq_sum_le_card_mul_sum_sq
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := Measure.pi fun _ : ι ↦ P)
    (.of_forall fun s ↦ (sq_nonneg _).trans (hsq s))
    (memLp_one_iff_integrable.1 (memLp_one_iff_integrable.2 hint).finiteMean_pi) (t ^ 2)
  rw [integral_finiteMean_pi hint, integral_fun_fst fun ω ↦ (2 * ‖ω‖ + m) ^ 2, probReal_univ,
    one_smul] at hmarkov
  rw [le_div_iff₀' (by positivity)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono fun s hs ↦ ?_) (by positivity)).trans
    (hmarkov.trans (integral_two_mul_norm_add_sq_le hΛ))
  exact (pow_le_pow_left₀ ht.le hs 2).trans (hsq s)

/-- The union bound over the pairs of points of a finite set, at three quarters of the error. -/
private theorem measureReal_exists_mem_finset_le [OpensMeasurableSpace E]
    [IsProbabilityMeasure Λ] (N : Finset E) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : ι ↦ Λ.prod (uniformMeasure 0 (2 * π))).real
        {s | ∃ x ∈ N, ∃ y ∈ N, 3 / 4 * ε ≤ |rffKernel s x y - ∫ ω, cos ⟪ω, x - y⟫ ∂Λ|} ≤
      2 * (N.card : ℝ) ^ 2 * exp (-(9 / 4 * (Fintype.card ι * ε ^ 2 / 32))) := by
  have := isProbabilityMeasure_uniformMeasure two_pi_pos
  have hset : {s : ι → E × ℝ | ∃ x ∈ N, ∃ y ∈ N,
      3 / 4 * ε ≤ |rffKernel s x y - ∫ ω, cos ⟪ω, x - y⟫ ∂Λ|} =
      ⋃ p ∈ N ×ˢ N, {s | 3 / 4 * ε ≤ |rffKernel s p.1 p.2 - ∫ ω, cos ⟪ω, p.1 - p.2⟫ ∂Λ|} := by
    ext s
    simp [and_assoc]
  rw [hset]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun p _ ↦
    measureReal_le_abs_rffKernel_sub_le p.1 p.2 (by positivity)).trans_eq ?_)
  rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul]
  push_cast
  ring_nf

/-- The choice of the radius of the net: its cardinality is absorbed by the exponential. -/
private theorem two_mul_sq_mul_exp_le {A H q n : ℝ} {d : ℕ} (hA : 1 ≤ A)
    (hq : q = A ^ 2 * exp (-H)) (hq1 : 98 * q < 1) (hn0 : 0 ≤ n)
    (hn : n ≤ (1 + 2 * (A / √(q / 6))) ^ d) :
    2 * n ^ 2 * exp (-(9 / 4 * ((d + 1) * H))) ≤ 2 * q := by
  have hA2 : 1 ≤ A ^ 2 := one_le_pow₀ hA
  have hq0 : 0 < q := hq ▸ by positivity
  have hexp : exp (-H) ≤ q := hq ▸ le_mul_of_one_le_left (exp_pos _).le hA2
  have hH1 : 98 ≤ exp H := by
    have h : exp H * exp (-H) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    nlinarith [exp_pos H]
  have hH : 0 ≤ H := one_le_exp_iff.1 (by linarith)
  set τ := √(q / 6)
  have hτ : 0 < τ := sqrt_pos.2 (by positivity)
  have hτ2 : τ ^ 2 = q / 6 := sq_sqrt (by positivity)
  have hAτ : 1 ≤ A / τ := (one_le_div hτ).2 (by nlinarith)
  have hbase : (1 + 2 * (A / τ)) ^ 2 ≤ exp (2 * H) := calc
    (1 + 2 * (A / τ)) ^ 2 ≤ 9 * (A / τ) ^ 2 := by nlinarith
    _ = 54 * exp H := by
      rw [div_pow, hτ2, hq, exp_neg]
      field_simp
      norm_num
    _ ≤ exp (2 * H) := by rw [two_mul, exp_add]; nlinarith [exp_pos H]
  have hn2 : n ^ 2 ≤ exp (2 * (d * H)) := calc
    n ^ 2 ≤ ((1 + 2 * (A / τ)) ^ 2) ^ d := by
      rw [pow_right_comm]
      exact pow_le_pow_left₀ hn0 hn 2
    _ ≤ exp (2 * H) ^ d := pow_le_pow_left₀ (by positivity) hbase d
    _ = exp (2 * (d * H)) := by
      rw [← exp_natCast_mul]
      ring_nf
  have hd : 0 ≤ d * H := by positivity
  calc 2 * n ^ 2 * exp (-(9 / 4 * ((d + 1) * H)))
      ≤ 2 * exp (2 * (d * H)) * exp (-(9 / 4 * ((d + 1) * H))) := by gcongr
    _ = 2 * exp (2 * (d * H) + -(9 / 4 * ((d + 1) * H))) := by rw [mul_assoc, ← exp_add]
    _ ≤ 2 * exp (-H) := by
      gcongr
      linarith
    _ ≤ 2 * q := by gcongr

/-- The bound of Markov's inequality at the radius `ε √(q / 6) / σ` of the net. -/
private theorem nine_mul_sq_div_sq_eq {ε σ q : ℝ} (hε : 0 < ε) (hσ : 0 < σ) (hq : 0 < q) :
    9 * σ ^ 2 / (ε / (8 * (ε * √(q / 6) / σ))) ^ 2 = 96 * q := by
  field_simp
  rw [sq_sqrt (by positivity)]
  ring

/-- Off the two exceptional events the error is less than `ε` on the whole set. -/
private theorem abs_rffKernel_sub_lt [OpensMeasurableSpace E] [IsFiniteMeasure Λ]
    (hΛ : Integrable (fun ω : E ↦ ‖ω‖) Λ) {s : ι → E × ℝ} {ε r : ℝ} {x y x' y' : E} (hr : 0 < r)
    (hx : ‖x - x'‖ ≤ r) (hy : ‖y - y'‖ ≤ r)
    (hL : 2 * finiteMean ℝ (fun j ↦ ‖(s j).1‖) + ∫ ω, ‖ω‖ ∂Λ < ε / (8 * r))
    (hN : |rffKernel s x' y' - ∫ ω, cos ⟪ω, x' - y'⟫ ∂Λ| < 3 / 4 * ε) :
    |rffKernel s x y - ∫ ω, cos ⟪ω, x - y⟫ ∂Λ| < ε := by
  have h₁ := abs_rffKernel_sub_rffKernel_le s x y x' y'
  have h₂ := abs_integral_cos_inner_sub_sub_le hΛ x' y' x y
  rw [norm_sub_rev x', norm_sub_rev y'] at h₂
  set K := ∫ ω, cos ⟪ω, x - y⟫ ∂Λ
  set K' := ∫ ω, cos ⟪ω, x' - y'⟫ ∂Λ
  set S := finiteMean ℝ fun j ↦ ‖(s j).1‖ with hS
  have hS0 : 0 ≤ S := by
    rw [hS, finiteMean_eq_inv_smul_sum, smul_eq_mul]
    positivity
  have hm0 : 0 ≤ ∫ ω, ‖ω‖ ∂Λ := integral_nonneg fun ω ↦ norm_nonneg ω
  rw [lt_div_iff₀ (by positivity)] at hL
  have hδ : (2 * S + ∫ ω, ‖ω‖ ∂Λ) * (‖x - x'‖ + ‖y - y'‖) ≤
      (2 * S + ∫ ω, ‖ω‖ ∂Λ) * (2 * r) := by gcongr; linarith
  rw [abs_lt] at hN ⊢
  rw [abs_le] at h₁ h₂
  constructor <;> linarith

/-- The two events of the uniform bound, for a finite `r`-net of the set: the error is large at a
pair of points of the net, or the error has a large Lipschitz constant. -/
private theorem measureReal_exists_le_of_isCover [Nonempty ι] [OpensMeasurableSpace E]
    [IsProbabilityMeasure Λ] (hΛ : MemLp (fun ω : E ↦ ‖ω‖) 2 Λ)
    {M : Set E} {N : Finset E} {r : ℝ≥0} (hr : 0 < r) (hN : IsCover r M N) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : ι ↦ Λ.prod (uniformMeasure 0 (2 * π))).real
        {s | ∃ x ∈ M, ∃ y ∈ M, ε ≤ |rffKernel s x y - ∫ ω, cos ⟪ω, x - y⟫ ∂Λ|} ≤
      2 * (N.card : ℝ) ^ 2 * exp (-(9 / 4 * (Fintype.card ι * ε ^ 2 / 32))) +
        9 * (∫ ω, ‖ω‖ ^ 2 ∂Λ) / (ε / (8 * r)) ^ 2 := by
  have := isProbabilityMeasure_uniformMeasure two_pi_pos
  have hsub : {s : ι → E × ℝ | ∃ x ∈ M, ∃ y ∈ M,
      ε ≤ |rffKernel s x y - ∫ ω, cos ⟪ω, x - y⟫ ∂Λ|} ⊆
      {s | ∃ x ∈ N, ∃ y ∈ N, 3 / 4 * ε ≤ |rffKernel s x y - ∫ ω, cos ⟪ω, x - y⟫ ∂Λ|} ∪
      {s | ε / (8 * r) ≤ 2 * finiteMean ℝ (fun j ↦ ‖(s j).1‖) + ∫ ω, ‖ω‖ ∂Λ} := by
    rintro s ⟨x, hx, y, hy, h⟩
    by_contra hs
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and, not_le] at hs
    obtain ⟨x', hx', hxx'⟩ := hN hx
    obtain ⟨y', hy', hyy'⟩ := hN hy
    refine h.not_gt (abs_rffKernel_sub_lt (hΛ.integrable one_le_two) hr ?_ ?_ hs.2
      (hs.1 x' hx' y' hy'))
    · rw [← dist_eq_norm]
      exact edist_le_coe.1 hxx'
    · rw [← dist_eq_norm]
      exact edist_le_coe.1 hyy'
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_exists_mem_finset_le N hε.le)
      (measureReal_le_two_mul_finiteMean_norm_add_le hΛ (by positivity))))

/-- **The uniform error of random Fourier features**: let `Λ` be a probability measure on a real
inner product space of finite dimension `d`, with `σ² = ∫ ‖ω‖² dΛ`, and let `0 < ε ≤ σ diam M`. For
`D` independent pairs of a frequency with law `Λ` and a phase uniform on `[0, 2π]`, the error of the
random kernel is at least `ε` somewhere on `M × M` with probability at most
`98 (σ diam M / ε)² exp (-D ε² / (32 (d + 1)))`.

If `Λ` has no second moment or `M` is unbounded, then `σ = 0` or `diam M = 0` in Lean, and no `ε`
satisfies the condition. -/
theorem measureReal_exists_le_abs_rffKernel_sub_le [FiniteDimensional ℝ E]
    [OpensMeasurableSpace E] [IsProbabilityMeasure Λ] {M : Set E} {ε : ℝ} (hε : 0 < ε)
    (hεM : ε ≤ √(∫ ω, ‖ω‖ ^ 2 ∂Λ) * diam M) :
    (Measure.pi fun _ : ι ↦ Λ.prod (uniformMeasure 0 (2 * π))).real
        {s | ∃ x ∈ M, ∃ y ∈ M, ε ≤ |rffKernel s x y - ∫ ω, cos ⟪ω, x - y⟫ ∂Λ|} ≤
      98 * (√(∫ ω, ‖ω‖ ^ 2 ∂Λ) * diam M / ε) ^ 2 *
        exp (-(Fintype.card ι * ε ^ 2) / (32 * (finrank ℝ E + 1))) := by
  have := isProbabilityMeasure_uniformMeasure two_pi_pos
  set σ := √(∫ ω, ‖ω‖ ^ 2 ∂Λ) with hσ
  set H : ℝ := Fintype.card ι * ε ^ 2 / (32 * (finrank ℝ E + 1)) with hH
  set q := (σ * diam M / ε) ^ 2 * exp (-H) with hq
  have hA : 1 ≤ σ * diam M / ε := (one_le_div hε).2 hεM
  rw [neg_div, mul_assoc]
  rcases le_or_gt 1 (98 * q) with hq1 | hq1
  · exact measureReal_le_one.trans hq1
  -- The bound is not trivial, so there is a feature, and `σ` and the diameter are positive.
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [hq, hH, Fintype.card_eq_zero, Nat.cast_zero, zero_mul, zero_div, neg_zero, exp_zero] at hq1
    nlinarith
  have hσ0 : 0 < σ := pos_of_mul_pos_left (hε.trans_le hεM) diam_nonneg
  have hΛ : MemLp (fun ω : E ↦ ω) 2 Λ :=
    aestronglyMeasurable_id.memLp_two_of_integral_norm_sq_ne_zero (sqrt_pos.1 hσ0).ne'
  have hM : Bornology.IsBounded M := by
    by_contra h
    rw [diam_eq_zero_of_unbounded h, mul_zero] at hεM
    exact hεM.not_gt hε
  have hq0 : 0 < q := by positivity
  have hτ : 0 < √(q / 6) := sqrt_pos.2 (by positivity)
  -- The net has radius `ε √(q / 6) / σ`.
  obtain ⟨r, hr⟩ : ∃ r : ℝ≥0, (r : ℝ) = ε * √(q / 6) / σ := ⟨_, coe_toNNReal _ (by positivity)⟩
  have hr0 : 0 < r := NNReal.coe_pos.1 (hr ▸ by positivity)
  obtain ⟨R, hR⟩ : ∃ R : ℝ≥0, (R : ℝ) = diam M := ⟨_, coe_toNNReal _ diam_nonneg⟩
  obtain ⟨x₀, hx₀⟩ : M.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    rw [diam_empty, mul_zero] at hεM
    exact hεM.not_gt hε
  obtain ⟨N, -, hN, hcard⟩ := exists_finset_isCover_of_subset_closedBall
    (r := R) hr0.ne' fun x hx ↦ mem_closedBall.2 (hR ▸ dist_le_diam_of_mem hM hx hx₀)
  have hcard' : (N.card : ℝ) ≤ (1 + 2 * (σ * diam M / ε / √(q / 6))) ^ finrank ℝ E := by
    refine hcard.trans_eq (congrArg (· ^ _) (congrArg (1 + ·) ?_))
    rw [hr, hR]
    field_simp
  refine (measureReal_exists_le_of_isCover hΛ.norm hr0 hN hε).trans ?_
  have hexp : (Fintype.card ι * ε ^ 2 / 32 : ℝ) = (finrank ℝ E + 1) * H := by
    rw [hH]
    field_simp
  rw [hexp, ← sq_sqrt (integral_nonneg fun ω : E ↦ sq_nonneg ‖ω‖), ← hσ, hr,
    nine_mul_sq_div_sq_eq hε hσ0 hq0]
  linarith [two_mul_sq_mul_exp_le hA hq hq1 N.card.cast_nonneg hcard']

end TauCeti
