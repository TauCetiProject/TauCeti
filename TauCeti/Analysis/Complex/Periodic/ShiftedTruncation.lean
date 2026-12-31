/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Periodic
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.Analysis.Complex.Taylor.GeometricRemainder

/-!
# Truncating a shifted `q`-expansion on a horizontal strip

Write `𝕢 h z = exp (2 π I z / h)` for the local parameter of width `h > 0`. A holomorphic function
which transforms under `z ↦ z + h` by the scalar `exp (2 π I α)` and has at most a pole at the cusp
is, for large `Im z`, of the form

`f z = 𝕢 h (α * z) • (∑_{k ∈ S} 𝕢 h z ^ k • bₖ + H (𝕢 h z))`,

with `H` holomorphic on a disc `ball 0 ρ` and a finite principal part, given by a finite set `S` of
integer exponents and coefficients `bₖ`. The shift is always written `𝕢 h (α * z)`, a function of
`z`, and never as a power `q ^ α` of `q = 𝕢 h z`, which would require a branch.

With `aₙ = (n!)⁻¹ • H⁽ⁿ⁾(0)` the Taylor coefficients of `H`, such an `f` has the shifted
expansion `f z = ∑_{k ∈ S} 𝕢 h ((k + α) * z) • bₖ + ∑ₙ 𝕢 h ((n + α) * z) • aₙ`. This file bounds the
error of truncating it. If `M` bounds `H` on the circle `sphere 0 ρ`, and
`t = e^{-2π y₀ / h} / ρ` is less than `1`, then after the principal part and the first `N` terms of
the series the error is at most `C M t ^ N / (1 - t)`, where `C` bounds the shift factor:

* `C = max (e^{-2π α y₀ / h}, e^{-2π α y₁ / h})` on the strip `y₀ ≤ Im z ≤ y₁`, for every real `α`;
* `C = e^{-2π α y₀ / h}` on the half-plane `y₀ ≤ Im z`, for `0 ≤ α`.

For `α < 0` the shift factor is unbounded on the half-plane, and the upper height `y₁` is needed.
The bounds do not depend on `Re z`.

The factorization of `f` is a hypothesis, and the principal part is subtracted exactly: nothing is
claimed about terms of negative exponent that `S` omits.

## Main results

* `TauCeti.Periodic.hasSum_qParam_natCast_add_mul_smul`: the shifted expansion, for a complex shift.
* `TauCeti.Periodic.norm_sub_principalPart_sub_sum_le_mul`: the truncation error in terms of any
  bound `C` for the shift factor at the given point.
* `TauCeti.Periodic.norm_sub_principalPart_sub_sum_le_exp_max`,
  `TauCeti.Periodic.norm_sub_principalPart_sub_sum_le_exp`: the explicit truncation errors on a
  strip and on a half-plane.
* `TauCeti.Periodic.tendstoUniformlyOn_principalPart_add_sum`: the truncations converge uniformly on
  every set where the shift factor is bounded and `𝕢 h` takes values in a smaller disc; in
  particular on strips (`TauCeti.Periodic.tendstoUniformlyOn_principalPart_add_sum_strip`) and, for
  `0 ≤ α`, on half-planes (`TauCeti.Periodic.tendstoUniformlyOn_principalPart_add_sum_halfPlane`).

## References

* NIST Digital Library of Mathematical Functions, §1.9, https://dlmf.nist.gov/1.9 (Cauchy's
  formula for derivatives, from which the coefficient estimates follow).
-/

public section

open Complex Filter Finset Metric
open scoped Nat Real Topology

namespace TauCeti.Periodic

local notation "𝕢" => Function.Periodic.qParam

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f H : ℂ → E} {S : Finset ℤ} {b : ℤ → E} {h ρ M y₀ y₁ α : ℝ} {s z : ℂ}

/-- Distributing the shift factor `𝕢 h (s * z)` over a finite principal part. -/
private theorem qParam_mul_smul_sum_zpow_smul (s z : ℂ) (S : Finset ℤ) (b : ℤ → E) :
    𝕢 h (s * z) • ∑ k ∈ S, 𝕢 h z ^ k • b k = ∑ k ∈ S, 𝕢 h ((k + s) * z) • b k := by
  simp only [qParam_intCast_add_mul, mul_smul, smul_sum]

/-- The shift factor `𝕢 h (s * z)` times the `n`-th Taylor term of `H` at `𝕢 h z`. -/
private theorem qParam_mul_smul_taylorTerm (s z : ℂ) (n : ℕ) :
    𝕢 h (s * z) • (n ! : ℂ)⁻¹ • (𝕢 h z - 0) ^ n • iteratedDeriv n H 0 =
      𝕢 h ((n + s) * z) • (n ! : ℂ)⁻¹ • iteratedDeriv n H 0 := by
  have hq := qParam_intCast_add_mul (h := h) n s z
  rw [Int.cast_natCast, zpow_natCast] at hq
  rw [hq, sub_zero, mul_smul, smul_comm (𝕢 h z ^ n)]

/-- Subtracting the principal part and the first `N` terms of the shifted expansion of `f z` leaves
the shift factor times the Taylor remainder of `H`. -/
private theorem sub_principalPart_sub_sum_eq
    (hf : f z = 𝕢 h (s * z) • (∑ k ∈ S, 𝕢 h z ^ k • b k + H (𝕢 h z))) (N : ℕ) :
    f z - ∑ k ∈ S, 𝕢 h ((k + s) * z) • b k -
        ∑ n ∈ range N, 𝕢 h ((n + s) * z) • (n ! : ℂ)⁻¹ • iteratedDeriv n H 0 =
      𝕢 h (s * z) • (H (𝕢 h z) -
        ∑ n ∈ range N, (n ! : ℂ)⁻¹ • (𝕢 h z - 0) ^ n • iteratedDeriv n H 0) := by
  rw [hf, smul_add, qParam_mul_smul_sum_zpow_smul, add_sub_cancel_left, smul_sub, smul_sum]
  simp only [qParam_mul_smul_taylorTerm]

variable [CompleteSpace E]

/-- **Shifted expansion.** If `H` is holomorphic on `ball 0 ρ`, then at every `z` with
`‖𝕢 h z‖ < ρ`, and for every complex shift `s`, the function `𝕢 h (s * z) • H (𝕢 h z)` is the sum of
the series `∑ₙ 𝕢 h ((n + s) * z) • aₙ`, with `aₙ = (n!)⁻¹ • H⁽ⁿ⁾(0)`. -/
theorem hasSum_qParam_natCast_add_mul_smul (hH : DifferentiableOn ℂ H (ball 0 ρ)) (s : ℂ)
    (hz : ‖𝕢 h z‖ < ρ) :
    HasSum (fun n : ℕ ↦ 𝕢 h ((n + s) * z) • (n ! : ℂ)⁻¹ • iteratedDeriv n H 0)
      (𝕢 h (s * z) • H (𝕢 h z)) := by
  simpa only [qParam_mul_smul_taylorTerm] using
    (Complex.hasSum_taylorSeries_on_ball hH (mem_ball_zero_iff.2 hz)).const_smul (𝕢 h (s * z))

/-- **Truncation error of a shifted expansion, for a given bound of the shift factor.** Let `H` be
holomorphic on `ball 0 ρ`, continuous on its closure and bounded by `M` on `sphere 0 ρ`, and suppose
that `f z = 𝕢 h (s * z) • (∑_{k ∈ S} 𝕢 h z ^ k • bₖ + H (𝕢 h z))` for a complex shift `s`. If
`‖𝕢 h (s * z)‖ ≤ C` and `‖𝕢 h z‖ ≤ r < ρ`, then subtracting from `f z` the principal part and the
first `N` terms of the shifted expansion leaves at most `C M (r / ρ) ^ N / (1 - r / ρ)`. -/
theorem norm_sub_principalPart_sub_sum_le_mul (hH : DiffContOnCl ℂ H (ball 0 ρ))
    (hM : ∀ w ∈ sphere (0 : ℂ) ρ, ‖H w‖ ≤ M)
    (hf : f z = 𝕢 h (s * z) • (∑ k ∈ S, 𝕢 h z ^ k • b k + H (𝕢 h z))) {C r : ℝ}
    (hC : ‖𝕢 h (s * z)‖ ≤ C) (hr : ‖𝕢 h z‖ ≤ r) (hrρ : r < ρ) (N : ℕ) :
    ‖f z - ∑ k ∈ S, 𝕢 h ((k + s) * z) • b k -
        ∑ n ∈ range N, 𝕢 h ((n + s) * z) • (n ! : ℂ)⁻¹ • iteratedDeriv n H 0‖ ≤
      C * (M * (r / ρ) ^ N / (1 - r / ρ)) := by
  rw [sub_principalPart_sub_sum_eq hf, norm_smul]
  exact mul_le_mul hC (hH.norm_sub_taylorSeries_partialSum_le hM hrρ N (by simpa using hr))
    (norm_nonneg _) ((norm_nonneg _).trans hC)

/-- **Uniform truncation error on a horizontal strip.** Let `H` be holomorphic on `ball 0 ρ`,
continuous on its closure and bounded by `M` on `sphere 0 ρ`, and let `α` be a real shift of any
sign. If `y₀ ≤ Im z ≤ y₁`, `e^{-2π y₀ / h} < ρ` and
`f z = 𝕢 h (α * z) • (∑_{k ∈ S} 𝕢 h z ^ k • bₖ + H (𝕢 h z))`, then subtracting from `f z` the
principal part and the first `N` terms of the shifted expansion leaves at most
`C M t ^ N / (1 - t)`, with `t = e^{-2π y₀ / h} / ρ` and
`C = exp (max (-2π α y₀ / h) (-2π α y₁ / h))`. -/
theorem norm_sub_principalPart_sub_sum_le_exp_max (hh : 0 < h) (hH : DiffContOnCl ℂ H (ball 0 ρ))
    (hM : ∀ w ∈ sphere (0 : ℂ) ρ, ‖H w‖ ≤ M) (hy₀ : Real.exp (-2 * π * y₀ / h) < ρ)
    (hz : z.im ∈ Set.Icc y₀ y₁)
    (hf : f z = 𝕢 h (α * z) • (∑ k ∈ S, 𝕢 h z ^ k • b k + H (𝕢 h z))) (N : ℕ) :
    ‖f z - ∑ k ∈ S, 𝕢 h ((k + α) * z) • b k -
        ∑ n ∈ range N, 𝕢 h ((n + α) * z) • (n ! : ℂ)⁻¹ • iteratedDeriv n H 0‖ ≤
      Real.exp (max (-2 * π * (α * y₀) / h) (-2 * π * (α * y₁) / h)) *
        (M * (Real.exp (-2 * π * y₀ / h) / ρ) ^ N / (1 - Real.exp (-2 * π * y₀ / h) / ρ)) :=
  norm_sub_principalPart_sub_sum_le_mul hH hM hf (norm_qParam_ofReal_mul_le_exp_max h α hz)
    ((norm_qParam_le_iff hh y₀ z).2 hz.1) hy₀ N

/-- **Uniform truncation error on a half-plane.** For a nonnegative real shift `α` the bound of
`TauCeti.Periodic.norm_sub_principalPart_sub_sum_le_exp_max` holds on the whole half-plane
`y₀ ≤ Im z`, with the constant `C = e^{-2π α y₀ / h}`. -/
theorem norm_sub_principalPart_sub_sum_le_exp (hh : 0 < h) (hH : DiffContOnCl ℂ H (ball 0 ρ))
    (hM : ∀ w ∈ sphere (0 : ℂ) ρ, ‖H w‖ ≤ M) (hy₀ : Real.exp (-2 * π * y₀ / h) < ρ)
    (hα : 0 ≤ α) (hz : y₀ ≤ z.im)
    (hf : f z = 𝕢 h (α * z) • (∑ k ∈ S, 𝕢 h z ^ k • b k + H (𝕢 h z))) (N : ℕ) :
    ‖f z - ∑ k ∈ S, 𝕢 h ((k + α) * z) • b k -
        ∑ n ∈ range N, 𝕢 h ((n + α) * z) • (n ! : ℂ)⁻¹ • iteratedDeriv n H 0‖ ≤
      Real.exp (-2 * π * (α * y₀) / h) *
        (M * (Real.exp (-2 * π * y₀ / h) / ρ) ^ N / (1 - Real.exp (-2 * π * y₀ / h) / ρ)) :=
  norm_sub_principalPart_sub_sum_le_mul hH hM hf (norm_qParam_ofReal_mul_le_exp hh.le hα hz)
    ((norm_qParam_le_iff hh y₀ z).2 hz) hy₀ N

/-- **Uniform convergence of the shifted expansion.** Let `H` be holomorphic on the open disc
`ball 0 ρ`, and suppose that `f z = 𝕢 h (s * z) • (∑_{k ∈ S} 𝕢 h z ^ k • bₖ + H (𝕢 h z))` on a
set `K` on which the shift factor `𝕢 h (s * z)` is bounded and `‖𝕢 h z‖ ≤ r < ρ`. Then the principal
part plus the first `N` terms of the shifted expansion converges to `f`, uniformly on `K`, as
`N → ∞`. -/
theorem tendstoUniformlyOn_principalPart_add_sum (hH : DifferentiableOn ℂ H (ball 0 ρ))
    {K : Set ℂ} (hf : Set.EqOn f (fun z ↦ 𝕢 h (s * z) • (∑ k ∈ S, 𝕢 h z ^ k • b k + H (𝕢 h z))) K)
    {C r : ℝ} (hC : ∀ z ∈ K, ‖𝕢 h (s * z)‖ ≤ C) (hr : ∀ z ∈ K, ‖𝕢 h z‖ ≤ r) (hrρ : r < ρ) :
    TendstoUniformlyOn
      (fun N z ↦ ∑ k ∈ S, 𝕢 h ((k + s) * z) • b k +
        ∑ n ∈ range N, 𝕢 h ((n + s) * z) • (n ! : ℂ)⁻¹ • iteratedDeriv n H 0) f atTop K := by
  have hC' : 0 < max C 1 := lt_max_of_lt_right one_pos
  have hT := Metric.tendstoUniformlyOn_iff.1 (hH.tendstoUniformlyOn_taylorSeries_partialSum hrρ)
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
  filter_upwards [hT (ε / max C 1) (div_pos hε hC')] with N hN z hz
  have hq := hN (𝕢 h z) (mem_closedBall_zero_iff.2 (hr z hz))
  rw [dist_eq_norm] at hq ⊢
  rw [← sub_sub, sub_principalPart_sub_sum_eq (hf hz), norm_smul]
  calc _ ≤ max C 1 * _ := mul_le_mul_of_nonneg_right (le_max_of_le_left (hC z hz)) (norm_nonneg _)
    _ < max C 1 * (ε / max C 1) := mul_lt_mul_of_pos_left hq hC'
    _ = ε := mul_div_cancel₀ _ hC'.ne'

/-- **Uniform convergence of the shifted expansion on a horizontal strip.** For a real shift `α` of
any sign and `e^{-2π y₀ / h} < ρ`, the principal part plus the first `N` terms of the shifted
expansion converges to `f` uniformly on `y₀ ≤ Im z ≤ y₁`. -/
theorem tendstoUniformlyOn_principalPart_add_sum_strip (hh : 0 < h)
    (hH : DifferentiableOn ℂ H (ball 0 ρ)) (hy₀ : Real.exp (-2 * π * y₀ / h) < ρ)
    (hf : Set.EqOn f (fun z ↦ 𝕢 h (α * z) • (∑ k ∈ S, 𝕢 h z ^ k • b k + H (𝕢 h z)))
      (im ⁻¹' Set.Icc y₀ y₁)) :
    TendstoUniformlyOn
      (fun N z ↦ ∑ k ∈ S, 𝕢 h ((k + α) * z) • b k +
        ∑ n ∈ range N, 𝕢 h ((n + α) * z) • (n ! : ℂ)⁻¹ • iteratedDeriv n H 0)
      f atTop (im ⁻¹' Set.Icc y₀ y₁) :=
  tendstoUniformlyOn_principalPart_add_sum hH hf
    (fun _ hz ↦ norm_qParam_ofReal_mul_le_exp_max h α hz)
    (fun z hz ↦ (norm_qParam_le_iff hh y₀ z).2 hz.1) hy₀

/-- **Uniform convergence of the shifted expansion on a half-plane.** For a nonnegative real shift
`α` and `e^{-2π y₀ / h} < ρ`, the principal part plus the first `N` terms of the shifted expansion
converges to `f` uniformly on `y₀ ≤ Im z`. -/
theorem tendstoUniformlyOn_principalPart_add_sum_halfPlane (hh : 0 < h)
    (hH : DifferentiableOn ℂ H (ball 0 ρ)) (hy₀ : Real.exp (-2 * π * y₀ / h) < ρ) (hα : 0 ≤ α)
    (hf : Set.EqOn f (fun z ↦ 𝕢 h (α * z) • (∑ k ∈ S, 𝕢 h z ^ k • b k + H (𝕢 h z)))
      (im ⁻¹' Set.Ici y₀)) :
    TendstoUniformlyOn
      (fun N z ↦ ∑ k ∈ S, 𝕢 h ((k + α) * z) • b k +
        ∑ n ∈ range N, 𝕢 h ((n + α) * z) • (n ! : ℂ)⁻¹ • iteratedDeriv n H 0)
      f atTop (im ⁻¹' Set.Ici y₀) :=
  tendstoUniformlyOn_principalPart_add_sum hH hf
    (fun _ hz ↦ norm_qParam_ofReal_mul_le_exp hh.le hα hz)
    (fun z hz ↦ (norm_qParam_le_iff hh y₀ z).2 hz) hy₀

end TauCeti.Periodic

end
