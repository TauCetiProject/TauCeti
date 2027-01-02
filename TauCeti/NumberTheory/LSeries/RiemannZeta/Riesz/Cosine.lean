/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI Codex
-/
module

public import TauCeti.Analysis.Complex.Hadamard.Riesz
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Growth
import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Multiplicity

/-!
# Majorizing weighted geometric differences of the zeta zero series

Under the Riemann hypothesis each zero contributes a cosine to the first Riesz
zero series divided by the square root of the argument. The negative geometric
difference multiplies its coefficient by
`1 + r - 2 √r cos (Im(ρ) log r)`, which is nonnegative.

Consequently any pointwise majorant of the absolute value of a cosine
polynomial bounds the corresponding combination of symmetric translates
by a sum evaluated at powers of the ratio alone. This is the zero-side
inequality needed to use Fourier optimization for short intervals.
-/

public section

open Complex Set Finset
open scoped ComplexConjugate

namespace TauCeti.LFunctions

/-- The real part of the zeta zero series, divided by the square root of its argument. -/
@[expose] noncomputable def normalizedZetaZeroSeries (x : ℝ) : ℝ :=
  (rieszZeroSeries zetaEntireCompletion x).re / Real.sqrt x

/-- Inversion leaves the normalized zero series unchanged, by the
multiplicity-preserving reflection `ρ ↦ 1 - ρ` of the nontrivial zeros. -/
theorem normalizedZetaZeroSeries_inv (x : ℝ) :
    normalizedZetaZeroSeries x⁻¹ = normalizedZetaZeroSeries x := by
  rcases lt_or_ge 0 x with hx | hx
  · let Z := rieszZeroSeries zetaEntireCompletion
    have hZ (y : ℝ) :
        Z y = ∑' ρ : ℂ, (zetaZeroMult ρ : ℂ) / (ρ * (1 - ρ)) * (y : ℂ) ^ ρ := by
      rw [← Function.Injective.tsum_eq
        (g := fun ρ : (MeromorphicOn.divisor zetaEntireCompletion univ).support ↦ (ρ : ℂ))
        Subtype.val_injective]
      · simp only [Z, rieszZeroSeries_def, zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion]
      · intro ρ hρ
        refine ⟨⟨ρ, ?_⟩, rfl⟩
        change MeromorphicOn.divisor zetaEntireCompletion univ ρ ≠ 0
        intro hz
        apply hρ
        simp [zetaZeroMult_eq_toNat_divisor_zetaEntireCompletion, hz]
    have he : Z x = (x : ℂ) * Z x⁻¹ := by
      rw [hZ, hZ, ← (Equiv.subLeft (1 : ℂ)).tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun ρ ↦ ?_
      have ha : (x : ℂ).arg ≠ Real.pi := by
        rw [arg_ofReal_of_nonneg hx.le]
        exact Real.pi_pos.ne
      rw [Equiv.subLeft_apply, zetaZeroMult_one_sub, sub_sub_cancel, mul_comm (1 - ρ),
        ofReal_inv, inv_cpow _ _ ha, cpow_sub _ _ (ofReal_ne_zero.mpr hx.ne'), cpow_one]
      ring
    change (Z x⁻¹).re / Real.sqrt x⁻¹ = (Z x).re / Real.sqrt x
    rw [he, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, Real.sqrt_inv]
    field_simp
    rw [Real.sq_sqrt hx.le, mul_comm]
  · simp [normalizedZetaZeroSeries, Real.sqrt_eq_zero_of_nonpos hx,
      Real.sqrt_eq_zero_of_nonpos (inv_nonpos.mpr hx)]

/-- The centered geometric difference, with sign chosen to give nonnegative
spectral weights. Its argument `x` is the center, not the left endpoint. -/
@[expose] noncomputable def zetaZeroDifference (r x : ℝ) : ℝ :=
  (1 + r) * normalizedZetaZeroSeries x -
    Real.sqrt r * (normalizedZetaZeroSeries (x * r) + normalizedZetaZeroSeries (x / r))

namespace ZetaZeroDifference

private abbrev ZeroIndex : Type := (MeromorphicOn.divisor zetaEntireCompletion univ).support

private noncomputable def weight (ρ : ZeroIndex) : ℝ :=
  ((MeromorphicOn.divisor zetaEntireCompletion univ ρ).toNat : ℝ) / ‖(ρ : ℂ)‖ ^ 2

private theorem critical (h : RiemannHypothesis) (ρ : ZeroIndex) : (ρ : ℂ).re = 1 / 2 :=
  riemannHypothesis_iff_forall_re_eq_of_zetaZeroMult_ne_zero.mp h ρ
    (zetaZeroMult_ne_zero_iff_zetaEntireCompletion_eq_zero.mpr
      ((differentiable_zetaEntireCompletion.analyticAt _).apply_eq_zero_of_divisor_ne_zero ρ.prop))

private theorem real_term {z : ℂ} (hz : z.re = 1 / 2) {x : ℝ} (hx : 0 < x) :
    ((x : ℂ) ^ z).re = Real.sqrt x * Real.cos (Real.log x * z.im) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le, exp_re,
    mul_re, mul_im, ofReal_re, ofReal_im, hz, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  simp

private theorem coefficient (h : RiemannHypothesis) (ρ : ZeroIndex) :
    ((MeromorphicOn.divisor zetaEntireCompletion univ ρ).toNat : ℂ) /
        (ρ * (1 - ρ)) = (weight ρ : ℂ) := by
  have he : 1 - (ρ : ℂ) = conj (ρ : ℂ) := by
    apply Complex.ext
    · simp only [sub_re, one_re, conj_re, critical h ρ]
      norm_num
    · simp
  rw [he, Complex.mul_conj']
  simp [weight]

private theorem normalized (h : RiemannHypothesis) {x : ℝ} (hx : 0 < x) :
    HasSum (fun ρ : ZeroIndex ↦ weight ρ * Real.cos (Real.log x * (ρ : ℂ).im))
      (normalizedZetaZeroSeries x) := by
  have hs := orderLE_zetaEntireCompletion.summable_norm_divisor_div_mul_one_sub
    differentiable_zetaEntireCompletion one_lt_two
  have ht : Summable (fun ρ : ZeroIndex ↦ (weight ρ : ℂ) * (x : ℂ) ^ (ρ : ℂ)) := by
    refine Summable.of_norm ((hs.mul_right (Real.sqrt x)).congr fun ρ ↦ ?_)
    rw [coefficient h, norm_mul, norm_cpow_eq_rpow_re_of_nonneg hx.le
      (by rw [critical h ρ]; norm_num), critical h ρ, Real.sqrt_eq_rpow]
  rw [normalizedZetaZeroSeries, rieszZeroSeries_def]
  simp_rw [coefficient h]
  refine ((Complex.hasSum_re ht.hasSum).div_const (Real.sqrt x)).congr_fun fun ρ ↦ ?_
  rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    real_term (critical h ρ) hx]
  field_simp

private noncomputable def kernel (r : ℝ) (ρ : ZeroIndex) : ℝ :=
  weight ρ * (1 + r - 2 * Real.sqrt r * Real.cos (Real.log r * (ρ : ℂ).im))

private theorem kernel_nonneg {r : ℝ} (hr : 0 < r) (ρ : ZeroIndex) :
    0 ≤ kernel r ρ := by
  refine mul_nonneg (by unfold weight; positivity) ?_
  have hc := Real.cos_le_one (Real.log r * (ρ : ℂ).im)
  nlinarith [Real.sq_sqrt hr.le, sq_nonneg (Real.sqrt r - 1),
    mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg r)]

private theorem difference (h : RiemannHypothesis) {r x : ℝ} (hr : 0 < r) (hx : 0 < x) :
    HasSum (fun ρ : ZeroIndex ↦ kernel r ρ * Real.cos (Real.log x * (ρ : ℂ).im))
      (zetaZeroDifference r x) := by
  refine (((normalized h hx).mul_left (1 + r)).sub (((normalized h (mul_pos hx hr)).add
    (normalized h (div_pos hx hr))).mul_left (Real.sqrt r))).congr_fun fun ρ ↦ ?_
  rw [Real.log_mul hx.ne' hr.ne', Real.log_div hx.ne' hr.ne',
    add_mul (Real.log x), sub_mul (Real.log x), Real.cos_add,
    Real.cos_sub, kernel]
  ring

private theorem translated (h : RiemannHypothesis) {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (j : ℕ) :
    HasSum (fun ρ : ZeroIndex ↦ kernel r ρ * Real.cos (Real.log x * (ρ : ℂ).im) *
        Real.cos (j * (Real.log r * (ρ : ℂ).im)))
      ((zetaZeroDifference r (x * r ^ j) + zetaZeroDifference r (x / r ^ j)) / 2) := by
  have hp := pow_pos hr j
  refine (((difference h hr (mul_pos hx hp)).add (difference h hr (div_pos hx hp))).div_const
    2).congr_fun fun ρ ↦ ?_
  rw [Real.log_mul hx.ne' hp.ne', Real.log_div hx.ne' hp.ne', Real.log_pow,
    add_mul (Real.log x), sub_mul (Real.log x), Real.cos_add, Real.cos_sub,
    mul_assoc (j : ℝ)]
  ring

private theorem weighted (h : RiemannHypothesis) {r x : ℝ} (hr : 0 < r) (hx : 0 < x)
    (s : Finset ℕ) (P : ℕ → ℝ) :
    HasSum (fun ρ : ZeroIndex ↦ kernel r ρ * Real.cos (Real.log x * (ρ : ℂ).im) *
        ∑ j ∈ s, P j * Real.cos (j * (Real.log r * (ρ : ℂ).im)))
      (∑ j ∈ s, P j *
        ((zetaZeroDifference r (x * r ^ j) + zetaZeroDifference r (x / r ^ j)) / 2)) := by
  have hs := hasSum_sum (s := s) fun j _ ↦ (translated h hr hx j).mul_left (P j)
  refine hs.congr_fun fun ρ ↦ ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

private theorem centered (h : RiemannHypothesis) {r : ℝ} (hr : 0 < r)
    (t : Finset ℕ) (Q : ℕ → ℝ) :
    HasSum (fun ρ : ZeroIndex ↦ kernel r ρ *
        ∑ j ∈ t, Q j * Real.cos (j * (Real.log r * (ρ : ℂ).im)))
      (∑ j ∈ t, Q j * zetaZeroDifference r (r ^ j)) := by
  have hs := hasSum_sum (s := t) fun j _ ↦ (difference h hr (pow_pos hr j)).mul_left (Q j)
  refine hs.congr_fun fun ρ ↦ ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [Real.log_pow, mul_assoc (j : ℝ), mul_left_comm]

/-- At the origin of logarithmic coordinates, reflection identifies the
two outer terms. Thus the constant coefficient costs just two zero sums. -/
theorem at_one (r : ℝ) :
    zetaZeroDifference r 1 =
      (r + 1) * (rieszZeroSeries zetaEntireCompletion 1).re -
        2 * Real.sqrt r * normalizedZetaZeroSeries r := by
  rw [zetaZeroDifference, one_mul, one_div, normalizedZetaZeroSeries_inv]
  simp only [normalizedZetaZeroSeries, Real.sqrt_one, div_one]
  ring

/-- In ordinary coordinates the difference is the negative of the
three-point geometric second difference divided by the central square root. -/
theorem at_mul {r : ℝ} (hr : 0 ≤ r) (y : ℝ) :
    let Z := rieszZeroSeries zetaEntireCompletion
    zetaZeroDifference r (y * r) =
      ((1 + r) * (Z (y * r)).re - (Z (y * r * r)).re - r * (Z y).re) /
        Real.sqrt (y * r) := by
  intro Z
  rcases hr.eq_or_lt with h | hr
  · simp [← h, zetaZeroDifference, normalizedZetaZeroSeries]
  rw [zetaZeroDifference, mul_div_cancel_right₀ _ hr.ne']
  simp only [normalizedZetaZeroSeries, Z, Real.sqrt_mul' _ hr.le]
  by_cases hy : 0 < y
  · field_simp
    rw [Real.sq_sqrt hr.le]
    ring
  · simp [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hy)]

/-- A pointwise cosine majorant bounds any symmetric weighted sum of zeta zero
differences by values at powers of the step ratio. No truncation in zero height
is needed, and the coefficients need not be nonnegative. -/
theorem abs_sum_le_of_cosine_majorant (h : RiemannHypothesis) {r x : ℝ}
    (hr : 0 < r) {s t : Finset ℕ} {P Q : ℕ → ℝ}
    (hmaj : ∀ θ : ℝ, |∑ j ∈ s, P j * Real.cos (j * θ)| ≤
      ∑ j ∈ t, Q j * Real.cos (j * θ)) :
    |∑ j ∈ s, P j *
      ((zetaZeroDifference r (x * r ^ j) + zetaZeroDifference r (x / r ^ j)) / 2)| ≤
      ∑ j ∈ t, Q j * zetaZeroDifference r (r ^ j) := by
  suffices H : ∀ u : ℝ, 0 < u →
      |∑ j ∈ s, P j *
        ((zetaZeroDifference r (u * r ^ j) + zetaZeroDifference r (u / r ^ j)) / 2)| ≤
        ∑ j ∈ t, Q j * zetaZeroDifference r (r ^ j) by
    rcases lt_or_ge 0 x with hx | hx
    · exact H x hx
    have h0 (u : ℝ) (hu : u ≤ 0) : normalizedZetaZeroSeries u = 0 := by
      simp [normalizedZetaZeroSeries, Real.sqrt_eq_zero_of_nonpos hu]
    have hz (u : ℝ) (hu : u ≤ 0) : zetaZeroDifference r u = 0 := by
      simp [zetaZeroDifference, h0 _ hu, h0 _ (mul_nonpos_of_nonpos_of_nonneg hu hr.le),
        h0 _ (div_nonpos_of_nonpos_of_nonneg hu hr.le)]
    simp only [hz _ (mul_nonpos_of_nonpos_of_nonneg hx (pow_nonneg hr.le _)),
      hz _ (div_nonpos_of_nonpos_of_nonneg hx (pow_nonneg hr.le _)),
      add_zero, zero_div, mul_zero, sum_const_zero, abs_zero]
    exact (abs_nonneg _).trans (H 1 one_pos)
  intro x hx
  have hs := weighted h hr hx s P
  have ht := centered h hr t Q
  rw [← Real.norm_eq_abs]
  refine le_of_tendsto_of_tendsto hs.norm ht (Filter.Eventually.of_forall fun S ↦ ?_)
  refine (norm_sum_le ..).trans (sum_le_sum fun ρ _ ↦ ?_)
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (kernel_nonneg hr ρ), abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (kernel_nonneg hr ρ)
  exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans (hmaj _)

end ZetaZeroDifference

end TauCeti.LFunctions
