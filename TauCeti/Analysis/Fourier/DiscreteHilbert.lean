/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.ZetaValues
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.MeasureTheory.Function.LpSeminorm.DiscreteCount
import TauCeti.NumberTheory.CircleMethod.AdditiveCharacter

/-!
# The discrete Hilbert transform

The discrete Hilbert transform sends a sequence `x : ℤ → 𝕜` to
`(H x)ᵢ = ∑_{j ≠ i} xⱼ / (i - j)`. This file proves that it is bounded on `ℓ²(ℤ)` with norm at
most `π`, over `𝕜 = ℝ` or `ℂ`.

Writing the kernel as `xⱼ / (i - j)` with Lean's convention `a / 0 = 0` makes the diagonal term
vanish, so no index needs to be excluded from the sums.

The proof uses the Fourier coefficients of the sawtooth wave. The first Bernoulli function
`B₁(α) = α - 1/2` has `∫₀¹ B₁(α) e^{2πimα} dα = 1 / (2πim)` for every integer `m ≠ 0`, and
`0` for `m = 0`. The finite form of the Hilbert transform is therefore the bilinear form of the
symbol `-2πi B₁`. This symbol is bounded by `π` on `[0, 1]`, and Parseval's identity for
trigonometric polynomials then gives the bound.

## Main results

* `TauCeti.sum_norm_sum_div_intCast_sub_sq_le`: for finite sets `s, t ⊆ ℤ`,
  `∑_{i ∈ s} ‖∑_{j ∈ t} xⱼ / (i - j)‖² ≤ π² ∑_{j ∈ t} ‖xⱼ‖²`;
* `TauCeti.summable_div_intCast_sub`: for `x ∈ ℓ²(ℤ)` every coordinate series
  `∑ⱼ xⱼ / (i - j)` converges absolutely;
* `TauCeti.eLpNorm_tsum_div_intCast_sub_le`: `‖H x‖₂ ≤ π ‖x‖₂`, for the counting measure on `ℤ`.

## References

* G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, Cambridge University Press,
  1934, Chapter IX (Hilbert's inequality for the kernel `1 / (m - n)`).
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume II*,
  Springer, 2017, §7.5.
-/

public section

open Complex Finset MeasureTheory Filter Topology
open scoped Real ComplexConjugate ENNReal

namespace TauCeti

/-- The reciprocal of an integer is `2πi` times the Fourier coefficient of the first Bernoulli
function against `e^{2πimα}`, with the convention `0⁻¹ = 0`. -/
private theorem inv_intCast_eq_integral_bernoulliFun_one (m : ℤ) :
    (m : ℂ)⁻¹ = 2 * π * I * ∫ α in (0 : ℝ)..1, (bernoulliFun 1 α : ℂ) * expTwoPiI (m * α) := by
  have h := bernoulliFourierCoeff_eq one_ne_zero (-m)
  rw [bernoulliFourierCoeff, AddCircle.fourierCoeffOn_eq_integral] at h
  simp only [neg_neg, AddCircle.fourier_coe_apply, sub_zero, div_one, one_smul, smul_eq_mul,
    Nat.factorial_one, Nat.cast_one, pow_one, Int.cast_neg, ofReal_one] at h
  have he (α : ℝ) : (bernoulliFun 1 α : ℂ) * expTwoPiI (m * α) =
      Complex.exp (2 * π * I * m * α) * (bernoulliFun 1 α : ℂ) := by
    rw [expTwoPiI_def, mul_comm]; push_cast; ring_nf
  simp_rw [he, h]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · field_simp

/-- The sesquilinear form of the finite Hilbert kernel is the integral of the symbol
`-2πi B₁` against the product of the two trigonometric polynomials. -/
private theorem sum_sum_div_intCast_sub_mul_conj_eq_integral (s t : Finset ℤ) (x y : ℤ → ℂ) :
    ∑ i ∈ s, ∑ j ∈ t, x j / ((i : ℂ) - j) * conj (y i) =
      -(2 * π * I) * ∫ α in (0 : ℝ)..1, (bernoulliFun 1 α : ℂ) *
        ((∑ j ∈ t, x j * expTwoPiI (j * α)) * conj (∑ i ∈ s, y i * expTwoPiI (i * α))) := by
  have hk (i j : ℤ) : ((i : ℂ) - j)⁻¹ = -(2 * π * I) * ∫ α in (0 : ℝ)..1,
      (bernoulliFun 1 α : ℂ) * (expTwoPiI (j * α) * conj (expTwoPiI (i * α))) := by
    have h := inv_intCast_eq_integral_bernoulliFun_one (j - i)
    rw [← neg_sub, inv_neg, show ((j : ℂ) - i) = ((j - i : ℤ) : ℂ) by push_cast; ring, h]
    simp_rw [conj_expTwoPiI, ← expTwoPiI_add]
    push_cast
    ring_nf
  have hint (i j : ℤ) : IntervalIntegrable (fun α : ℝ ↦ (bernoulliFun 1 α : ℂ) *
      (expTwoPiI (j * α) * conj (expTwoPiI (i * α)))) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hpt (α : ℝ) : (bernoulliFun 1 α : ℂ) *
      ((∑ j ∈ t, x j * expTwoPiI (j * α)) * conj (∑ i ∈ s, y i * expTwoPiI (i * α))) =
      ∑ i ∈ s, ∑ j ∈ t, x j * conj (y i) *
        ((bernoulliFun 1 α : ℂ) * (expTwoPiI (j * α) * conj (expTwoPiI (i * α)))) := by
    rw [map_sum, sum_mul_sum, sum_comm, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [map_mul]
    ring
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ ?_]
  · simp_rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hint i j).const_mul _, mul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, div_eq_mul_inv, hk]
    ring
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The symbol `B₁` is bounded by `1 / 2` on `[0, 1]`, so the form `∫₀¹ B₁ X conj Y` is bounded by
`(π ∫₀¹ ‖X‖² + (∫₀¹ ‖Y‖²) / π) / 4`, the arithmetic–geometric mean inequality with weight `π`. -/
private theorem norm_integral_bernoulliFun_one_mul_le {X Y : ℝ → ℂ} (hX : Continuous X)
    (hY : Continuous Y) :
    ‖∫ α in (0 : ℝ)..1, (bernoulliFun 1 α : ℂ) * (X α * conj (Y α))‖ ≤
      (π * (∫ α in (0 : ℝ)..1, ‖X α‖ ^ 2) + (∫ α in (0 : ℝ)..1, ‖Y α‖ ^ 2) / π) / 4 := by
  have hpt (α : ℝ) (hα : α ∈ Set.Ioc 0 1) :
      ‖(bernoulliFun 1 α : ℂ) * (X α * conj (Y α))‖ ≤ (π * ‖X α‖ ^ 2 + ‖Y α‖ ^ 2 / π) / 4 := by
    have hb : |bernoulliFun 1 α| ≤ 1 / 2 := by
      rw [bernoulliFun_one, abs_le]; constructor <;> linarith [hα.1, hα.2]
    have hamgm : 2 * π * (‖X α‖ * ‖Y α‖) ≤ π ^ 2 * ‖X α‖ ^ 2 + ‖Y α‖ ^ 2 := by
      nlinarith [sq_nonneg (π * ‖X α‖ - ‖Y α‖)]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj]
    calc |bernoulliFun 1 α| * (‖X α‖ * ‖Y α‖) ≤ 1 / 2 * (‖X α‖ * ‖Y α‖) := by gcongr
      _ ≤ (π * ‖X α‖ ^ 2 + ‖Y α‖ ^ 2 / π) / 4 := by
        rw [show (π * ‖X α‖ ^ 2 + ‖Y α‖ ^ 2 / π) / 4 =
          (π ^ 2 * ‖X α‖ ^ 2 + ‖Y α‖ ^ 2) / (4 * π) by field_simp, le_div_iff₀ (by positivity)]
        linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (MeasureTheory.ae_of_all _ hpt) (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_div]

/-- The complex case of `TauCeti.sum_norm_sum_div_intCast_sub_sq_le`. -/
private theorem sum_norm_sum_div_intCast_sub_sq_le_complex (s t : Finset ℤ) (x : ℤ → ℂ) :
    ∑ i ∈ s, ‖∑ j ∈ t, x j / ((i : ℂ) - j)‖ ^ 2 ≤ π ^ 2 * ∑ j ∈ t, ‖x j‖ ^ 2 := by
  set y : ℤ → ℂ := fun i ↦ ∑ j ∈ t, x j / ((i : ℂ) - j)
  set A := ∑ j ∈ t, ‖x j‖ ^ 2
  set B := ∑ i ∈ s, ‖y i‖ ^ 2
  set X : ℝ → ℂ := fun α ↦ ∑ j ∈ t, x j * expTwoPiI (j * α)
  set Y : ℝ → ℂ := fun α ↦ ∑ i ∈ s, y i * expTwoPiI (i * α)
  -- `B` is the form of the symbol `-2πi B₁` on the trigonometric polynomials `X` and `Y`,
  -- whose mean squares are `A` and `B` by Parseval's identity.
  have hB : (B : ℂ) = -(2 * π * I) *
      ∫ α in (0 : ℝ)..1, (bernoulliFun 1 α : ℂ) * (X α * conj (Y α)) := by
    rw [← sum_sum_div_intCast_sub_mul_conj_eq_integral]
    push_cast [B]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [← sum_mul, ← mul_conj']
  have hle := norm_integral_bernoulliFun_one_mul_le (X := X) (Y := Y) (by fun_prop) (by fun_prop)
  rw [integral_norm_sum_mul_expTwoPiI_sq t x, integral_norm_sum_mul_expTwoPiI_sq s y] at hle
  have hBle : B ≤ 2 * π * ((π * A + B / π) / 4) := by
    calc B = ‖(B : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      _ = 2 * π * ‖∫ α in (0 : ℝ)..1, (bernoulliFun 1 α : ℂ) * (X α * conj (Y α))‖ := by
        rw [hB, norm_mul, norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      _ ≤ 2 * π * ((π * A + B / π) / 4) := by gcongr
  have heq : 2 * π * ((π * A + B / π) / 4) = (π ^ 2 * A + B) / 2 := by
    field_simp [Real.pi_ne_zero]
    ring
  linarith

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Hilbert's inequality**, finite form: for finite sets `s, t` of integers,
`∑_{i ∈ s} ‖∑_{j ∈ t} xⱼ / (i - j)‖² ≤ π² ∑_{j ∈ t} ‖xⱼ‖²`. Terms with `i = j` vanish. -/
theorem sum_norm_sum_div_intCast_sub_sq_le (s t : Finset ℤ) (x : ℤ → 𝕜) :
    ∑ i ∈ s, ‖∑ j ∈ t, x j / ((i : 𝕜) - j)‖ ^ 2 ≤ π ^ 2 * ∑ j ∈ t, ‖x j‖ ^ 2 := by
  have hreal (u : ℤ → ℝ) :
      ∑ i ∈ s, (∑ j ∈ t, ((i : ℝ) - j)⁻¹ * u j) ^ 2 ≤ π ^ 2 * ∑ j ∈ t, u j ^ 2 := by
    have h := sum_norm_sum_div_intCast_sub_sq_le_complex s t (fun j ↦ (u j : ℂ))
    have hc (i j : ℤ) : (u j : ℂ) / ((i : ℂ) - j) = ((((i : ℝ) - j)⁻¹ * u j : ℝ) : ℂ) := by
      push_cast; ring
    simpa only [hc, ← ofReal_sum, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  have hdiv (i j : ℤ) : x j / ((i : 𝕜) - j) = (((i : ℝ) - j)⁻¹ : ℝ) • x j := by
    rw [RCLike.real_smul_eq_coe_mul]; push_cast; ring
  have hnorm (z : 𝕜) : ‖z‖ ^ 2 = RCLike.re z ^ 2 + RCLike.im z ^ 2 := by
    rw [RCLike.norm_sq_eq_def]; ring
  simp only [hdiv, hnorm, map_sum, RCLike.smul_re, RCLike.smul_im, sum_add_distrib, mul_add]
  exact add_le_add (hreal _) (hreal _)

/-- For `x ∈ ℓ²(ℤ)` the series `∑ⱼ xⱼ / (i - j)` defining the `i`-th coordinate of the discrete
Hilbert transform converges absolutely. -/
theorem summable_div_intCast_sub {x : ℤ → 𝕜} (hx : MemLp x 2 Measure.count) (i : ℤ) :
    Summable fun j : ℤ ↦ x j / ((i : 𝕜) - j) := by
  have hk : Summable fun j : ℤ ↦ 1 / ((i - j : ℤ) : ℝ) ^ 2 :=
    (Equiv.subLeft i).summable_iff.2 (Real.summable_one_div_int_pow.2 one_lt_two)
  have hsq : Summable fun j ↦ ‖x j‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff (p := 2) (by norm_num)).1
      ((memLp_count_iff_memℓp ENNReal.ofNat_ne_top).1 hx)
  refine .of_norm_bounded ((hsq.add hk).div_const 2) fun j ↦ ?_
  have hn : ‖x j / ((i : 𝕜) - j)‖ = ‖x j‖ * |((i - j : ℤ) : ℝ)|⁻¹ := by
    rw [norm_div, div_eq_mul_inv, show ((i : 𝕜) - j) = (((i - j : ℤ) : ℝ) : 𝕜) by push_cast; ring,
      RCLike.norm_ofReal]
  rw [hn, one_div, ← inv_pow, ← sq_abs (((i - j : ℤ) : ℝ))⁻¹, abs_inv]
  nlinarith [sq_nonneg (‖x j‖ - |((i - j : ℤ) : ℝ)|⁻¹)]

/-- **The discrete Hilbert transform is bounded on `ℓ²(ℤ)`**: the sequence
`i ↦ ∑' j, xⱼ / (i - j)` has `ℓ²` norm at most `π ‖x‖₂`. Both norms are taken for the counting
measure on `ℤ`. If `x ∉ ℓ²(ℤ)` the right side is infinite. -/
theorem eLpNorm_tsum_div_intCast_sub_le (x : ℤ → 𝕜) :
    eLpNorm (fun i : ℤ ↦ ∑' j : ℤ, x j / ((i : 𝕜) - j)) 2 Measure.count ≤
      ENNReal.ofReal π * eLpNorm x 2 Measure.count := by
  rcases eq_or_ne (eLpNorm x 2 Measure.count) ∞ with h | h
  · rw [h, ENNReal.mul_top (by simpa using Real.pi_pos)]
    exact le_top
  have hx : MemLp x 2 Measure.count :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 (lt_top_iff_ne_top.2 h)
  have hsq : Summable fun j ↦ ‖x j‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (memℓp_gen_iff (p := 2) (by norm_num)).1
      ((memLp_count_iff_memℓp ENNReal.ofNat_ne_top).1 hx)
  set y : ℤ → 𝕜 := fun i ↦ ∑' j : ℤ, x j / ((i : 𝕜) - j)
  -- Every finite part of the output is bounded through the finite inequality and a limit.
  have hfin (S : Finset ℤ) : ∑ i ∈ S, ‖y i‖ ^ 2 ≤ π ^ 2 * ∑' j, ‖x j‖ ^ 2 := by
    have ht : Tendsto (fun T : Finset ℤ ↦ ∑ i ∈ S, ‖∑ j ∈ T, x j / ((i : 𝕜) - j)‖ ^ 2) atTop
        (𝓝 (∑ i ∈ S, ‖y i‖ ^ 2)) :=
      tendsto_finsetSum _ fun i _ ↦
        ((summable_div_intCast_sub hx i).hasSum.norm).pow 2
    refine le_of_tendsto' ht fun T ↦ (sum_norm_sum_div_intCast_sub_sq_le S T x).trans ?_
    gcongr
    exact hsq.sum_le_tsum _ fun _ _ ↦ by positivity
  have hfinE (S : Finset ℤ) : ∑ i ∈ S, ‖y i‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal π ^ (2 : ℝ) * ∑' j, ‖x j‖ₑ ^ (2 : ℝ) := by
    rw [TauCeti.tsum_eNorm_rpow_eq_ofReal zero_le_two (by simpa only [Real.rpow_two] using hsq),
      ENNReal.ofReal_rpow_of_nonneg Real.pi_pos.le zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    simp only [Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (hfin S)
  rw [eLpNorm_count_eq_tsum two_ne_zero ENNReal.ofNat_ne_top,
    eLpNorm_count_eq_tsum two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
  calc (∑' i, ‖y i‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal π ^ (2 : ℝ) * ∑' j, ‖x j‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        gcongr
        exact CompleteLattice.summable.tsum_le_of_sum_le hfinE
    _ = ENNReal.ofReal π * (∑' j, ‖x j‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
        norm_num

end TauCeti
