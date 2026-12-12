/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.HeatKernel.Fourier
public import TauCeti.Analysis.Sobolev.Homogeneous.Basic
import TauCeti.Analysis.PDE.HeatKernel.HomogeneousSobolev
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Square functions of the heat flow at dyadic times

For `f ∈ L²(E; F)`, with `F` a complex Hilbert space, this file sums two quantities attached to the
heat flow `e^{tΔ} f` over the dyadic times `t = 4^{-k}`, `k ≥ 0`, which correspond to the spatial
scales `2^{-k}`:

* the gradients satisfy `∑ₖ 4^{-k} |e^{4^{-k} Δ} f|²_{\dot H^1} ≤ ‖f‖₂²`
  (`TauCeti.sum_mul_eHomogeneousSobolevNorm_heatSemigroup_sq_le`);
* on the frequencies at most `2^k R` the heat average is close to `f`: the pieces of
  `f - e^{4^{-k} Δ} f` at these frequencies have square sum at most `(4 / 3) exp(4π² R²) ‖f‖₂²`
  (`TauCeti.sum_norm_fourierMultiplierCLM_sub_heatSemigroup_sq_le`).

So at each scale the heat average of `f` can be moved by a distance of the order of the scale, or
can replace `f` against functions of frequency at most `2^k R`, at a cost that is square-summable
over the scales. Both bounds are computed on the Fourier side by Plancherel's theorem. There they
reduce to `∑ₖ x 4^{-k} exp(-x 4^{-k}) ≤ 4 / 3` for `x ≥ 0`, which telescopes.
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Real
open scoped ENNReal NNReal FourierTransform InnerProductSpace

/-- For `x ≥ 0` the sum over `k` of `x 4^{-k} exp(-x 4^{-k})` is at most `4 / 3`: each term is at
most `4 / 3` times `exp(-x 4^{-(k+1)}) - exp(-x 4^{-k})`, and these differences telescope. -/
private theorem sum_mul_exp_neg_le {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    ∑ k ∈ Finset.range n, x * (1 / 4) ^ k * exp (-(x * (1 / 4) ^ k)) ≤ 4 / 3 := by
  have hstep (y : ℝ) : y * exp (-y) ≤ 4 / 3 * (exp (-(y / 4)) - exp (-y)) := by
    have h : exp (-(y / 4)) = exp (-y) * exp (3 / 4 * y) := by
      rw [← exp_add]
      ring_nf
    have h' := add_one_le_exp (3 / 4 * y)
    rw [h]
    nlinarith [exp_pos (-y)]
  calc ∑ k ∈ Finset.range n, x * (1 / 4) ^ k * exp (-(x * (1 / 4) ^ k))
      ≤ ∑ k ∈ Finset.range n,
          4 / 3 * (exp (-(x * (1 / 4) ^ (k + 1))) - exp (-(x * (1 / 4) ^ k))) :=
        Finset.sum_le_sum fun k _ ↦ (hstep _).trans_eq (by rw [pow_succ]; ring_nf)
    _ = 4 / 3 * (exp (-(x * (1 / 4) ^ n)) - exp (-x)) := by
        rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ exp (-(x * (1 / 4) ^ k)))]
        simp
    _ ≤ 4 / 3 := by
        have h₁ : exp (-(x * (1 / 4) ^ n)) ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
        linarith [exp_pos (-x)]

/-- For `0 ≤ y ≤ S`, `(1 - exp(-y))²` is at most `exp S` times `y exp(-y)`. -/
private theorem one_sub_exp_neg_sq_le {y S : ℝ} (hy : 0 ≤ y) (hyS : y ≤ S) :
    (1 - exp (-y)) ^ 2 ≤ exp S * (y * exp (-y)) := by
  have h₁ : 0 ≤ 1 - exp (-y) := sub_nonneg.2 (exp_le_one_iff.2 (neg_nonpos.2 hy))
  calc (1 - exp (-y)) ^ 2 ≤ 1 - exp (-y) := by nlinarith [exp_pos (-y)]
    _ ≤ y := by linarith [add_one_le_exp (-y)]
    _ = exp y * (y * exp (-y)) := by
        rw [mul_left_comm, ← exp_add, add_neg_cancel, exp_zero, mul_one]
    _ ≤ exp S * (y * exp (-y)) := by gcongr

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F]

omit [CompleteSpace F] in
/-- The pointwise bound on the Fourier side, at a frequency of size `r`, for
`TauCeti.sum_norm_fourierMultiplierCLM_sub_heatSemigroup_sq_le`. -/
private theorem norm_smul_sub_exp_smul_sq_le {R : ℝ} (φ : F) {k : ℕ} {a : ℂ} (ha : ‖a‖ ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) (har : 2 ^ k * R < r → a = 0) (t : ℝ≥0) (ht : t = (1 / 4) ^ k) :
    ‖a • (φ - exp (-(4 * π ^ 2 * t * r ^ 2)) • φ)‖ ^ 2 ≤
      exp (4 * π ^ 2 * R ^ 2) * (4 * π ^ 2 * r ^ 2 * (1 / 4) ^ k *
        exp (-(4 * π ^ 2 * r ^ 2 * (1 / 4) ^ k)) * ‖φ‖ ^ 2) := by
  have hy : 4 * π ^ 2 * (t : ℝ) * r ^ 2 = 4 * π ^ 2 * r ^ 2 * (1 / 4) ^ k := by
    rw [ht]
    push_cast
    ring
  rw [hy]
  set y : ℝ := 4 * π ^ 2 * r ^ 2 * (1 / 4) ^ k with hy_def
  rcases lt_or_ge (2 ^ k * R) r with hlt | hge
  · rw [har hlt, zero_smul, norm_zero, zero_pow two_ne_zero]
    positivity
  have hyS : y ≤ 4 * π ^ 2 * R ^ 2 := by
    calc y ≤ 4 * π ^ 2 * (2 ^ k * R) ^ 2 * (1 / 4) ^ k := by
          rw [hy_def]
          gcongr
      _ = 4 * π ^ 2 * R ^ 2 * ((2 * 2) * (1 / 4)) ^ k := by
          rw [mul_pow (2 * 2 : ℝ), mul_pow (2 : ℝ)]
          ring
      _ = 4 * π ^ 2 * R ^ 2 := by norm_num
  have hφ : φ - exp (-y) • φ = (1 - exp (-y)) • φ := by rw [sub_smul, one_smul]
  rw [hφ, norm_smul, norm_smul, mul_pow, mul_pow, norm_eq_abs, sq_abs]
  calc ‖a‖ ^ 2 * ((1 - exp (-y)) ^ 2 * ‖φ‖ ^ 2) ≤ 1 * ((1 - exp (-y)) ^ 2 * ‖φ‖ ^ 2) := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) ha
    _ ≤ exp (4 * π ^ 2 * R ^ 2) * (y * exp (-y)) * ‖φ‖ ^ 2 := by
        rw [one_mul]
        gcongr
        exact one_sub_exp_neg_sq_le (by positivity) hyS
    _ = exp (4 * π ^ 2 * R ^ 2) * (y * exp (-y) * ‖φ‖ ^ 2) := by ring

/-- **The gradients of the heat flow at the dyadic times are square-summable.** For `f ∈ L²`,
`∑ₖ 4^{-k} |e^{4^{-k} Δ} f|²_{\dot H^1} ≤ ‖f‖₂²`. -/
theorem sum_mul_eHomogeneousSobolevNorm_heatSemigroup_sq_le (f : Lp F 2 (volume : Measure E))
    (n : ℕ) :
    ∑ k ∈ Finset.range n, ENNReal.ofReal ((1 / 4) ^ k) * Lp.eHomogeneousSobolevNorm
      (heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f) 1 ^ 2 ≤ ‖f‖ₑ ^ 2 := by
  simp_rw [eHomogeneousSobolevNorm_heatSemigroup_sq zero_le_one]
  rw [← Lp.eHomogeneousSobolevNorm_zero, Lp.eHomogeneousSobolevNorm_sq le_rfl]
  simp_rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← lintegral_finsetSum' _ fun k _ ↦ by fun_prop]
  refine lintegral_mono fun ξ ↦ ?_
  simp only [mul_zero, ENNReal.rpow_zero, one_mul, mul_one, ← mul_assoc, ← Finset.sum_mul]
  refine mul_le_of_le_one_left zero_le ?_
  -- With `x = 8π²‖ξ‖²` the weights are half of the terms of `sum_mul_exp_neg_le`.
  have hterm (k : ℕ) : ENNReal.ofReal ((1 / 4) ^ k) * ENNReal.ofReal (2 * π * ‖ξ‖) ^ (2 : ℝ) *
      ENNReal.ofReal (exp (-(8 * π ^ 2 * ((1 / 4 : ℝ≥0) ^ k : ℝ≥0) * ‖ξ‖ ^ 2))) =
        ENNReal.ofReal (1 / 2 * (8 * π ^ 2 * ‖ξ‖ ^ 2 * (1 / 4) ^ k *
          exp (-(8 * π ^ 2 * ‖ξ‖ ^ 2 * (1 / 4) ^ k)))) := by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    push_cast
    ring_nf
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_one.2 ?_
  linarith [sum_mul_exp_neg_le (by positivity : 0 ≤ 8 * π ^ 2 * ‖ξ‖ ^ 2) n]

/-- **The heat flow at the dyadic times on low frequencies.** Let `f ∈ L²` and let the symbols
`mₖ`, bounded by `1`, vanish at frequencies larger than `2^k R`. On the frequencies that `mₖ`
keeps, `f` and its heat average at the time `4^{-k}` differ by a square-summable sequence:
`∑ₖ ‖T_{mₖ} (f - e^{4^{-k} Δ} f)‖₂² ≤ (4 / 3) exp(4π² R²) ‖f‖₂²`. -/
theorem sum_norm_fourierMultiplierCLM_sub_heatSemigroup_sq_le {R : ℝ}
    {m : ℕ → Lp ℂ ∞ (volume : Measure E)} (hm : ∀ k, ∀ᵐ ξ, ‖m k ξ‖ ≤ 1)
    (hmR : ∀ k, ∀ᵐ ξ, 2 ^ k * R < ‖ξ‖ → m k ξ = 0) (f : Lp F 2 (volume : Measure E)) (n : ℕ) :
    ∑ k ∈ Finset.range n, ‖Lp.fourierMultiplierCLM F (m k)
      (f - heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f)‖ ^ 2 ≤
        4 / 3 * exp (4 * π ^ 2 * R ^ 2) * ‖f‖ ^ 2 := by
  have hnorm (h : Lp F 2 (volume : Measure E)) :
      ‖h‖ ^ 2 = ∫ ξ, ‖(𝓕 h : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
    rw [Lp.integral_norm_sq_eq_norm_sq, Lp.norm_fourier_eq]
  set c : ℝ := exp (4 * π ^ 2 * R ^ 2)
  have hfi : Integrable (fun ξ ↦ ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) :=
    (Lp.memLp _).integrable_norm_pow two_ne_zero
  -- The weights of `sum_mul_exp_neg_le`, with `x = 4π²‖ξ‖²`.
  set w : ℕ → E → ℝ := fun k ξ ↦ 4 * π ^ 2 * ‖ξ‖ ^ 2 * (1 / 4) ^ k *
    exp (-(4 * π ^ 2 * ‖ξ‖ ^ 2 * (1 / 4) ^ k))
  have hwi (k : ℕ) :
      Integrable (fun ξ ↦ c * (w k ξ * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2)) := by
    refine (hfi.bdd_mul (c := 4 / 3) (by fun_prop) (.of_forall fun ξ ↦ ?_)).const_mul c
    rw [norm_of_nonneg (by positivity)]
    exact (Finset.single_le_sum (f := fun k ↦ w k ξ) (fun k _ ↦ by positivity)
      (Finset.self_mem_range_succ k)).trans
        (sum_mul_exp_neg_le (by positivity : 0 ≤ 4 * π ^ 2 * ‖ξ‖ ^ 2) (k + 1))
  have hterm (k : ℕ) : ‖Lp.fourierMultiplierCLM F (m k)
      (f - heatSemigroup (p := 2) ENNReal.ofNat_ne_top ((1 / 4) ^ k) f)‖ ^ 2 ≤
        ∫ ξ, c * (w k ξ * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) := by
    rw [hnorm]
    refine integral_mono_ae ((Lp.memLp _).integrable_norm_pow two_ne_zero) (hwi k) ?_
    rw [Lp.fourier_fourierMultiplierCLM, FourierTransform.fourier_sub]
    filter_upwards [Lp.coeFn_lpSMul (r := 2) (m k) (𝓕 f - 𝓕 (heatSemigroup (p := 2)
        ENNReal.ofNat_ne_top ((1 / 4) ^ k) f) : Lp F 2 (volume : Measure E)),
      Lp.coeFn_sub (𝓕 f : Lp F 2 (volume : Measure E)) (𝓕 (heatSemigroup (p := 2)
        ENNReal.ofNat_ne_top ((1 / 4) ^ k) f)), coeFn_fourier_heatSemigroup ((1 / 4) ^ k) f,
      hm k, hmR k] with ξ h₁ h₂ h₃ h₄ h₅
    rw [h₁, Pi.smul_apply', h₂, Pi.sub_apply, h₃]
    exact norm_smul_sub_exp_smul_sq_le _ h₄ (norm_nonneg ξ) h₅ _ rfl
  calc _ ≤ ∑ k ∈ Finset.range n,
        ∫ ξ, c * (w k ξ * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ hterm k
    _ = ∫ ξ, ∑ k ∈ Finset.range n,
        c * (w k ξ * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2) :=
        (integral_finsetSum _ fun k _ ↦ hwi k).symm
    _ ≤ ∫ ξ, 4 / 3 * c * ‖(𝓕 f : Lp F 2 (volume : Measure E)) ξ‖ ^ 2 := by
        refine integral_mono (integrable_finsetSum _ fun k _ ↦ hwi k) (hfi.const_mul _) fun ξ ↦ ?_
        dsimp only
        rw [← Finset.mul_sum, ← Finset.sum_mul, mul_comm (4 / 3 : ℝ) c, mul_assoc c]
        gcongr
        exact sum_mul_exp_neg_le (by positivity) n
    _ = 4 / 3 * c * ‖f‖ ^ 2 := by rw [integral_const_mul, hnorm]

end TauCeti
