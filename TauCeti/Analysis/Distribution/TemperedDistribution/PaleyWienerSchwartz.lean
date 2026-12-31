/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Support
public import TauCeti.Analysis.Distribution.TemperedDistribution.Weighted
import TauCeti.Analysis.Complex.PhragmenLindelof.Basic
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.Distribution.TemperedDistribution.Support
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.PaleyWiener.DecaySupport
import TauCeti.Analysis.Fourier.PaleyWiener.Regularization
import TauCeti.Analysis.SpecialFunctions.JapaneseBracket.Weighted
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The Paley–Wiener–Schwartz theorem on the line: sufficiency

Let `F` be an entire function with values in a complex Banach space such that
`‖F z‖ ≤ C (1 + ‖z‖) ^ N * exp (2 π R |Im z|)` for all `z`, with real `C`, `N` and `R`. The
restriction of `F` to the real line is the Fourier transform of a tempered distribution supported
in `[-R, R]`. The same holds if `F` has exponential type at most `2 π R` and
`‖F x‖ ≤ C (1 + |x|) ^ N` for real `x`. For `R < 0` the interval is empty, and the distribution
is zero.

The two existence theorems are stated for values in any complex normed space. If that space is not
complete, the integrals in them are zero by convention and they carry no information.

## Main results

* `TemperedDistribution.dsupport_fourierInv_ofIntegrableWeighted_subset_Icc`: under the growth
  bound, the inverse Fourier transform of the distribution defined by `F` on the line is supported
  in `[-R, R]`.
* `TemperedDistribution.exists_dsupport_subset_Icc_fourier_eq_of_norm_le`: under the growth bound,
  `F` restricted to the line is the Fourier transform of a distribution supported in `[-R, R]`.
* `TemperedDistribution.exists_dsupport_subset_Icc_fourier_eq_of_exp_type`: the same for
  exponential type at most `2 π R` and polynomial growth on the line.

## References

* A. I. Zayed, *Handbook of Function and Generalized Function Transformations*, CRC Press, 1996,
  Theorem 12.28, p. 253.
-/

public section

open Complex Distribution Filter MeasureTheory Set TauCeti
open scoped FourierTransform Real SchwartzMap Topology

namespace TemperedDistribution

/-- A bound by a real power of `1 + ‖z‖` gives one by a natural power. -/
private theorem exists_nat_norm_le {E : Type*} [SeminormedAddCommGroup E] {F : ℂ → E}
    {R C N : ℝ}
    (h : ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ N * Real.exp (2 * π * R * |z.im|)) :
    ∃ n : ℕ, ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ n * Real.exp (2 * π * R * |z.im|) := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  refine ⟨⌈N⌉₊, fun z ↦ (h z).trans ?_⟩
  rw [← Real.rpow_natCast]
  gcongr
  · exact le_add_of_nonneg_right (norm_nonneg z)
  · exact Nat.le_ceil N

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ → E} {R C : ℝ}

/-- One factor of the sinc regularization absorbs one power of `1 + ‖z‖`, at the cost of a small
increase of the exponential type. -/
private theorem norm_entireSincRegularization_one_mul_le {r : ℝ} (hr : 0 < r) (x y : ℝ) :
    ‖entireSincRegularization r 1 (x + y * I)‖ * (1 + ‖(x + y * I : ℂ)‖) ≤
      2 * (1 + r⁻¹ ^ 2) * (1 + r⁻¹) * Real.exp (3 * r * |y|) := by
  have hs := norm_entireSincRegularization_le_of_horizontal_bound (F := 1) (a := 0) (C := 1) hr
    (by simp) x y
  have hy : 1 + |y| ≤ (1 + r⁻¹) * Real.exp (r * |y|) := by
    have h₁ : 1 ≤ Real.exp (r * |y|) := Real.one_le_exp (by positivity)
    have h₂ : |y| ≤ r⁻¹ * Real.exp (r * |y|) := by
      rw [le_inv_mul_iff₀ hr]
      linarith [Real.add_one_le_exp (r * |y|)]
    linarith
  have hz : 1 + ‖(x + y * I : ℂ)‖ ≤ 2 * (1 + x ^ 2) * ((1 + r⁻¹) * Real.exp (r * |y|)) := by
    have h := norm_le_abs_re_add_abs_im (x + y * I : ℂ)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h
    calc 1 + ‖(x + y * I : ℂ)‖ ≤ (1 + |x|) * (1 + |y|) := by
          linarith [mul_nonneg (abs_nonneg x) (abs_nonneg y)]
      _ ≤ _ := mul_le_mul (by nlinarith [sq_abs x, sq_nonneg (|x| - 1)]) hy (by positivity)
          (by positivity)
  calc _ ≤ (1 * (1 + r⁻¹ ^ 2) * Real.exp ((0 + 2 * r) * |y|) * (1 + x ^ 2)⁻¹) *
        (2 * (1 + x ^ 2) * ((1 + r⁻¹) * Real.exp (r * |y|))) :=
        mul_le_mul hs hz (by positivity) (by positivity)
    _ = 2 * (1 + r⁻¹ ^ 2) * (1 + r⁻¹) *
        (Real.exp ((0 + 2 * r) * |y|) * Real.exp (r * |y|)) * ((1 + x ^ 2)⁻¹ * (1 + x ^ 2)) := by
        ring
    _ = _ := by
        rw [inv_mul_cancel₀ (by positivity), mul_one, ← Real.exp_add,
          show (0 + 2 * r) * |y| + r * |y| = 3 * r * |y| by ring]

/-- Multiplication by a power of the sinc regularization of `1` turns polynomial growth of
degree `n` on horizontal lines into quadratic decay. -/
private theorem exists_norm_entireSincRegularization_pow_smul_le {n : ℕ}
    (h : ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ n * Real.exp (2 * π * R * |z.im|)) {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, ∀ x y : ℝ, ‖entireSincRegularization r 1 (x + y * I) ^ (n + 1) • F (x + y * I)‖ ≤
      B * Real.exp ((2 * π * R + (3 * n + 2) * r) * |y|) * (1 + x ^ 2)⁻¹ := by
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (h 0)
  refine ⟨(1 + r⁻¹ ^ 2) * (2 * (1 + r⁻¹ ^ 2) * (1 + r⁻¹)) ^ n * C, fun x y ↦ ?_⟩
  have hs := norm_entireSincRegularization_le_of_horizontal_bound (F := 1) (a := 0) (C := 1) hr
    (by simp) x y
  have hF := h (x + y * I)
  rw [show (x + y * I : ℂ).im = y by simp] at hF
  have hsw := norm_entireSincRegularization_one_mul_le hr x y
  set s := ‖entireSincRegularization r 1 (x + y * I)‖
  set w := 1 + ‖(x + y * I : ℂ)‖
  set A := 2 * (1 + r⁻¹ ^ 2) * (1 + r⁻¹)
  calc _ = s ^ (n + 1) * ‖F (x + y * I)‖ := by rw [norm_smul, norm_pow]
    _ ≤ s ^ (n + 1) * (C * w ^ n * Real.exp (2 * π * R * |y|)) := by gcongr
    _ = s * (s * w) ^ n * (C * Real.exp (2 * π * R * |y|)) := by
        rw [mul_pow]
        ring
    _ ≤ (1 * (1 + r⁻¹ ^ 2) * Real.exp ((0 + 2 * r) * |y|) * (1 + x ^ 2)⁻¹) *
        (A * Real.exp (3 * r * |y|)) ^ n * (C * Real.exp (2 * π * R * |y|)) := by gcongr
    _ = (1 + r⁻¹ ^ 2) * A ^ n * C * (Real.exp ((0 + 2 * r) * |y|) *
        Real.exp (n * (3 * r * |y|)) * Real.exp (2 * π * R * |y|)) * (1 + x ^ 2)⁻¹ := by
        rw [mul_pow, ← Real.exp_natCast_mul]
        ring
    _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add, show (0 + 2 * r) * |y| + n * (3 * r * |y|) +
          2 * π * R * |y| = (2 * π * R + (3 * n + 2) * r) * |y| by ring]

/-- For a small scale, the regularized function pairs to zero with the inverse transform of a
Schwartz function that vanishes on `[-R', R']`, where `R < R'`. -/
private theorem integral_fourierInv_smul_entireSincRegularization_pow_smul_eq_zero {n : ℕ}
    (hF : Differentiable ℂ F)
    (h : ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ n * Real.exp (2 * π * R * |z.im|)) {r R' : ℝ} (hr : 0 < r)
    (hrR : 2 * π * R + (3 * n + 2) * r < 2 * π * R') {φ : 𝓢(ℝ, ℂ)}
    (hφ : ∀ ξ, φ ξ ≠ 0 → R' < |ξ|) :
    ∫ x : ℝ, (𝓕⁻ φ) x • entireSincRegularization r 1 x ^ (n + 1) • F x = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact integral_of_not_completeSpace hE
  obtain ⟨B, hB⟩ := exists_norm_entireSincRegularization_pow_smul_le h hr
  let G : ℂ → E := fun z ↦ entireSincRegularization r 1 z ^ (n + 1) • F z
  have hG : Differentiable ℂ G :=
    ((differentiable_entireSincRegularization (differentiable_const 1) r).pow _).smul hF
  have hi : Integrable fun x : ℝ ↦ G x :=
    (integrable_inv_one_add_sq.const_mul B).mono'
      (hG.continuous.comp continuous_ofReal).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by simpa [G] using hB x 0)
  have hpair := φ.integrable.integral_bilin_fourierInv_eq hi (.lsmul ℂ ℂ)
  simp only [ContinuousLinearMap.lsmul_apply, ← SchwartzMap.fourierInv_coe] at hpair
  refine hpair.trans (integral_eq_zero_of_ae (ae_of_all _ fun ξ ↦ ?_))
  by_cases hξ : φ ξ = 0
  · simp [hξ]
  · have hzero : 𝓕⁻ (fun x : ℝ ↦ G x) ξ = 0 := by
      rw [Real.fourierInv_eq_fourier_neg]
      refine fourier_eq_zero_of_horizontal_decay_of_lt_abs G hG hB (hrR.trans ?_)
      rw [abs_neg]
      gcongr
      exact hφ ξ hξ
    simp [hzero]

/-- The support statement for a natural exponent. -/
private theorem dsupport_fourierInv_ofIntegrableWeighted_subset_Icc_of_pow [CompleteSpace E] {n : ℕ}
    (hF : Differentiable ℂ F)
    (h : ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ n * Real.exp (2 * π * R * |z.im|)) (k : ℕ) :
    dsupport (𝓕⁻ (ofIntegrableWeighted (fun x : ℝ ↦ F x) k) : 𝓢'(ℝ, E)) ⊆ Icc (-R) R := by
  intro ξ hξ
  by_contra hξR
  rw [mem_Icc, ← abs_le, not_le] at hξR
  obtain ⟨R', hR, hR'⟩ := exists_between hξR
  refine (notMem_dsupport_iff ξ).2 ⟨{η | R' < |η|}, fun φ hφ ↦ ?_,
    isOpen_lt continuous_const continuous_abs, hR'⟩ hξ
  by_cases hi : Integrable fun x : ℝ ↦ ((1 + ‖x‖ ^ 2) ^ k)⁻¹ • F x
  swap
  · simp [ofIntegrableWeighted_of_not_integrable hi]
  rw [fourierInv_apply, ofIntegrableWeighted_apply hi]
  -- The regularized pairings vanish for small scales and converge to the pairing with `F`.
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] 0, 2 * π * R + (3 * n + 2) * r < 2 * π * R' := by
    refine nhdsWithin_le_nhds ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const ?_)
    rw [mul_zero, add_zero]
    gcongr
  have hlim : Tendsto
      (fun r : ℝ ↦ ∫ x : ℝ, (𝓕⁻ φ) x • entireSincRegularization r 1 x ^ (n + 1) • F x)
      (𝓝[>] 0) (𝓝 (∫ x : ℝ, (𝓕⁻ φ) x • F x)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ ‖(𝓕⁻ φ) x • F x‖) (.of_forall fun r ↦ ?_) (.of_forall fun r ↦ ae_of_all _ fun x ↦ ?_)
      ((𝓕⁻ φ).integrable_smul_of_integrable_weighted hi).norm (ae_of_all _ fun x ↦ ?_)
    · exact ((𝓕⁻ φ).continuous.smul ((((differentiable_entireSincRegularization
        (differentiable_const 1) r).pow _).smul hF).continuous.comp
          continuous_ofReal)).aestronglyMeasurable
    · have hle : ‖entireSincRegularization r 1 x‖ ≤ 1 := by
        simpa using norm_entireSincRegularization_ofReal_le r 1 x
      rw [norm_smul, norm_smul, norm_smul, norm_pow]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hle)
    · have hc := ((continuous_entireSincRegularization_ofReal 1 x).tendsto 0).pow (n + 1)
      simpa using ((hc.mono_left nhdsWithin_le_nhds).smul_const (F x)).const_smul ((𝓕⁻ φ) x)
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hsmall, self_mem_nhdsWithin] with r hr hr₀
  exact (integral_fourierInv_smul_entireSincRegularization_pow_smul_eq_zero hF h hr₀ hr
    fun η hη ↦ hφ (subset_tsupport _ hη)).symm

/-- **Support of the inverse transform of an entire function.** If `F` is entire and
`‖F z‖ ≤ C (1 + ‖z‖) ^ N * exp (2 π R |Im z|)` for all `z`, the inverse Fourier transform of the
tempered distribution defined by the restriction of `F` to the line is supported in `[-R, R]`.
This holds for every weight exponent `k`; when `k` is too small for `F`, the distribution is zero
by definition. -/
theorem dsupport_fourierInv_ofIntegrableWeighted_subset_Icc [CompleteSpace E] {N : ℝ}
    (hF : Differentiable ℂ F)
    (h : ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ N * Real.exp (2 * π * R * |z.im|)) (k : ℕ) :
    dsupport (𝓕⁻ (ofIntegrableWeighted (fun x : ℝ ↦ F x) k) : 𝓢'(ℝ, E)) ⊆ Icc (-R) R := by
  obtain ⟨n, hn⟩ := exists_nat_norm_le h
  exact dsupport_fourierInv_ofIntegrableWeighted_subset_Icc_of_pow hF hn k

/-- **The Paley–Wiener–Schwartz theorem on the line, sufficiency.** If `F` is entire and
`‖F z‖ ≤ C (1 + ‖z‖) ^ N * exp (2 π R |Im z|)` for all `z`, then the restriction of `F` to the line
is the Fourier transform of a tempered distribution supported in `[-R, R]`. (If `E` is not
complete, the integrals are zero by convention and `u = 0`.) -/
theorem exists_dsupport_subset_Icc_fourier_eq_of_norm_le {N : ℝ} (hF : Differentiable ℂ F)
    (h : ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ N * Real.exp (2 * π * R * |z.im|)) :
    ∃ u : 𝓢'(ℝ, E), dsupport u ⊆ Icc (-R) R ∧
      ∀ φ : 𝓢(ℝ, ℂ), 𝓕 u φ = ∫ x : ℝ, φ x • F x := by
  by_cases hE : CompleteSpace E
  swap
  · -- The integrals are zero, so `u = 0` works.
    refine ⟨0, ?_, fun φ ↦ by simp [integral_of_not_completeSpace hE]⟩
    rw [Distribution.TemperedDistribution.dsupport_eq_empty_iff.2 rfl]
    exact empty_subset _
  obtain ⟨n, hn⟩ := exists_nat_norm_le h
  have hO : (fun x : ℝ ↦ F x) =O[cocompact ℝ] fun x ↦ ‖x‖ ^ (n : ℝ) := by
    have h₁ : (fun x : ℝ ↦ F x) =O[cocompact ℝ] fun x ↦ (1 + ‖x‖ ^ (1 : ℝ)) ^ (n : ℝ) :=
      .of_bound C (.of_forall fun x ↦ by
        rw [Real.rpow_one, Real.rpow_natCast, Real.norm_of_nonneg (by positivity)]
        simpa using hn x)
    simpa only [one_mul, Function.comp_def] using
      h₁.trans ((isTheta_one_add_rpow_rpow_atTop one_pos n).1.comp_tendsto
        tendsto_norm_cocompact_atTop)
  have hi : Integrable fun x : ℝ ↦ ((1 + ‖x‖ ^ 2) ^ (n + 1))⁻¹ • F x := by
    refine ((hF.continuous.comp continuous_ofReal).locallyIntegrable
      |>.integrable_rpow_neg_one_add_norm_sq_smul_of_isBigO hO
        (r := 2 * (n + 1 : ℕ)) ?_).congr (.of_forall fun x ↦ ?_)
    · rw [Module.finrank_self]
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · have hx : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
      simp only [neg_div, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.rpow_neg hx,
        Real.rpow_natCast, Function.comp_apply]
  refine ⟨_, dsupport_fourierInv_ofIntegrableWeighted_subset_Icc hF h (n + 1), fun φ ↦ ?_⟩
  rw [FourierTransform.fourier_fourierInv_eq, ofIntegrableWeighted_apply hi]

/-- **The Paley–Wiener–Schwartz theorem on the line, sufficiency, for exponential type.** If `F` is
entire of exponential type at most `2 π R` and `‖F x‖ ≤ C (1 + |x|) ^ N` for real `x`, then the
restriction of `F` to the line is the Fourier transform of a tempered distribution supported in
`[-R, R]`. (If `E` is not complete, the integrals are zero by convention and `u = 0`.) -/
theorem exists_dsupport_subset_Icc_fourier_eq_of_exp_type {N : ℝ} (hF : Differentiable ℂ F)
    (h : ∀ ε > 0, ∃ B : ℝ, ∀ z : ℂ, ‖F z‖ ≤ B * Real.exp ((2 * π * R + ε) * ‖z‖))
    (hre : ∀ x : ℝ, ‖F x‖ ≤ C * (1 + |x|) ^ N) :
    ∃ u : 𝓢'(ℝ, E), dsupport u ⊆ Icc (-R) R ∧
      ∀ φ : 𝓢(ℝ, ℂ), 𝓕 u φ = ∫ x : ℝ, φ x • F x :=
  exists_dsupport_subset_Icc_fourier_eq_of_norm_le hF
    (PhragmenLindelof.norm_le_mul_rpow_mul_exp_abs_im_of_forall_pos_norm_le_exp hF h hre)

end TemperedDistribution
