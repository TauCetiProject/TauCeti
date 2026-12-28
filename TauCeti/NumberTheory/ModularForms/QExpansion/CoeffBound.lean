/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.NumberTheory.ModularForms.Bounds
import TauCeti.Analysis.Complex.UpperHalfPlane.Topology
import TauCeti.Analysis.Fourier.FourierCoeffOn
import TauCeti.NumberTheory.ModularForms.QExpansion.SeriesDerivative

/-!
# Coefficient bounds from growth bounds

Let `f : ℍ → ℂ` have period `h > 0`, and be holomorphic and bounded at `i∞`. If `‖f‖ ≤ C` on the
horizontal line at height `y > 0`, then the `n`-th coefficient of its `q`-expansion is at most
`C exp(2π n y / h)` in norm. If `f(z) = O(Im(z)^{-e})` as `Im(z) → 0`, then the coefficients are
`O(n^e)`.

The bound `O(n^e)` adapts Mathlib's `qExpansion_coeff_isBigO_of_norm_isBigO`, which requires
`ModularFormClass`, to any periodic holomorphic function bounded at `i∞`, so that it also applies
to forms of half-integral weight.

The same bounds are stated for a function given everywhere on `ℍ` by a complete series
`f(τ) = ∑_{n ≥ 0} a(n) exp(2πi n τ / N)` with `N > 0`. For such `N`, the function has period `N`, is
holomorphic and bounded at `i∞`, and its `q`-expansion coefficients at width `N` are the `a(n)`, so
none of this has to be assumed.

## Main results

* `TauCeti.UpperHalfPlane.norm_qExpansion_coeff_le_of_forall_im_eq`: the bound of a coefficient by
  the supremum over one horizontal line.
* `TauCeti.UpperHalfPlane.qExpansion_coeff_isBigO_of_norm_isBigO`: the coefficient bound.
* `TauCeti.UpperHalfPlane.qExpansion_coeff_of_hasSum_cexp`: the `q`-expansion of a complete series.
* `TauCeti.UpperHalfPlane.norm_coeff_le_of_hasSum_cexp`,
  `TauCeti.UpperHalfPlane.isBigO_coeff_of_hasSum_cexp`: the two bounds for a complete series.
-/

public section

open Complex Filter Asymptotics
open UpperHalfPlane hiding I
open scoped Real Manifold Topology

namespace TauCeti.UpperHalfPlane

/-- **Coefficient bound from one horizontal line.** If `f : ℍ → ℂ` has period `h > 0`, is
holomorphic and bounded at `i∞`, and `‖f‖ ≤ C` on the horizontal line at height `y > 0`, then the
`n`-th coefficient of its `q`-expansion is at most `C exp(2π n y / h)` in norm. -/
theorem norm_qExpansion_coeff_le_of_forall_im_eq {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hfper : Function.Periodic (f ∘ ofComplex) h) (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f)
    {y C : ℝ} (hy : 0 < y) (hC : ∀ z : ℍ, z.im = y → ‖f z‖ ≤ C) (n : ℕ) :
    ‖(qExpansion h f).coeff n‖ ≤ C * Real.exp (2 * π * n * y / h) := by
  -- the coefficient is `exp(2π n y / h)` times a Fourier coefficient of `f` on the line
  rw [qExpansion_coeff_eq_exp_mul_fourierCoeffOn hh hfper hfhol hfbdd hy, norm_mul,
    Complex.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
  gcongr
  exact norm_fourierCoeffOn_le hh (fun x _ ↦ hC _ (by simp)) n

/-- **Coefficient bound from a growth bound.** If `f : ℍ → ℂ` has period `h > 0`, is holomorphic and
bounded at `i∞`, and satisfies `f(z) = O(Im(z)^{-e})` as `Im(z) → 0`, then the coefficients of
its `q`-expansion are `O(n^e)`. This adapts Mathlib's `qExpansion_coeff_isBigO_of_norm_isBigO`,
which requires `ModularFormClass`, to any periodic holomorphic function bounded at `i∞`. -/
theorem qExpansion_coeff_isBigO_of_norm_isBigO {f : ℍ → ℂ} {h : ℝ} (hh : 0 < h)
    (hfper : Function.Periodic (f ∘ ofComplex) h) (hfhol : MDiff f) (hfbdd : IsBoundedAtImInfty f)
    {e : ℝ} (hF : f =O[comap UpperHalfPlane.im (𝓝 0)] fun z ↦ z.im ^ (-e)) :
    (fun n : ℕ ↦ (qExpansion h f).coeff n) =O[atTop] fun n ↦ (n : ℝ) ^ e := by
  obtain ⟨C, -, hC⟩ := hF.exists_pos
  rw [isBigOWith_iff, eventually_comap] at hC
  refine IsBigO.of_bound (Real.exp (2 * π / h) * C) ?_
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).eventually hC] with n hn hCn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (norm_qExpansion_coeff_le_of_forall_im_eq hh hfper hfhol hfbdd (inv_pos.mpr hn')
    (C := C * (n : ℝ) ^ e) (fun w hw ↦ ?_) n).trans_eq ?_
  · have h := hCn w (by simpa using hw)
    rwa [hw, Real.inv_rpow hn'.le, Real.rpow_neg hn'.le, inv_inv,
      Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)] at h
  · rw [mul_assoc _ (n : ℝ), mul_inv_cancel₀ hn'.ne', mul_one,
      Real.norm_of_nonneg (Real.rpow_nonneg hn'.le _)]
    ring

/-! ### Functions given by a complete series -/

section HasSum

variable {f : ℍ → ℂ} {a : ℕ → ℂ} {N : ℝ}

/-- A function given on `ℍ` by a series `∑ a(n) exp(2πi n τ / N)` with `N ≠ 0` has period `N`. -/
theorem apply_vadd_of_hasSum_cexp (hN : N ≠ 0)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ)) (τ : ℍ) :
    f (N +ᵥ τ) = f τ := by
  refine (hf (N +ᵥ τ)).unique ((hf τ).congr_fun fun n ↦ ?_)
  congr 1
  rw [Complex.exp_eq_exp_iff_exists_int]
  refine ⟨n, ?_⟩
  rw [coe_vadd]
  push_cast
  field_simp [ofReal_ne_zero.mpr hN]
  ring

private lemma hasSum_smul_qParam_pow
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ)) (τ : ℍ) :
    HasSum (fun n : ℕ ↦ a n • Function.Periodic.qParam N τ ^ n) (f τ) := by
  refine (hf τ).congr_fun fun n ↦ ?_
  rw [smul_eq_mul, Function.Periodic.qParam, ← Complex.exp_natCast_mul]
  ring_nf

/-- A function given on `ℍ` by a series `∑ a(n) exp(2πi n τ / N)` with `N > 0` is bounded at
`i∞`. -/
theorem isBoundedAtImInfty_of_hasSum_cexp (hN : 0 < N)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ)) :
    IsBoundedAtImInfty f :=
  isBoundedAtImInfty_of_hasSum_qExpansion hN (hasSum_smul_qParam_pow hf)

/-- A function given on `ℍ` by a series `∑ a(n) exp(2πi n τ / N)` with `N > 0` satisfies the
hypotheses on `f` in the coefficient bounds above. -/
private lemma periodic_and_mdifferentiable_and_isBoundedAtImInfty_of_hasSum_cexp (hN : 0 < N)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ)) :
    Function.Periodic (f ∘ ofComplex) N ∧ MDiff f ∧ IsBoundedAtImInfty f :=
  ⟨periodic_comp_ofComplex_iff.mpr (apply_vadd_of_hasSum_cexp hN.ne' hf),
    mdifferentiable_of_hasSum_cexp hN hf, isBoundedAtImInfty_of_hasSum_cexp hN hf⟩

/-- If `f(τ) = ∑ a(n) exp(2πi n τ / N)` on `ℍ` with `N > 0`, the coefficients of the `q`-expansion
of `f` at width `N` are the `a(n)`. -/
theorem qExpansion_coeff_of_hasSum_cexp (hN : 0 < N)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ)) (n : ℕ) :
    (qExpansion N f).coeff n = a n := by
  obtain ⟨hper, hhol, hbdd⟩ :=
    periodic_and_mdifferentiable_and_isBoundedAtImInfty_of_hasSum_cexp hN hf
  exact (qExpansion_coeff_unique hN (analyticAt_cuspFunction_zero hN hper hhol hbdd)
    (hasSum_smul_qParam_pow hf) n).symm

/-- **Coefficient bound from one horizontal line, for a complete series.** If
`f(τ) = ∑ a(n) exp(2πi n τ / N)` on `ℍ` with `N > 0` and `‖f‖ ≤ C` at height `y > 0`, then
`‖a(n)‖ ≤ C exp(2π n y / N)`. -/
theorem norm_coeff_le_of_hasSum_cexp (hN : 0 < N)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ))
    {y C : ℝ} (hy : 0 < y) (hC : ∀ z : ℍ, z.im = y → ‖f z‖ ≤ C) (n : ℕ) :
    ‖a n‖ ≤ C * Real.exp (2 * π * n * y / N) := by
  obtain ⟨hper, hhol, hbdd⟩ :=
    periodic_and_mdifferentiable_and_isBoundedAtImInfty_of_hasSum_cexp hN hf
  rw [← qExpansion_coeff_of_hasSum_cexp hN hf]
  exact norm_qExpansion_coeff_le_of_forall_im_eq hN hper hhol hbdd hy hC n

/-- **Coefficient bound from a growth bound, for a complete series.** If
`f(τ) = ∑ a(n) exp(2πi n τ / N)` on `ℍ` with `N > 0` and `f(τ) = O((Im τ)^{-e})` as `Im τ → 0`,
then `a(n) = O(n^e)`. -/
theorem isBigO_coeff_of_hasSum_cexp (hN : 0 < N)
    (hf : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ a n * cexp (2 * π * I * n * τ / N)) (f τ))
    {e : ℝ} (hF : f =O[comap UpperHalfPlane.im (𝓝 0)] fun z ↦ z.im ^ (-e)) :
    a =O[atTop] fun n ↦ (n : ℝ) ^ e := by
  obtain ⟨hper, hhol, hbdd⟩ :=
    periodic_and_mdifferentiable_and_isBoundedAtImInfty_of_hasSum_cexp hN hf
  rw [← funext (qExpansion_coeff_of_hasSum_cexp hN hf)]
  exact qExpansion_coeff_isBigO_of_norm_isBigO hN hper hhol hbdd hF

end HasSum

end TauCeti.UpperHalfPlane
