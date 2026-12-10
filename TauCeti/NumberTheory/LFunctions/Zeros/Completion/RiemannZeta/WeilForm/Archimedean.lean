/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.PosLog
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.ShortSupport
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.MeasureTheory.Function.L1Space.Integrable

/-!
# The frequency term of the archimedean part of Weil's form for short support

In the additive variable `x = log t`, a test function `g` on `(0, ∞)` becomes
`F(x) = g(eˣ) e^{x/2}`, and on the critical line the archimedean part of Weil's explicit formula
for `W(g, g)` contains the frequency term `(2π)⁻¹ ∫ Re ψ(1/4 + iv/2) |F̂(v)|² dv`, with
`F̂(v) = ∫ F(x) e^{ivx} dx` and `ψ` the digamma function (Bombieri, (12.3)). With Mathlib's
normalization `𝓕 F ξ = ∫ e^{-2πi x ξ} F x dx`, substituting `v = -2πξ` and using
`Re ψ(conj z) = Re ψ(z)`, this term is `∫ Re ψ(1/4 + iπξ) ‖𝓕 F ξ‖² dξ`.

If `F` vanishes off a set of measure `|s|`, then for every `K ≥ 1`
`(log K (1 - |s| K / π) - 10) ∫ ‖F‖² ≤ ∫ Re ψ(1/4 + iπξ) ‖𝓕 F ξ‖² dξ`
(`TauCeti.LFunctions.mul_integral_norm_sq_le_integral_re_digamma_mul_norm_fourier_sq`).
This is the content of Bombieri's (12.6)–(12.9) for the frequency term. It combines the bound
`Re ψ(1/4 + iπξ) ≥ log⁺ (2π |ξ|) - 10`, from the second-order digamma expansion on the right
half-plane (`Complex.abs_re_digamma_sub_le_of_re_nonneg`), with the uncertainty principle for
short support (`TauCeti.mul_integral_norm_sq_le_integral_mul_norm_fourier_sq`). For support of
length `a < log 2` and `K = (1/a) (1 + log (1/a))⁻¹`, the factor is
`log (1/a) - log log (1/a) + O(1)`, which tends to infinity as `a → 0`; this growth is the source
of Yoshida's local positivity of `Re W(g, g)` for short support.

## References

* E. Bombieri, *Remarks on Weil's quadratic functional in the theory of prime numbers, I*,
  Rend. Mat. Acc. Lincei s. 9 v. 11 (2000), 183–233, §12, (12.3)–(12.9).
-/

public section

open Complex MeasureTheory Set
open scoped ENNReal FourierTransform

namespace TauCeti.LFunctions

/-- The digamma function on the line `Re z = 1/4`, at height `πξ`, has real part at least
`log⁺ (2π |ξ|) - 10`. -/
private theorem posLog_sub_le_re_digamma (ξ : ℝ) :
    Real.posLog (2 * Real.pi * |ξ|) - 10 ≤ (digamma (1 / 4 + (Real.pi * ξ : ℝ) * I)).re := by
  set z : ℂ := 1 / 4 + (Real.pi * ξ : ℝ) * I
  have hre : z.re = 1 / 4 := by simp [z]
  have him : z.im = Real.pi * ξ := by simp [z]
  have hz₁ : 1 / 4 ≤ ‖z‖ := hre ▸ (le_abs_self _).trans (abs_re_le_norm z)
  have hz₂ : Real.pi * |ξ| ≤ ‖z‖ := by
    simpa [him, abs_mul, abs_of_pos Real.pi_pos] using abs_im_le_norm z
  have hz : 0 < ‖z‖ := by linarith
  -- The second-order expansion `Re ψ(z) ≈ log ‖z‖ - Re (1 / (2z))` with its error term.
  have hψ := (abs_le.mp (abs_re_digamma_sub_le_of_re_nonneg (z := z) (by rw [hre]; norm_num))).1
  have hinv : ((2 * z)⁻¹).re ≤ 2 := by
    calc ((2 * z)⁻¹).re ≤ ‖(2 * z)⁻¹‖ := re_le_norm _
      _ = 1 / (2 * ‖z‖) := by rw [norm_inv, norm_mul, Complex.norm_two, one_div]
      _ ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
  have hsqrt : 4 / 3 ≤ √2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have herr : 1 / (2 * √2 * ‖z‖ ^ 2) ≤ 6 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hz₁ hz₁ (by norm_num) hz.le]
  -- `log⁺ (2π |ξ|) ≤ log (4 ‖z‖) = log 4 + log ‖z‖`, and `log 4 = 2 log 2 < 2`.
  have hlog : Real.posLog (2 * Real.pi * |ξ|) ≤ Real.log 4 + Real.log ‖z‖ := by
    rw [← Real.log_mul (by norm_num) hz.ne', ← Real.posLog_eq_log (by
      rw [abs_of_pos (by positivity)]
      linarith)]
    exact Real.posLog_le_posLog (by nlinarith [abs_nonneg ξ, Real.pi_pos]) (by nlinarith)
  have hlog4 : Real.log 4 < 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {F : ℝ → E} {s : Set ℝ}

/-- **Bombieri's lower bound for the frequency term.** If `F ∈ L²(ℝ)` vanishes off a set `s` of
finite measure `|s|`, then for every `K ≥ 1`,
`(log K (1 - |s| K / π) - 10) ∫ ‖F‖² ≤ ∫ Re ψ(1/4 + iπξ) ‖𝓕 F ξ‖² dξ`, where `ψ` is the digamma
function and the right side is assumed absolutely convergent. -/
theorem mul_integral_norm_sq_le_integral_re_digamma_mul_norm_fourier_sq (hF : MemLp F 2)
    (hFs : Function.support F ⊆ s) (hs : volume s ≠ ∞) {K : ℝ} (hK : 1 ≤ K)
    (hψF : Integrable fun ξ : ℝ ↦
      (digamma (1 / 4 + (Real.pi * ξ : ℝ) * I)).re * ‖𝓕 F ξ‖ ^ 2) :
    (Real.log K * (1 - volume.real s * K / Real.pi) - 10) * ∫ x, ‖F x‖ ^ 2 ≤
      ∫ ξ : ℝ, (digamma (1 / 4 + (Real.pi * ξ : ℝ) * I)).re * ‖𝓕 F ξ‖ ^ 2 := by
  have hF₁ : Integrable F := hF.integrable_of_ae_notMem_eq_zero one_le_two hs
    (.of_forall fun _ hx ↦ Function.notMem_support.mp fun h ↦ hx (hFs h))
  have hG : Integrable fun ξ ↦ ‖𝓕 F ξ‖ ^ 2 :=
    (hF₁.memLp_fourier_two hF).integrable_norm_pow two_ne_zero
  -- Apply the uncertainty principle to the weight `Re ψ(1/4 + iπξ) + 10 ≥ log⁺ (2π |ξ|)`,
  -- which is at least `log K` beyond the frequency `K / (2π)`.
  have h := mul_integral_norm_sq_le_integral_mul_norm_fourier_sq hF hFs hs
    (w := fun ξ ↦ (digamma (1 / 4 + (Real.pi * ξ : ℝ) * I)).re + 10)
    (c := Real.log K) (T := K / (2 * Real.pi)) (Real.log_nonneg hK)
    (by positivity)
    (fun ξ ↦ by linarith [posLog_sub_le_re_digamma ξ, Real.posLog_nonneg (x := 2 * Real.pi * |ξ|)])
    (fun ξ hξ ↦ by
      have hK' : K < 2 * Real.pi * |ξ| := by
        rw [div_lt_iff₀ (by positivity)] at hξ
        linarith
      have := Real.log_le_log (by linarith) hK'.le
      have := le_max_right 0 (Real.log (2 * Real.pi * |ξ|))
      rw [← Real.posLog_apply] at this
      linarith [posLog_sub_le_re_digamma ξ])
    ((hψF.add (hG.const_mul 10)).congr (.of_forall fun _ ↦ by simp only [Pi.add_apply]; ring))
  simp only [add_mul] at h
  rw [integral_add hψF (hG.const_mul 10), integral_const_mul,
    hF₁.integral_norm_sq_fourier hF] at h
  have hK : 2 * (K / (2 * Real.pi)) * volume.real s = volume.real s * K / Real.pi := by
    field_simp
  rw [hK] at h
  linarith

end TauCeti.LFunctions
