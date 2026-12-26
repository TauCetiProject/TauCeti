/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.SpecificLimits.Normed
public import TauCeti.Analysis.Fourier.RieszTransform.Hilbert.Periodic.Basic

/-!
# Geometric series for the Herglotz–Riesz and Poisson kernels

When the pole `w` is strictly closer to the center `c` than the boundary point `z`, the
Herglotz–Riesz kernel `((z - c) + (w - c)) / ((z - c) - (w - c))` is a geometric series in the
ratio `q = (w - c) / (z - c)`:

`herglotzRieszKernel c w z = 1 + 2 * ∑ n ≥ 1, q ^ n`.

Taking real parts gives the corresponding expansion of the Poisson kernel. On the unit circle,
with `w = r * exp (i * φ)` and `z = exp (i * θ)`, this is the classical Fourier series

`(1 - r ^ 2) / (1 + r ^ 2 - 2 * r * cos (θ - φ)) = 1 + 2 * ∑ n ≥ 1, r ^ n * cos (n * (θ - φ))`,

which identifies, for instance, the Fourier coefficients of wrapped Cauchy densities.

Taking imaginary parts on the unit circle gives the Fourier series `∑ m : ℤ, σ m * r ^ |m| * e_m` of
the conjugate Poisson kernel, where `σ m = -i sign(m)` is the symbol `Int.periodicHilbertSymbol` of
the periodic Hilbert transform (`TauCeti.hasSum_fourier_im_herglotzRieszKernel`).

## References

* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw–Hill (1987), section 11.5.
-/

public section

noncomputable section

namespace TauCeti

open Complex

/-- **Geometric series of the Herglotz–Riesz kernel.** If `‖w - c‖ < ‖z - c‖`, then
`herglotzRieszKernel c w z = 1 + 2 * ∑ n ≥ 1, ((w - c) / (z - c)) ^ n`. -/
theorem hasSum_herglotzRieszKernel {c w z : ℂ} (h : ‖w - c‖ < ‖z - c‖) :
    HasSum (fun n : ℕ ↦ 2 * ((w - c) / (z - c)) ^ (n + 1))
      (herglotzRieszKernel c w z - 1) := by
  set q := (w - c) / (z - c) with hq
  have hz : z - c ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt h)
  have hq1 : ‖q‖ < 1 := by
    rwa [hq, norm_div, div_lt_one (norm_pos_iff.mpr hz)]
  have h1q : 1 - q ≠ 0 := by
    intro h0
    rw [sub_eq_zero] at h0
    exact hq1.ne (by rw [← h0, norm_one])
  convert ((hasSum_geometric_of_norm_lt_one hq1).mul_left (2 * q)) using 1
  · funext n
    ring
  · rw [herglotzRieszKernel_def]
    have hw : w - c = q * (z - c) := by rw [hq, div_mul_cancel₀ _ hz]
    rw [hw]
    field_simp
    ring

/-- **Fourier series of the Poisson kernel.** If `‖w - c‖ < ‖z - c‖`, then
`poissonKernel c w z = 1 + 2 * ∑ n ≥ 1, re (((w - c) / (z - c)) ^ n)`. -/
theorem hasSum_poissonKernel {c w z : ℂ} (h : ‖w - c‖ < ‖z - c‖) :
    HasSum (fun n : ℕ ↦ 2 * (((w - c) / (z - c)) ^ (n + 1)).re)
      (poissonKernel c w z - 1) := by
  have := reCLM.hasSum (hasSum_herglotzRieszKernel h)
  rw [poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply]
  simpa using this

open scoped ComplexConjugate in
/-- For `|r| < 1`, the imaginary part of the Herglotz–Riesz kernel on the circle has Fourier
coefficients `-i sign(m) r^{|m|}`: they are the symbol of the periodic Hilbert transform times
`r^{|m|}`. -/
theorem hasSum_fourier_im_herglotzRieszKernel {r : ℝ} (hr : |r| < 1)
    (s : AddCircle (1 : ℝ)) :
    HasSum (fun m : ℤ ↦ AddCircle.fourier m s • (Int.periodicHilbertSymbol m * (r : ℂ) ^ m.natAbs))
      ((herglotzRieszKernel 0 (r * AddCircle.toCircle s) 1).im : ℂ) := by
  have h := (hasSum_herglotzRieszKernel (c := 0) (z := 1)
    (w := r * AddCircle.toCircle s) (by simpa using hr)).mul_left (-I / 2)
  simp only [sub_zero, div_one] at h
  set w : ℂ := r * AddCircle.toCircle s with hw
  set g : ℤ → ℂ := fun m ↦
    AddCircle.fourier m s • (Int.periodicHilbertSymbol m * (r : ℂ) ^ m.natAbs) with hg
  have hpos (n : ℕ) : g (n + 1 : ℕ) = -I / 2 * (2 * w ^ (n + 1)) := by
    have hσ : Int.periodicHilbertSymbol (n + 1 : ℕ) = -I :=
      Int.periodicHilbertSymbol_of_pos (by positivity)
    simp only [hg, fourier_apply_eq_coe_toCircle_zpow, hσ, zpow_natCast, Int.natAbs_natCast,
      hw, mul_pow, smul_eq_mul]
    ring
  have hneg (n : ℕ) : g (-(n + 1 : ℤ)) = conj (g (n + 1 : ℕ)) := by
    rw [← Nat.cast_add_one]
    simp only [hg, AddCircle.fourier_neg, Int.periodicHilbertSymbol_neg, Int.natAbs_neg,
      smul_eq_mul, map_mul, map_pow, conj_ofReal, Int.conj_periodicHilbertSymbol]
  have h1 : HasSum (fun n : ℕ ↦ g (n + 1 : ℕ)) (-I / 2 * (herglotzRieszKernel 0 w 1 - 1)) := by
    simpa only [hpos] using h
  have h0 : HasSum (fun n : ℕ ↦ g n) (-I / 2 * (herglotzRieszKernel 0 w 1 - 1)) := by
    refine (hasSum_nat_add_iff' 1).1 ?_
    simpa [hg] using h1
  have h2 : HasSum (fun n : ℕ ↦ g (-(n + 1 : ℤ)))
      (conj (-I / 2 * (herglotzRieszKernel 0 w 1 - 1))) := by
    simpa only [hneg, Function.comp_def] using h1.map (starRingEnd ℂ) continuous_conj
  have hre : (-I / 2 * (herglotzRieszKernel 0 w 1 - 1)).re =
      (herglotzRieszKernel 0 w 1).im / 2 := by
    simp
    ring
  convert h0.of_nat_of_neg_add_one h2 using 1
  rw [add_conj, hre, ofReal_mul, ofReal_div, ofReal_ofNat, mul_div_cancel₀ _ two_ne_zero]

end TauCeti
