/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Whittaker.M
import TauCeti.Analysis.Complex.Basic
import TauCeti.Analysis.InnerProductSpace.CompleteSquare
import TauCeti.Analysis.SpecialFunctions.Complex.Exp.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.LargeParameter

/-!
# Whittaker M for large μ

For fixed `κ` and `R`, the Whittaker function satisfies `M_{κ,μ}(z) = z^{1/2 + μ} (1 + O(μ⁻¹))` as
`μ → ∞` with `0 ≤ re μ`, uniformly for `‖z‖ ≤ R` (DLMF 13.20.1, there in the smaller sector
`|ph μ| ≤ π/2 - δ`). With `a = 1/2 + μ - κ` and `b = 1 + 2μ`, each ratio `(a + k)/(b + k)` differs
from `1/2` by `(k - 2κ)/(2(b + k))`, so `(a)ₛ/(b)ₛ - 2⁻ˢ = O(Cˢ/μ)` and
`M(a, b, z) - e^{z/2} = O(μ⁻¹)`.

## References

* *NIST Digital Library of Mathematical Functions*, [§13.8](https://dlmf.nist.gov/13.8) and
  [§13.20](https://dlmf.nist.gov/13.20).
* W. Magnus, F. Oberhettinger and R. P. Soni, *Formulas and Theorems for the Special Functions of
  Mathematical Physics*, §6.8.3 and §7.6.2.
-/

public section

namespace Complex

/-- DLMF 13.20.1 with a uniform constant: for fixed `κ` and `R`, there is `C` with
`‖μ‖ ‖M_{κ,μ}(z) - z^{1/2 + μ}‖ ≤ C ‖z^{1/2 + μ}‖` for all `μ` with `0 ≤ re μ` and all `‖z‖ ≤ R`.
Thus `M_{κ,μ}(z) = z^{1/2 + μ} (1 + O(μ⁻¹))` as `μ → ∞` in the closed right half-plane, uniformly
for `‖z‖ ≤ R`. -/
theorem exists_norm_mul_norm_whittakerM_sub_cpow_le (κ : ℂ) (R : ℝ) :
    ∃ C : ℝ, ∀ μ z : ℂ, 0 ≤ μ.re → ‖z‖ ≤ R →
      ‖μ‖ * ‖whittakerM κ μ z - z ^ (1 / 2 + μ)‖ ≤ C * ‖z ^ (1 / 2 + μ)‖ := by
  set K := 2 * ‖κ‖
  refine ⟨Real.exp (R / 2) * ((K + 1) * Real.exp (4 * (1 + K) * R)), fun μ z hμ hz => ?_⟩
  set a := 1 / 2 + μ - κ
  set b := 1 + 2 * μ
  have hK : ‖2 * a - b‖ = K := by
    simp only [a, b, K]
    rw [show 2 * (1 / 2 + μ - κ) - (1 + 2 * μ) = -(2 * κ) by ring, norm_neg, norm_mul,
      Complex.norm_two]
  have hμre : 0 ≤ (2 * μ).re := by simpa [two_mul] using add_nonneg hμ hμ
  have hbre : 1 ≤ b.re := one_le_re_one_add hμre
  have hb : ∀ k : ℕ, ‖b‖ ≤ ‖b + k‖ ∧ (k : ℝ) + 1 ≤ ‖b + k‖ := fun k => by
    have hre : (k : ℝ) + 1 ≤ (b + k).re := by
      rw [add_re, natCast_re, add_comm (k : ℝ)]
      exact add_le_add_left hbre _
    refine ⟨?_, hre.trans (re_le_norm _)⟩
    simpa using TauCeti.norm_le_norm_add_smul_of_inner_nonneg (a := b) (u := (1 : ℂ))
      (by simpa [Complex.inner] using zero_le_one.trans hbre)
      (Nat.cast_nonneg (α := ℝ) k)
  have hμb : ‖μ‖ ≤ ‖b‖ := by
    have h : ‖2 * μ‖ ≤ ‖2 * μ + 1‖ := by
      simpa using TauCeti.norm_le_norm_add_smul_of_inner_nonneg (a := 2 * μ) (u := (1 : ℂ))
        (by simpa [Complex.inner] using hμre) zero_le_one
    rw [norm_mul, Complex.norm_two] at h
    simp only [b, add_comm (1 : ℂ)]
    linarith [norm_nonneg μ]
  have hb0 : ‖b‖ ≠ 0 := (zero_lt_one.trans_le (by simpa using (hb 0).2)).ne'
  have hD := norm_Gamma_mul_regularizedHGFun_sub_exp_le (a := a) hb hz
  rw [hK] at hD
  have hfac : whittakerM κ μ z - z ^ (1 / 2 + μ) =
      z ^ (1 / 2 + μ) * exp (-(z / 2)) * (Gamma b * regularizedHGFun {a} {b} z - exp (z / 2)) := by
    rw [whittakerM_def]
    linear_combination z ^ (1 / 2 + μ) * exp_neg_mul_exp (z / 2)
  have hexp : ‖exp (-(z / 2))‖ ≤ Real.exp (R / 2) := by
    refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
    rw [norm_neg, norm_div, Complex.norm_two]
    gcongr
  have hμD : ‖μ‖ * ‖Gamma b * regularizedHGFun {a} {b} z - exp (z / 2)‖ ≤
      (K + 1) * Real.exp (4 * (1 + K) * R) := by
    calc _ ≤ ‖b‖ * ((K + 1) / ‖b‖ * Real.exp (4 * (1 + K) * R)) := by gcongr
      _ = _ := by field_simp
  calc ‖μ‖ * ‖whittakerM κ μ z - z ^ (1 / 2 + μ)‖ = ‖z ^ (1 / 2 + μ)‖ * ‖exp (-(z / 2))‖ *
        (‖μ‖ * ‖Gamma b * regularizedHGFun {a} {b} z - exp (z / 2)‖) := by
        rw [hfac, norm_mul, norm_mul]
        ring
    _ ≤ ‖z ^ (1 / 2 + μ)‖ * Real.exp (R / 2) * ((K + 1) * Real.exp (4 * (1 + K) * R)) := by
        gcongr
    _ = _ := by ring

end Complex
