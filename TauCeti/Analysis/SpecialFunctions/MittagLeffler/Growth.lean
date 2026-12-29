/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.MittagLeffler.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import TauCeti.Analysis.SpecialFunctions.Exp.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Growth
import TauCeti.Analysis.SpecialFunctions.Gamma.HalfPlane
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic

/-!
# Order and type of the Mittag-Leffler function

For real `α > 0` and complex `β` the entire function `E_{α,β}(z) = ∑ z^k / Γ(α k + β)`
(`TauCeti.mittagLeffler`) has order `1/α` and type `1`. This is stated as two bounds with an
arbitrary `ε > 0`: `‖E_{α,β}(z)‖ ≤ C exp((1 + ε) ‖z‖^(1/α))` for all `z`, and
`‖E_{α,β}(z)‖ ≥ exp((1 - ε) r^(1/α))` at some `z` on every circle `‖z‖ = r` of large radius. The
factors `1 ± ε` cannot be omitted for all `β`, as `E_{1,0}(z) = z e^z` and
`z E_{1,2}(z) = e^z - 1` show.

## Main results

* `TauCeti.norm_mittagLeffler_le`: the upper bound.
* `TauCeti.exists_norm_mittagLeffler_ge`: the lower bound.

## References

* R. Gorenflo, A. A. Kilbas, F. Mainardi and S. V. Rogosin, *Mittag-Leffler Functions, Related
  Topics and Applications*, Springer Monographs in Mathematics, Springer, Berlin, 2014,
  Proposition 3.1, p. 19, for `β = 1`, and §4.1, p. 56.
* A. M. Mathai and H. J. Haubold, *Special Functions for Applied Scientists*, Springer, New York,
  2008, §2.0, p. 79.
-/

public section

open Complex Filter
open scoped Nat Topology

namespace TauCeti

/-- The upper bound with an explicit constant for `Re β > 1`, where the coefficients are at most a
constant times `1 / Γ(α k + 1)`. -/
private theorem norm_mittagLeffler_le_of_one_lt_re {α : ℝ} (hα : 0 < α) {β : ℂ} (hβ : 1 < β.re)
    {ε : ℝ} (hε : 0 < ε) (z : ℂ) :
    ‖mittagLeffler α β z‖ ≤ ((β - 1).re * ‖Complex.Gamma (β - 1)‖)⁻¹ *
      (1 - ((1 + ε) ^ α)⁻¹)⁻¹ * Real.exp ((1 + ε) * ‖z‖ ^ α⁻¹) := by
  set K : ℝ := ((β - 1).re * ‖Complex.Gamma (β - 1)‖)⁻¹
  set q : ℝ := ((1 + ε) ^ α)⁻¹
  have hβ' : 0 < (β - 1).re := by simpa using hβ
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) hα)
  set y : ℝ := (1 + ε) * ‖z‖ ^ α⁻¹
  have hy : 0 ≤ y := by positivity
  have hyα : y ^ α = (1 + ε) ^ α * ‖z‖ := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_inv_rpow (norm_nonneg z) hα.ne']
  have hq : (1 + ε) ^ α * q = 1 := mul_inv_cancel₀ (by positivity)
  have hterm (k : ℕ) : ‖z ^ k / Complex.Gamma (α * k + β)‖ ≤ K * Real.exp y * q ^ k := by
    have hs : 0 ≤ α * k := by positivity
    have : 0 < Real.Gamma (α * k + 1) := Real.Gamma_pos_of_pos (by positivity)
    have h1 : ‖(Complex.Gamma (α * k + β))⁻¹‖ ≤ K * (Real.Gamma (α * k + 1))⁻¹ := by
      have h := norm_inv_Gamma_ofReal_add_le (x := α * k + 1) (by linarith) hβ'
      rwa [show ((α * k + 1 : ℝ) : ℂ) + (β - 1) = α * k + β by push_cast; ring] at h
    have h2 : y ^ (α * k) ≤ Real.exp y * Real.Gamma (α * k + 1) := by
      rw [← div_le_iff₀' (Real.exp_pos y), div_eq_mul_inv, ← Real.exp_neg]
      exact Real.rpow_mul_exp_neg_le_Gamma_add_one hy hs
    have h3 : ‖z‖ ^ k = y ^ (α * k) * q ^ k := by
      rw [Real.rpow_mul_natCast hy, hyα, ← mul_pow, mul_right_comm, hq, one_mul]
    rw [div_eq_mul_inv, norm_mul, norm_pow, h3]
    calc y ^ (α * k) * q ^ k * ‖(Complex.Gamma (α * k + β))⁻¹‖
        ≤ Real.exp y * Real.Gamma (α * k + 1) * q ^ k * (K * (Real.Gamma (α * k + 1))⁻¹) := by
          gcongr
      _ = K * Real.exp y * q ^ k := by field_simp
  calc ‖mittagLeffler α β z‖ ≤ K * Real.exp y * (1 - q)⁻¹ :=
        ((hasSum_mittagLeffler hα β z).norm_le_of_bounded
          ((hasSum_geometric_of_lt_one hq0 hq1).mul_left _) hterm)
    _ = K * (1 - q)⁻¹ * Real.exp y := by ring

/-- **Upper bound for the growth of the Mittag-Leffler function**: for `α > 0`, every complex `β`
and every `ε > 0` there is a constant `C` with `‖E_{α,β}(z)‖ ≤ C exp((1 + ε) ‖z‖^(1/α))` for all
`z`. Thus `E_{α,β}` has order at most `1/α`, and type at most `1` for this order. -/
theorem norm_mittagLeffler_le {α : ℝ} (hα : 0 < α) (β : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ z : ℂ, ‖mittagLeffler α β z‖ ≤ C * Real.exp ((1 + ε) * ‖z‖ ^ α⁻¹) := by
  -- the recurrence `E_{α,β}(z) = 1 / Γ(β) + z E_{α,α+β}(z)` reduces to `Re β > 1`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 < β.re + n * α := by
    obtain ⟨n, hn⟩ := exists_nat_gt ((1 - β.re) / α)
    exact ⟨n, by linarith [(div_lt_iff₀ hα).1 hn]⟩
  induction n generalizing β ε with
  | zero => exact ⟨_, norm_mittagLeffler_le_of_one_lt_re hα (by simpa using hn) hε⟩
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih (α + β) (half_pos hε) (by
      rw [add_re, ofReal_re]
      push_cast at hn
      linarith)
    obtain ⟨D, hD, hbound⟩ := exists_rpow_mul_exp_neg_mul_le hα.le (half_pos hε)
    refine ⟨‖(Complex.Gamma β)⁻¹‖ + D * C, fun z ↦ ?_⟩
    set R : ℝ := ‖z‖ ^ α⁻¹
    have hR : 0 ≤ R := by positivity
    -- the factor `z` is absorbed by `exp (ε R / 2)`
    have hz : ‖z‖ ≤ D * Real.exp (ε / 2 * R) := by
      have h := hbound R hR
      rwa [Real.rpow_inv_rpow (norm_nonneg z) hα.ne', Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)] at h
    have hexp : 1 ≤ Real.exp ((1 + ε) * R) := Real.one_le_exp (by positivity)
    rw [mittagLeffler_eq_inv_Gamma_add_mul hα]
    calc ‖(Complex.Gamma β)⁻¹ + z * mittagLeffler α (α + β) z‖
        ≤ ‖(Complex.Gamma β)⁻¹‖ + ‖z‖ * ‖mittagLeffler α (α + β) z‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ ‖(Complex.Gamma β)⁻¹‖ * Real.exp ((1 + ε) * R) +
          D * Real.exp (ε / 2 * R) * (C * Real.exp ((1 + ε / 2) * R)) :=
          add_le_add (le_mul_of_one_le_right (norm_nonneg _) hexp)
            (mul_le_mul hz (hC z) (norm_nonneg _) (mul_nonneg hD (Real.exp_pos _).le))
      _ = (‖(Complex.Gamma β)⁻¹‖ + D * C) * Real.exp ((1 + ε) * R) := by
          rw [show (1 + ε) * R = ε / 2 * R + (1 + ε / 2) * R by ring, Real.exp_add]
          ring

/-- **Lower bound for the growth of the Mittag-Leffler function**: for `α > 0`, every complex `β`
and every `ε > 0`, every circle `‖z‖ = r` of large radius contains a point `z` with
`‖E_{α,β}(z)‖ ≥ exp((1 - ε) r^(1/α))`. Thus `E_{α,β}` has order at least `1/α`, and type at least
`1` for this order. -/
theorem exists_norm_mittagLeffler_ge {α : ℝ} (hα : 0 < α) (β : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∃ z : ℂ, ‖z‖ = r ∧
      Real.exp ((1 - ε) * r ^ α⁻¹) ≤ ‖mittagLeffler α β z‖ := by
  filter_upwards [(tendsto_rpow_atTop (inv_pos.2 hα)).eventually
    (Real.eventually_exists_exp_lt_rpow_div_Gamma hα β.re hε), eventually_gt_atTop 0] with r hr hr0
  obtain ⟨k, hk0, hk⟩ := hr
  by_contra! hlt
  set M : ℝ := Real.exp ((1 - ε) * r ^ α⁻¹)
  -- Cauchy's estimate for the `k`-th derivative at `0` contradicts the size of the `k`-th term
  have hcauchy := norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr0
    (differentiable_mittagLeffler hα β).diffContOnCl
    fun z hz ↦ (hlt z (mem_sphere_zero_iff_norm.1 hz)).le
  have hre : (α * k + β : ℂ).re = α * k + β.re := by simp
  have hΓ0 : 0 < ‖Complex.Gamma (α * k + β)‖ :=
    norm_pos_iff.2 (Complex.Gamma_ne_zero_of_re_pos (by rwa [hre]))
  have hΓ : ‖Complex.Gamma (α * k + β)‖ ≤ Real.Gamma (α * k + β.re) := by
    rw [← hre]
    exact norm_Gamma_le_Gamma_re (by rwa [hre])
  rw [iteratedDeriv_mittagLeffler_zero hα.le, norm_div, Complex.norm_natCast,
    div_le_div_iff₀ hΓ0 (by positivity), mul_assoc, mul_le_mul_iff_right₀ (by positivity)]
    at hcauchy
  rw [Real.rpow_mul_natCast (by positivity), Real.rpow_inv_rpow hr0.le hα.ne',
    lt_div_iff₀ (Real.Gamma_pos_of_pos hk0)] at hk
  exact absurd hcauchy (not_le.2 ((mul_le_mul_of_nonneg_left hΓ (Real.exp_pos _).le).trans_lt hk))

end TauCeti
