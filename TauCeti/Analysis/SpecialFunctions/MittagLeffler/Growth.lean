/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.MittagLeffler.Basic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.Analytic.OfScalars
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
* `TauCeti.iteratedDeriv_mittagLeffler_zero`: the derivatives at `0`,
  `E_{α,β}^(k)(0) = k! / Γ(α k + β)`.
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
      rw [Real.rpow_mul_natCast hy, ← mul_pow, Real.mul_rpow (by positivity) (by positivity),
        Real.rpow_inv_rpow (norm_nonneg z) hα.ne', mul_comm ((1 + ε) ^ α), mul_assoc,
        mul_inv_cancel₀ (by positivity), mul_one]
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
    set D : ℝ := Real.Gamma (α + 1) / (ε / 2) ^ α
    refine ⟨‖(Complex.Gamma β)⁻¹‖ + D * C, fun z ↦ ?_⟩
    set R : ℝ := ‖z‖ ^ α⁻¹
    have hR : 0 ≤ R := by positivity
    -- the factor `z` is absorbed by `exp (ε R / 2)`
    have hz : ‖z‖ ≤ D * Real.exp (ε / 2 * R) := by
      have h := Real.rpow_mul_exp_neg_le_Gamma_add_one (by positivity : 0 ≤ ε / 2 * R) hα.le
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _),
        Real.mul_rpow (by positivity) hR, Real.rpow_inv_rpow (norm_nonneg z) hα.ne'] at h
      rw [div_mul_eq_mul_div, le_div_iff₀' (by positivity)]
      exact h
    have hexp : 1 ≤ Real.exp ((1 + ε) * R) := Real.one_le_exp (by positivity)
    rw [mittagLeffler_eq_inv_Gamma_add_mul hα]
    calc ‖(Complex.Gamma β)⁻¹ + z * mittagLeffler α (α + β) z‖
        ≤ ‖(Complex.Gamma β)⁻¹‖ + ‖z‖ * ‖mittagLeffler α (α + β) z‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul])
      _ ≤ ‖(Complex.Gamma β)⁻¹‖ * Real.exp ((1 + ε) * R) +
          D * Real.exp (ε / 2 * R) * (C * Real.exp ((1 + ε / 2) * R)) :=
          add_le_add (le_mul_of_one_le_right (norm_nonneg _) hexp)
            (mul_le_mul hz (hC z) (norm_nonneg _) (by positivity))
      _ = (‖(Complex.Gamma β)⁻¹‖ + D * C) * Real.exp ((1 + ε) * R) := by
          rw [show (1 + ε) * R = ε / 2 * R + (1 + ε / 2) * R by ring, Real.exp_add]
          ring

/-- For `α ≥ 0` the derivatives of the Mittag-Leffler function at `0` are
`E_{α,β}^(k)(0) = k! / Γ(α k + β)`. -/
theorem iteratedDeriv_mittagLeffler_zero {α : ℝ} (hα : 0 ≤ α) (β : ℂ) (k : ℕ) :
    iteratedDeriv k (mittagLeffler α β) 0 = k ! / Complex.Gamma (α * k + β) := by
  have hsum : ∀ z ∈ Metric.eball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (Complex.Gamma (α * k + β))⁻¹ * z ^ k) (mittagLeffler α β z) := by
    intro z hz
    have hs : Summable fun k : ℕ ↦ z ^ k / Complex.Gamma (α * k + β) := by
      rcases hα.eq_or_lt with rfl | hα
      · have hz : ‖z‖ < 1 := by simpa [← ofReal_norm] using hz
        simpa using (summable_geometric_of_norm_lt_one hz).div_const (Complex.Gamma β)
      · exact (hasSum_mittagLeffler hα β z).summable
    exact (mittagLeffler_def α β z ▸ hs.hasSum).congr_fun fun k ↦ by rw [div_eq_mul_inv, mul_comm]
  have h := hasFPowerSeriesOnBall_of_hasSum_mul_pow one_pos hsum
  rw [iteratedDeriv_eq_iteratedFDeriv, ← h.factorial_smul]
  simp [div_eq_mul_inv]

/-- The Stirling-type upper bound for `Γ(x + 1)` when `x ≤ e^δ R`, in terms of the power `R^x`. -/
private theorem Gamma_add_one_le_of_le_exp_mul {δ x R : ℝ} (hδ : 0 < δ) (hx : 0 ≤ x)
    (hxR : x ≤ Real.exp δ * R) :
    Real.Gamma (x + 1) ≤
      Real.exp δ / (Real.exp δ - 1) * (Real.exp (-(1 - 2 * δ) * x) * R ^ x) := by
  have hδ1 : 1 < Real.exp δ := Real.one_lt_exp_iff.2 hδ
  have hR : 0 ≤ R := nonneg_of_mul_nonneg_right (hx.trans hxR) (Real.exp_pos δ)
  have : 0 ≤ Real.exp δ / (Real.exp δ - 1) := div_nonneg (by linarith) (by linarith)
  calc Real.Gamma (x + 1)
      ≤ Real.exp δ / (Real.exp δ - 1) * ((Real.exp δ * x) ^ x * Real.exp (-x)) :=
        Real.Gamma_add_one_le_mul_rpow_mul_exp_neg hδ1 hx
    _ ≤ Real.exp δ / (Real.exp δ - 1) *
        ((Real.exp δ * (Real.exp δ * R)) ^ x * Real.exp (-x)) := by gcongr
    _ = _ := by
        rw [← mul_assoc (Real.exp δ), ← Real.exp_add, Real.mul_rpow (Real.exp_pos _).le hR,
          ← Real.exp_mul, show -(1 - 2 * δ) * x = (δ + δ) * x + -x by ring, Real.exp_add]
        ring

/-- For large `R` the term of index `k = ⌊R / α⌋₊` of the series `∑ R^(α k) / Γ(α k + b)` exceeds
`exp ((1 - ε) R)`. -/
private theorem eventually_exists_exp_lt_rpow_div_Gamma {α : ℝ} (hα : 0 < α) (b : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∀ᶠ R in atTop, ∃ k : ℕ, 0 < α * k + b ∧
      Real.exp ((1 - ε) * R) < R ^ (α * k) / Real.Gamma (α * k + b) := by
  set a : ℝ := Real.exp (ε / 4)
  have ha1 : 1 < a := Real.one_lt_exp_iff.2 (by linarith)
  set K : ℝ := a / (a - 1)
  have : 0 < K := div_pos (by linarith) (by linarith)
  set D : ℝ := |1 - ε / 2| * (α + |b - 1|)
  have hlim : Tendsto (fun R : ℝ ↦ K * Real.exp D * (R ^ (b - 1) * Real.exp (-(ε / 2) * R))) atTop
      (𝓝 0) := by
    simpa using (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (b - 1) (ε / 2)
      (half_pos hε)).const_mul (K * Real.exp D)
  filter_upwards [hlim.eventually_lt_const one_pos, eventually_ge_atTop (|b - 1| / (a - 1)),
    eventually_ge_atTop (α + |b - 1| + 1)] with R h1 h2 h3
  have hR : 0 < R := by linarith [abs_nonneg (b - 1)]
  refine ⟨⌊R / α⌋₊, ?_⟩
  set s : ℝ := α * (⌊R / α⌋₊ : ℝ)
  have hsR : s ≤ R := by
    have := Nat.floor_le (div_nonneg hR.le hα.le)
    rwa [le_div_iff₀' hα] at this
  have hRs : R < s + α := by
    have := Nat.lt_floor_add_one (R / α)
    rwa [div_lt_iff₀' hα, mul_add_one] at this
  obtain ⟨hb1, hb2⟩ := abs_le.1 (le_refl |b - 1|)
  have hx : 0 ≤ s + (b - 1) := by linarith
  refine ⟨by linarith, ?_⟩
  have hΓ : Real.Gamma (s + b) ≤
      K * Real.exp D * (R ^ (b - 1) * Real.exp (-(1 - ε / 2) * R)) * R ^ s := by
    have hxR : s + (b - 1) ≤ a * R := by
      linarith [(div_le_iff₀ (sub_pos.2 ha1)).1 h2]
    have hD : -(1 - ε / 2) * (s + (b - 1)) ≤ D + -(1 - ε / 2) * R := by
      have h := (le_abs_self ((1 - ε / 2) * (R - (s + (b - 1))))).trans_eq (abs_mul _ _)
      have hd : |R - (s + (b - 1))| ≤ α + |b - 1| := abs_le.2 ⟨by linarith, by linarith⟩
      linarith [mul_le_mul_of_nonneg_left hd (abs_nonneg (1 - ε / 2))]
    calc Real.Gamma (s + b) = Real.Gamma (s + (b - 1) + 1) := by ring_nf
      _ ≤ K * (Real.exp (-(1 - ε / 2) * (s + (b - 1))) * R ^ (s + (b - 1))) := by
        have h := Gamma_add_one_le_of_le_exp_mul (by positivity : 0 < ε / 4) hx hxR
        rwa [show 2 * (ε / 4) = ε / 2 by ring] at h
      _ ≤ K * (Real.exp (D + -(1 - ε / 2) * R) * R ^ (s + (b - 1))) := by gcongr
      _ = _ := by rw [Real.exp_add, Real.rpow_add hR]; ring
  rw [lt_div_iff₀ (Real.Gamma_pos_of_pos (by linarith))]
  calc Real.exp ((1 - ε) * R) * Real.Gamma (s + b)
      ≤ Real.exp ((1 - ε) * R) *
        (K * Real.exp D * (R ^ (b - 1) * Real.exp (-(1 - ε / 2) * R)) * R ^ s) := by gcongr
    _ = K * Real.exp D * (R ^ (b - 1) * Real.exp (-(ε / 2) * R)) * R ^ s := by
      rw [show -(ε / 2) * R = (1 - ε) * R + -(1 - ε / 2) * R by ring, Real.exp_add]
      ring
    _ < R ^ s := mul_lt_of_lt_one_left (by positivity) h1

/-- **Lower bound for the growth of the Mittag-Leffler function**: for `α > 0`, every complex `β`
and every `ε > 0`, every circle `‖z‖ = r` of large radius contains a point `z` with
`‖E_{α,β}(z)‖ ≥ exp((1 - ε) r^(1/α))`. Thus `E_{α,β}` has order at least `1/α`, and type at least
`1` for this order. -/
theorem exists_norm_mittagLeffler_ge {α : ℝ} (hα : 0 < α) (β : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in atTop, ∃ z : ℂ, ‖z‖ = r ∧
      Real.exp ((1 - ε) * r ^ α⁻¹) ≤ ‖mittagLeffler α β z‖ := by
  filter_upwards [(tendsto_rpow_atTop (inv_pos.2 hα)).eventually
    (eventually_exists_exp_lt_rpow_div_Gamma hα β.re hε), eventually_gt_atTop 0] with r hr hr0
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
