/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Basic.ENNReal.Operations
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Weighted seminorms on vertical strips

For `μ : (ι → ℂ) → ℂ`, a width `M` and a real exponent `r`, the *vertical strip seminorm*

  `p_{M,r}(μ) = sup_{‖Re z‖ ≤ M} ‖μ z‖ (1 + ‖z‖) ^ r`

is the supremum over the vertical strip `{z | ‖Re z‖ ≤ M}`, where `Re z = (Re zᵢ)ᵢ` and both
norms are sup norms. It takes values in `ℝ≥0∞`, so it is defined for every function: an
arbitrary function, even an entire one, may have an infinite seminorm.

These are the seminorms of the spectral symbols of Beuzart-Plessis, Liu, Zhang and Zhu on the
complexified Cartan dual of a real reductive group, for the trivial real-form involution. An entire
function `μ` is a *moderate* symbol when for every `M` some `p_{M,r}(μ)` is finite, and a *rapid*
symbol when every `p_{M,r}(μ)` is finite. Polynomial difference operators widen the strip by a
bounded amount and shift the exponent, which is why the seminorm is defined for every width and
every real exponent before any finiteness is imposed.

## Main declarations

* `TauCeti.verticalStripSeminorm M r μ`: the extended seminorm `p_{M,r}(μ)`.
* `TauCeti.verticalStripSeminorm_le_iff`, `TauCeti.verticalStripSeminorm_le_ofReal_iff`: a bound
  on `p_{M,r}(μ)` is a pointwise bound on the strip.
* `TauCeti.verticalStripSeminorm_mono`: `p_{M,r}` increases with the width and the exponent.
* `TauCeti.verticalStripSeminorm_add_le`, `TauCeti.verticalStripSeminorm_const_mul`: `p_{M,r}` is an
  extended seminorm.
* `TauCeti.verticalStripSeminorm_mul_le`: `p_{M,r+s}(μν) ≤ p_{M,r}(μ) p_{M,s}(ν)`.
* `TauCeti.verticalStripSeminorm_comp_add_le`: translating by `a` widens the strip by `‖Re a‖` and
  costs the factor `(1 + ‖a‖) ^ |r|`.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.1, Definition 2.3,
  and §2.4.
-/

public section

open scoped ENNReal

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- The **vertical strip seminorm** `p_{M,r}(μ) = sup_{‖Re z‖ ≤ M} ‖μ z‖ (1 + ‖z‖) ^ r` of a
function `μ : (ι → ℂ) → ℂ`, with values in `ℝ≥0∞`. Here `Re z = (Re zᵢ)ᵢ`, both norms are sup
norms, and the exponent `r` is any real number. -/
noncomputable def verticalStripSeminorm (M r : ℝ) (μ : (ι → ℂ) → ℂ) : ℝ≥0∞ :=
  ⨆ (z : ι → ℂ) (_ : ‖fun i ↦ (z i).re‖ ≤ M), ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r)

variable {M M' r r' : ℝ} {μ ν : (ι → ℂ) → ℂ}

theorem verticalStripSeminorm_def (M r : ℝ) (μ : (ι → ℂ) → ℂ) :
    verticalStripSeminorm M r μ =
      ⨆ (z : ι → ℂ) (_ : ‖fun i ↦ (z i).re‖ ≤ M), ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r) := by
  rw [verticalStripSeminorm]

/-- Each point of the strip contributes to the seminorm. -/
theorem ofReal_le_verticalStripSeminorm {z : ι → ℂ} (hz : ‖fun i ↦ (z i).re‖ ≤ M) :
    ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r) ≤ verticalStripSeminorm M r μ :=
  le_iSup₂ (f := fun z (_ : ‖fun i ↦ (z i).re‖ ≤ M) ↦ ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r)) z hz

theorem verticalStripSeminorm_le_iff {C : ℝ≥0∞} :
    verticalStripSeminorm M r μ ≤ C ↔
      ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r) ≤ C :=
  iSup₂_le_iff

/-- For a real bound `C ≥ 0`, `p_{M,r}(μ) ≤ C` means `‖μ z‖ (1 + ‖z‖) ^ r ≤ C` on the strip. -/
theorem verticalStripSeminorm_le_ofReal_iff {C : ℝ} (hC : 0 ≤ C) :
    verticalStripSeminorm M r μ ≤ ENNReal.ofReal C ↔
      ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M → ‖μ z‖ * (1 + ‖z‖) ^ r ≤ C := by
  simp only [verticalStripSeminorm_le_iff, ENNReal.ofReal_le_ofReal_iff hC]

/-- A finite seminorm bounds the weighted function pointwise on the strip. -/
theorem norm_mul_rpow_le_toReal_verticalStripSeminorm (h : verticalStripSeminorm M r μ ≠ ∞)
    {z : ι → ℂ} (hz : ‖fun i ↦ (z i).re‖ ≤ M) :
    ‖μ z‖ * (1 + ‖z‖) ^ r ≤ (verticalStripSeminorm M r μ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal h).1 (ofReal_le_verticalStripSeminorm hz)

/-- The seminorm increases with the width of the strip and with the exponent. -/
theorem verticalStripSeminorm_mono (hM : M ≤ M') (hr : r ≤ r') :
    verticalStripSeminorm M r μ ≤ verticalStripSeminorm M' r' μ :=
  verticalStripSeminorm_le_iff.2 fun z hz ↦ (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_add_of_nonneg_right (norm_nonneg z)) hr) (norm_nonneg _))).trans
    (ofReal_le_verticalStripSeminorm (hz.trans hM))

@[simp]
theorem verticalStripSeminorm_zero (M r : ℝ) :
    verticalStripSeminorm M r (0 : (ι → ℂ) → ℂ) = 0 := by
  simp [verticalStripSeminorm_def]

@[simp]
theorem verticalStripSeminorm_neg (M r : ℝ) (μ : (ι → ℂ) → ℂ) :
    verticalStripSeminorm M r (-μ) = verticalStripSeminorm M r μ := by
  simp [verticalStripSeminorm_def]

theorem verticalStripSeminorm_add_le (M r : ℝ) (μ ν : (ι → ℂ) → ℂ) :
    verticalStripSeminorm M r (μ + ν) ≤ verticalStripSeminorm M r μ + verticalStripSeminorm M r ν :=
  verticalStripSeminorm_le_iff.2 fun z hz ↦ by
    calc ENNReal.ofReal (‖(μ + ν) z‖ * (1 + ‖z‖) ^ r)
        ≤ ENNReal.ofReal (‖μ z‖ * (1 + ‖z‖) ^ r + ‖ν z‖ * (1 + ‖z‖) ^ r) :=
          ENNReal.ofReal_le_ofReal (by rw [← add_mul]; gcongr; exact norm_add_le _ _)
      _ ≤ _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          exact add_le_add (ofReal_le_verticalStripSeminorm hz) (ofReal_le_verticalStripSeminorm hz)

theorem verticalStripSeminorm_const_mul (M r : ℝ) (c : ℂ) (μ : (ι → ℂ) → ℂ) :
    verticalStripSeminorm M r (fun z ↦ c * μ z) = ‖c‖ₑ * verticalStripSeminorm M r μ := by
  simp only [verticalStripSeminorm_def, ENNReal.mul_iSup, norm_mul, mul_assoc]
  refine iSup_congr fun z ↦ iSup_congr fun _ ↦ ?_
  rw [ENNReal.ofReal_mul (norm_nonneg c), ofReal_norm]

/-- **Submultiplicativity.** `p_{M,r+s}(μν) ≤ p_{M,r}(μ) p_{M,s}(ν)`. -/
theorem verticalStripSeminorm_mul_le (M r s : ℝ) (μ ν : (ι → ℂ) → ℂ) :
    verticalStripSeminorm M (r + s) (μ * ν) ≤
      verticalStripSeminorm M r μ * verticalStripSeminorm M s ν :=
  verticalStripSeminorm_le_iff.2 fun z hz ↦ by
    have h : ‖(μ * ν) z‖ * (1 + ‖z‖) ^ (r + s) =
        (‖μ z‖ * (1 + ‖z‖) ^ r) * (‖ν z‖ * (1 + ‖z‖) ^ s) := by
      rw [Pi.mul_apply, norm_mul, Real.rpow_add (by positivity)]
      ring
    rw [h, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul' (ofReal_le_verticalStripSeminorm hz) (ofReal_le_verticalStripSeminorm hz)

/-- **Translation.** Translating by `a` widens the strip by `‖Re a‖` and costs the factor
`(1 + ‖a‖) ^ |r|`: `p_{M,r}(μ(· + a)) ≤ (1 + ‖a‖) ^ |r| p_{M + ‖Re a‖, r}(μ)`. A purely imaginary
`a` does not widen the strip. -/
theorem verticalStripSeminorm_comp_add_le (M r : ℝ) (μ : (ι → ℂ) → ℂ) (a : ι → ℂ) :
    verticalStripSeminorm M r (fun z ↦ μ (z + a)) ≤
      ENNReal.ofReal ((1 + ‖a‖) ^ |r|) *
        verticalStripSeminorm (M + ‖fun i ↦ (a i).re‖) r μ :=
  verticalStripSeminorm_le_iff.2 fun z hz ↦ by
    have hre : ‖fun i ↦ ((z + a) i).re‖ ≤ M + ‖fun i ↦ (a i).re‖ := by
      have h := norm_add_le (fun i ↦ (z i).re) (fun i ↦ (a i).re)
      simp only [Pi.add_apply, Complex.add_re]
      exact h.trans (by gcongr)
    -- Peetre's inequality moves the weight from `z` to `z + a`.
    have hw : (1 + ‖z‖) ^ r ≤ (1 + ‖a‖) ^ |r| * (1 + ‖z + a‖) ^ r := by
      simpa [norm_neg] using one_add_norm_add_rpow_le_mul r (-a) (z + a)
    calc ENNReal.ofReal (‖μ (z + a)‖ * (1 + ‖z‖) ^ r)
        ≤ ENNReal.ofReal ((1 + ‖a‖) ^ |r| * (‖μ (z + a)‖ * (1 + ‖z + a‖) ^ r)) :=
          ENNReal.ofReal_le_ofReal (by
            rw [mul_left_comm]
            exact mul_le_mul_of_nonneg_left hw (norm_nonneg _))
      _ ≤ _ := by
          rw [ENNReal.ofReal_mul (by positivity)]
          gcongr
          exact ofReal_le_verticalStripSeminorm hre

end TauCeti
