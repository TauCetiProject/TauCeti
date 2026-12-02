/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import TauCeti.Analysis.Complex.VerticalStrip.Seminorm
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Complex.TransverseDivisor
import TauCeti.Analysis.SpecialFunctions.Pow.Bounds

/-!
# Dividing by an affine form without losing strip decay

Let `L` be a continuous linear functional on `ι → ℂ` and `c : ℂ`. If an entire function `μ`
vanishes on the affine hyperplane `L z = c`, then `μ z = (L z - c) ν z` for an entire `ν`, and `ν`
is controlled on vertical strips by `μ` on slightly wider strips, with the same exponent:

  `p_{M,r}(ν) ≤ (1 + 2 ‖v‖) ^ |r| p_{M + 2 ‖v‖, r}(μ)`

for every width `M` and every real exponent `r`, where `p_{M,r}` is
`TauCeti.verticalStripSeminorm` and `v` is any **real** vector with `L v = 1`. Dividing by
`L z - c` therefore costs a bounded widening of the strip and a constant, but no polynomial
weight. When `L z = ∑ i, ℓ i * z i` has real coefficients the transverse vector can be taken along
a largest coefficient, and the widening is `2 / ‖ℓ‖`.

This is the division step in the analysis of difference operators on spectral symbols: for an
affine reflection `s` with equation `ℓ_s`, the divided difference `(μ - μ ∘ s) / ℓ_s` is entire,
and it inherits the strip estimates of `μ`. Moderate and rapid symbols are therefore preserved by
division by `ℓ_s`.

## Main results

* `TauCeti.verticalStripSeminorm_le_of_eq_apply_sub_mul`: if `μ = (L - c) ν` with `ν` entire, then
  `p_{M,r}(ν) ≤ (1 + 2 ‖v‖) ^ |r| p_{M + 2 ‖v‖, r}(μ)`.
* `Differentiable.exists_eq_apply_sub_mul_verticalStripSeminorm_le`: an entire `μ` vanishing on
  `L z = c` is `(L z - c) ν z` for an entire `ν` satisfying these estimates.
* `Differentiable.exists_eq_sum_mul_sub_mul_verticalStripSeminorm_le`: the same for a hyperplane
  `∑ i, ℓ i * z i = c` with real coefficients `ℓ ≠ 0`, with widening `2 / ‖ℓ‖`.

## Implementation notes

The estimate is proved pointwise. Fix `z` in the strip and put `u = L z - c`. If `‖u‖ ≥ 1` then
`‖ν z‖ ≤ ‖μ z‖`. Otherwise consider the entire function `w ↦ ν (z + w v)` of one variable on the
disc `‖w + u‖ ≤ 1`, which contains `0`. On its boundary circle `‖L (z + w v) - c‖ = ‖u + w‖ = 1`,
so `‖ν‖ = ‖μ‖` there, and the circle lies within distance `2 ‖v‖` of `z`, inside the wider strip
since `v` is real. The maximum modulus principle bounds `ν z` by `μ` on that circle; the whole disc
is used, not just a single transverse point.

## References

* R. Beuzart-Plessis, Y. Liu, W. Zhang, X. Zhu, *Isolation of cuspidal spectrum, with application
  to the Gan–Gross–Prasad conjecture*, Ann. of Math. (2) **194** (2021), §2.4, Lemmas 2.20 and
  2.21.
-/

public section

open scoped ENNReal

open Metric

namespace TauCeti

variable {ι : Type*} [Fintype ι]

/-- Moving `z` by `w • v`, with `v` real and `‖w‖ ≤ 2`, stays in the strip widened by `2 ‖v‖` and
changes the weight `(1 + ‖z‖) ^ r` by at most the factor `(1 + 2 ‖v‖) ^ |r|`. -/
private theorem re_and_weight_le_of_norm_le (z : ι → ℂ) (v : ι → ℝ) {M : ℝ}
    (hz : ‖fun i ↦ (z i).re‖ ≤ M) (r : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 2) :
    ‖fun i ↦ ((z + w • fun i ↦ (v i : ℂ)) i).re‖ ≤ M + 2 * ‖v‖ ∧
      (1 + ‖z‖) ^ r ≤ (1 + 2 * ‖v‖) ^ |r| * (1 + ‖z + w • fun i ↦ (v i : ℂ)‖) ^ r := by
  have hV : ‖w • fun i ↦ (v i : ℂ)‖ ≤ 2 * ‖v‖ := by
    rw [norm_smul]
    refine mul_le_mul hw ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i ↦ ?_)
      (norm_nonneg _) zero_le_two
    rw [Complex.norm_real]
    exact norm_le_pi_norm v i
  refine ⟨?_, ?_⟩
  · have hre : (fun i ↦ ((z + w • fun i ↦ (v i : ℂ)) i).re) = (fun i ↦ (z i).re) + w.re • v := by
      ext i
      simp
    rw [hre]
    refine (norm_add_le _ _).trans (add_le_add hz ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm w).trans hw) (norm_nonneg v)
  · have h := one_add_norm_add_rpow_le_mul r (-(w • fun i ↦ (v i : ℂ)))
      (z + w • fun i ↦ (v i : ℂ))
    rw [neg_add_cancel_comm_assoc, norm_neg] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (by linarith) (abs_nonneg r)) (by positivity))

/-- The pointwise form of `verticalStripSeminorm_le_of_eq_apply_sub_mul`: a bound `C` for
`‖μ z‖ (1 + ‖z‖) ^ r` on the strip of width `M + 2 ‖v‖` gives the bound `(1 + 2 ‖v‖) ^ |r| C` for
`‖ν z‖ (1 + ‖z‖) ^ r` on the strip of width `M`. -/
private theorem norm_mul_rpow_le_of_eq_apply_sub_mul {L : StrongDual ℂ (ι → ℂ)} {v : ι → ℝ}
    (hv : L (fun i ↦ (v i : ℂ)) = 1) {c : ℂ} {μ ν : (ι → ℂ) → ℂ} (hν : Differentiable ℂ ν)
    (hμν : ∀ z, μ z = (L z - c) * ν z) {M r C : ℝ}
    (hC : ∀ z : ι → ℂ, ‖fun i ↦ (z i).re‖ ≤ M + 2 * ‖v‖ → ‖μ z‖ * (1 + ‖z‖) ^ r ≤ C)
    {z : ι → ℂ} (hz : ‖fun i ↦ (z i).re‖ ≤ M) :
    ‖ν z‖ * (1 + ‖z‖) ^ r ≤ (1 + 2 * ‖v‖) ^ |r| * C := by
  set V : ι → ℂ := fun i ↦ (v i : ℂ)
  set K := (1 + 2 * ‖v‖) ^ |r|
  have hW : 0 < (1 + ‖z‖) ^ r := Real.rpow_pos_of_pos (by positivity) r
  -- Along the transverse line, `μ` is bounded on the wider strip, with the weight taken at `z`.
  have hline (w : ℂ) (hw : ‖w‖ ≤ 2) : ‖μ (z + w • V)‖ * (1 + ‖z‖) ^ r ≤ K * C := by
    obtain ⟨hre, hwt⟩ := re_and_weight_le_of_norm_le z v hz r hw
    calc ‖μ (z + w • V)‖ * (1 + ‖z‖) ^ r
        ≤ ‖μ (z + w • V)‖ * (K * (1 + ‖z + w • V‖) ^ r) :=
          mul_le_mul_of_nonneg_left hwt (norm_nonneg _)
      _ = K * (‖μ (z + w • V)‖ * (1 + ‖z + w • V‖) ^ r) := by ring
      _ ≤ K * C := mul_le_mul_of_nonneg_left (hC _ hre) (by positivity)
  have hL (w : ℂ) : L (z + w • V) - c = (L z - c) + w := by
    rw [map_add, map_smul, hv, smul_eq_mul, mul_one]
    ring
  rcases le_or_gt 1 ‖L z - c‖ with hu | hu
  · -- Far from the hyperplane, `‖ν z‖ ≤ ‖μ z‖`.
    have h0 := hline 0 (by simp)
    rw [zero_smul, add_zero, hμν, norm_mul, mul_assoc] at h0
    exact (le_mul_of_one_le_left (by positivity) hu).trans h0
  · -- Near the hyperplane, apply the maximum modulus principle on the disc `‖w + u‖ ≤ 1`.
    have hmax : ‖ν (z + (0 : ℂ) • V)‖ ≤ K * C / (1 + ‖z‖) ^ r := by
      refine Complex.norm_le_of_forall_mem_frontier_norm_le
        (isBounded_ball (x := -(L z - c)) (r := 1))
        ((hν.comp (by fun_prop : Differentiable ℂ fun w : ℂ ↦ z + w • V)).diffContOnCl)
        (fun w hw ↦ ?_) (subset_closure (by simpa [mem_ball, dist_eq_norm] using hu))
      rw [frontier_ball _ one_ne_zero, mem_sphere_iff_norm, sub_neg_eq_add] at hw
      have hnorm : ‖μ (z + w • V)‖ = ‖ν (z + w • V)‖ := by
        rw [hμν, hL, norm_mul, add_comm, hw, one_mul]
      have h2 : ‖w‖ ≤ 2 := by
        have := norm_sub_le (w + (L z - c)) (L z - c)
        rw [add_sub_cancel_right, hw] at this
        linarith
      rw [Function.comp_apply, le_div_iff₀ hW, ← hnorm]
      exact hline w h2
    rw [zero_smul, add_zero, le_div_iff₀ hW] at hmax
    exact hmax

/-- **Division by an affine form preserves strip estimates.** Let `L` be a continuous linear
functional on `ι → ℂ` and `v` a real vector with `L v = 1`. If `μ z = (L z - c) ν z` with `ν`
entire, then for every width `M` and every real exponent `r`,

  `p_{M,r}(ν) ≤ (1 + 2 ‖v‖) ^ |r| p_{M + 2 ‖v‖, r}(μ)`.

The strip is widened by `2 ‖v‖` and the exponent is unchanged. -/
theorem verticalStripSeminorm_le_of_eq_apply_sub_mul {L : StrongDual ℂ (ι → ℂ)} {v : ι → ℝ}
    (hv : L (fun i ↦ (v i : ℂ)) = 1) {c : ℂ} {μ ν : (ι → ℂ) → ℂ} (hν : Differentiable ℂ ν)
    (hμν : ∀ z, μ z = (L z - c) * ν z) (M r : ℝ) :
    verticalStripSeminorm M r ν ≤
      ENNReal.ofReal ((1 + 2 * ‖v‖) ^ |r|) * verticalStripSeminorm (M + 2 * ‖v‖) r μ := by
  rcases eq_or_ne (verticalStripSeminorm (M + 2 * ‖v‖) r μ) ∞ with h | h
  · rw [h, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (by positivity) _)).ne']
    exact le_top
  · rw [← ENNReal.ofReal_toReal h, ← ENNReal.ofReal_mul (by positivity),
      verticalStripSeminorm_le_ofReal_iff (by positivity)]
    exact fun z hz ↦ norm_mul_rpow_le_of_eq_apply_sub_mul hv hν hμν
      (fun z' hz' ↦ norm_mul_rpow_le_toReal_verticalStripSeminorm h hz') hz

end TauCeti

namespace Differentiable

open TauCeti

variable {ι : Type*} [Fintype ι]

/-- **Division by an affine form with strip estimates.** Let `L` be a continuous linear functional
on `ι → ℂ` and `v` a real vector with `L v = 1`. An entire function `μ` vanishing on the affine
hyperplane `L z = c` is `(L z - c) ν z` for an entire `ν` with

  `p_{M,r}(ν) ≤ (1 + 2 ‖v‖) ^ |r| p_{M + 2 ‖v‖, r}(μ)`

for every width `M` and every real exponent `r`. -/
theorem exists_eq_apply_sub_mul_verticalStripSeminorm_le {μ : (ι → ℂ) → ℂ}
    (hμ : Differentiable ℂ μ) {L : StrongDual ℂ (ι → ℂ)} {v : ι → ℝ}
    (hv : L (fun i ↦ (v i : ℂ)) = 1) {c : ℂ} (hc : ∀ z, L z = c → μ z = 0) :
    ∃ ν : (ι → ℂ) → ℂ, Differentiable ℂ ν ∧ (∀ z, μ z = (L z - c) * ν z) ∧
      ∀ M r : ℝ, verticalStripSeminorm M r ν ≤
        ENNReal.ofReal ((1 + 2 * ‖v‖) ^ |r|) * verticalStripSeminorm (M + 2 * ‖v‖) r μ := by
  obtain ⟨ν, hν, hμν⟩ := hμ.exists_differentiable_eq_apply_sub_mul L hc
  exact ⟨ν, hν, hμν, verticalStripSeminorm_le_of_eq_apply_sub_mul hv hν hμν⟩

/-- **Division by a real affine form with strip estimates.** For real coefficients `ℓ ≠ 0`, an
entire function `μ` vanishing on the hyperplane `∑ i, ℓ i * z i = c` is
`(∑ i, ℓ i * z i - c) ν z` for an entire `ν` with

  `p_{M,r}(ν) ≤ (1 + 2 / ‖ℓ‖) ^ |r| p_{M + 2 / ‖ℓ‖, r}(μ)`

for every width `M` and every real exponent `r`. -/
theorem exists_eq_sum_mul_sub_mul_verticalStripSeminorm_le {μ : (ι → ℂ) → ℂ}
    (hμ : Differentiable ℂ μ) {ℓ : ι → ℝ} (hℓ : ℓ ≠ 0) {c : ℂ}
    (hc : ∀ z, ∑ i, (ℓ i : ℂ) * z i = c → μ z = 0) :
    ∃ ν : (ι → ℂ) → ℂ, Differentiable ℂ ν ∧ (∀ z, μ z = (∑ i, (ℓ i : ℂ) * z i - c) * ν z) ∧
      ∀ M r : ℝ, verticalStripSeminorm M r ν ≤
        ENNReal.ofReal ((1 + 2 / ‖ℓ‖) ^ |r|) * verticalStripSeminorm (M + 2 / ‖ℓ‖) r μ := by
  classical
  -- A coordinate `j` where `|ℓ j| = ‖ℓ‖`; the transverse vector is `(ℓ j)⁻¹ eⱼ`.
  have hne : (Finset.univ : Finset ι).Nonempty := by
    obtain ⟨i, -⟩ := Function.ne_iff.1 hℓ
    exact ⟨i, Finset.mem_univ i⟩
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ hne fun i ↦ ‖ℓ i‖₊
  have hj' : ‖ℓ‖ = |ℓ j| := by
    rw [← Real.norm_eq_abs, ← coe_nnNorm, ← coe_nnNorm, Pi.nnNorm_def, hj]
  have hℓj : ℓ j ≠ 0 := by
    rw [← abs_ne_zero, ← hj']
    exact norm_ne_zero_iff.2 hℓ
  set L : StrongDual ℂ (ι → ℂ) := ∑ i, (ℓ i : ℂ) • ContinuousLinearMap.proj i
  have hLz (z : ι → ℂ) : L z = ∑ i, (ℓ i : ℂ) * z i := by
    simp [L]
  set v : ι → ℝ := Pi.single j (ℓ j)⁻¹
  have hv : L (fun i ↦ (v i : ℂ)) = 1 := by
    rw [hLz, Finset.sum_eq_single j (fun i _ hi ↦ by simp [v, hi]) (by simp)]
    simp [v, hℓj]
  have hnv : 2 * ‖v‖ = 2 / ‖ℓ‖ := by
    rw [Pi.norm_single, hj', norm_inv, Real.norm_eq_abs, div_eq_mul_inv]
  obtain ⟨ν, hν, hμν, hest⟩ :=
    hμ.exists_eq_apply_sub_mul_verticalStripSeminorm_le hv (c := c) fun z hz ↦ hc z (hLz z ▸ hz)
  refine ⟨ν, hν, fun z ↦ hLz z ▸ hμν z, fun M r ↦ ?_⟩
  simpa only [hnv] using hest M r

end Differentiable

/-- The rank-one divided difference: if `f z - f (-z) = z * g z` with `f` and `g` entire, then
`g 0 = 2 f'(0)`. -/
example {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (h : ∀ z, f z - f (-z) = z * g z) : g 0 = 2 * deriv f 0 := by
  have h1 : HasDerivAt (fun z ↦ f z - f (-z)) (2 * deriv f 0) 0 :=
    ((hf 0).hasDerivAt.sub ((hf (-0)).hasDerivAt.comp 0 (hasDerivAt_neg 0))).congr_deriv
      (by rw [neg_zero]; ring)
  have h2 : HasDerivAt (fun z ↦ z * g z) (g 0) 0 :=
    ((hasDerivAt_id' 0).mul (hg 0).hasDerivAt).congr_deriv (by ring)
  rw [funext h] at h1
  exact h2.unique h1
