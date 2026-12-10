/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Growth of homogeneous polynomials on dilated polydiscs

Let `P : MvPolynomial ι 𝕜` be homogeneous of degree `d` over an `RCLike` field `𝕜`. By
homogeneity, a bound `‖eval w P‖ ≤ B` on the polydisc `∀ i, ‖w i‖ ≤ ρ` scales to the bound
`B * t ^ d` on the dilated polydisc `∀ i, ‖z i‖ ≤ t * ρ`. Bounding each coordinate by the
`ℓ²`-norm gives the corollaries below. Since `σ (eval z P) = eval (σ ∘ z) (P.map σ)` for a ring
automorphism `σ` of `𝕜`, the bounds transfer to conjugates.

## Main results

* `MvPolynomial.IsHomogeneous.norm_eval_le_mul_pow`: polydisc scaling.
* `MvPolynomial.IsHomogeneous.norm_eval_le_mul_div_pow`: if `∑ i, ‖z i‖ ^ 2 ≤ r ^ 2`, then
  `‖eval z P‖ ≤ B * (r / ρ) ^ d`.
* `MvPolynomial.IsHomogeneous.norm_eval_le_mul_exp`: Gaussian growth,
  `‖eval z P‖ ≤ B * exp (d * (∑ i, ‖z i‖ ^ 2) / (2 * ρ ^ 2))`.
* `MvPolynomial.IsHomogeneous.norm_ringEquiv_eval_le_mul_exp`: the same bound for
  `σ (eval z P)`.

## Provenance

Adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
`New.norm_map_eval_le_of_isHomogeneous` and `New.hasConjugateGrowth_of_isHomogeneous` in
`src/New/UpperBound/Kernels/DefiniteKernelSize.lean`.

Ports the approach of @weiwensangsang,
[Tau Ceti PR #47860](https://github.com/TauCetiProject/TauCeti/pull/47860) (and the earlier
[#47752](https://github.com/TauCetiProject/TauCeti/pull/47752)).
-/

public section

open Real

namespace MvPolynomial.IsHomogeneous

variable {ι 𝕜 : Type*} [RCLike 𝕜] {P : MvPolynomial ι 𝕜} {d : ℕ} {ρ B : ℝ}

/-- Polydisc scaling: if `‖eval w P‖ ≤ B` whenever every `‖w i‖ ≤ ρ`, then
`‖eval z P‖ ≤ B * t ^ d` whenever every `‖z i‖ ≤ t * ρ`. -/
theorem norm_eval_le_mul_pow (hP : P.IsHomogeneous d)
    (hB : ∀ w : ι → 𝕜, (∀ i, ‖w i‖ ≤ ρ) → ‖eval w P‖ ≤ B) {t : ℝ} (ht : 0 < t) {z : ι → 𝕜}
    (hz : ∀ i, ‖z i‖ ≤ t * ρ) : ‖eval z P‖ ≤ B * t ^ d := by
  have h := hB (((t⁻¹ : ℝ) : 𝕜) • z) fun i ↦ by
    simpa [norm_smul, abs_of_pos ht, inv_mul_le_iff₀ ht] using hz i
  rw [hP.eval_smul] at h
  -- `h` now bounds `‖(t⁻¹) ^ d * eval z P‖`, that is `‖eval z P‖ / t ^ d`.
  have h' : ‖eval z P‖ / t ^ d ≤ B := by
    simpa [abs_of_pos ht, div_eq_inv_mul] using h
  exact (div_le_iff₀ (pow_pos ht d)).1 h'

/-- If `‖eval w P‖ ≤ B` on the polydisc of radius `ρ > 0` and `∑ i, ‖z i‖ ^ 2 ≤ r ^ 2` with
`0 ≤ r`, then `‖eval z P‖ ≤ B * (r / ρ) ^ d`. -/
theorem norm_eval_le_mul_div_pow [Fintype ι] (hP : P.IsHomogeneous d) (hρ : 0 < ρ)
    (hB : ∀ w : ι → 𝕜, (∀ i, ‖w i‖ ≤ ρ) → ‖eval w P‖ ≤ B) {r : ℝ} (hr : 0 ≤ r) {z : ι → 𝕜}
    (hz : ∑ i, ‖z i‖ ^ 2 ≤ r ^ 2) : ‖eval z P‖ ≤ B * (r / ρ) ^ d := by
  have hle (i : ι) : ‖z i‖ ≤ r := (abs_le_of_sq_le_sq'
    ((Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖z j‖) (Finset.mem_univ i)).trans hz) hr).2
  rcases hr.lt_or_eq with hr | rfl
  · refine hP.norm_eval_le_mul_pow hB (div_pos hr hρ) fun i ↦ ?_
    rw [div_mul_cancel₀ _ hρ.ne']
    exact hle i
  have hz0 : z = 0 := _root_.funext fun i ↦ norm_le_zero_iff.1 (hle i)
  subst hz0
  have h := hB 0 fun i ↦ by simp [hρ.le]
  -- At `z = 0` the bound is `h` itself when `d = 0`; otherwise `eval 0 P = 0` by homogeneity.
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simpa using h
  · have h0 : eval 0 P = 0 := by
      simpa [zero_pow hd.ne'] using hP.eval_smul (0 : 𝕜) (0 : ι → 𝕜)
    simp only [h0, norm_zero, zero_div, zero_pow hd.ne', mul_zero, le_refl]

/-- Gaussian growth: if `‖eval w P‖ ≤ B` on the polydisc of radius `ρ > 0`, then
`‖eval z P‖ ≤ B * exp (d * (∑ i, ‖z i‖ ^ 2) / (2 * ρ ^ 2))` for every `z`. -/
theorem norm_eval_le_mul_exp [Fintype ι] (hP : P.IsHomogeneous d) (hρ : 0 < ρ)
    (hB : ∀ w : ι → 𝕜, (∀ i, ‖w i‖ ≤ ρ) → ‖eval w P‖ ≤ B) (z : ι → 𝕜) :
    ‖eval z P‖ ≤ B * exp (d * (∑ i, ‖z i‖ ^ 2) / (2 * ρ ^ 2)) := by
  set s := ∑ i, ‖z i‖ ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 fun i ↦ by simp [hρ.le])
  refine (hP.norm_eval_le_mul_div_pow hρ hB (sqrt_nonneg s) (sq_sqrt hs).ge).trans
    (mul_le_mul_of_nonneg_left ?_ hB0)
  have hx : 0 ≤ √s / ρ := by positivity
  have hx2 : (√s / ρ) ^ 2 = s / ρ ^ 2 := by rw [div_pow, sq_sqrt hs]
  have hxe : √s / ρ ≤ exp ((√s / ρ) ^ 2 / 2) := by
    nlinarith [add_one_le_exp ((√s / ρ) ^ 2 / 2), sq_nonneg (√s / ρ - 1)]
  calc (√s / ρ) ^ d ≤ exp ((√s / ρ) ^ 2 / 2) ^ d := pow_le_pow_left₀ hx hxe d
    _ = exp (d * s / (2 * ρ ^ 2)) := by
      rw [← exp_natCast_mul, hx2]
      congr 1
      ring

/-- Conjugate growth: `norm_eval_le_mul_exp` with every value and coordinate taken through a
ring automorphism `σ` of `𝕜`. -/
theorem norm_ringEquiv_eval_le_mul_exp [Fintype ι] (hP : P.IsHomogeneous d) (σ : 𝕜 ≃+* 𝕜)
    (hρ : 0 < ρ) (hB : ∀ w : ι → 𝕜, (∀ i, ‖σ (w i)‖ ≤ ρ) → ‖σ (eval w P)‖ ≤ B) (z : ι → 𝕜) :
    ‖σ (eval z P)‖ ≤ B * exp (d * (∑ i, ‖σ (z i)‖ ^ 2) / (2 * ρ ^ 2)) := by
  have hmap (w : ι → 𝕜) : σ (eval w P) = eval (σ ∘ w) (P.map (σ : 𝕜 →+* 𝕜)) :=
    map_eval (σ : 𝕜 →+* 𝕜) w P
  rw [hmap]
  refine (hP.map _).norm_eval_le_mul_exp hρ (fun w hw ↦ ?_) (σ ∘ z)
  have h := hB (σ.symm ∘ w) fun i ↦ by simpa using hw i
  rw [hmap] at h
  simpa [Function.comp_def] using h

end MvPolynomial.IsHomogeneous
