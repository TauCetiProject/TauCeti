/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Matern
import Mathlib.Analysis.PSeries

/-!
# Decay of the Matérn correlation

The Matérn correlation `φ_{ν,θ}(t)` decays faster than every power of `|t|`, because `K_ν(x)` is
bounded by a multiple of `e^{-x}` for `x ≥ 1`. Hence its values on an arithmetic progression with
nonzero step are summable. Both statements hold for all real `ν` and `θ`.

## Main results

* `TauCeti.isBigO_maternCorrelation_atTop`, `TauCeti.isBigO_maternCorrelation_cocompact`:
  `φ_{ν,θ}(t) = O(|t|^s)` as `t → ∞`, and as `|t| → ∞`, for every real `s`.
* `TauCeti.summable_maternCorrelation_add_intCast_mul`: `∑_{k ∈ ℤ} φ_{ν,θ}(t + k p)` converges for
  `p ≠ 0`.
-/

public section

open Asymptotics Filter
open Complex (positiveAxisBesselK)

namespace TauCeti

/-- The Matérn correlation is `O(t^s)` as `t → ∞`, for every real `s`. -/
theorem isBigO_maternCorrelation_atTop (ν θ s : ℝ) :
    maternCorrelation ν θ =O[atTop] fun t ↦ t ^ s := by
  rcases le_or_gt θ 0 with hθ | hθ
  · refine (isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [eventually_ne_atTop 0] with t ht
    rw [maternCorrelation_of_nonpos ν hθ ht]
  -- `x ^ ν * K_ν(x)` is `O(x ^ ν * x ^ (-1/2) * e^{-x})`
  have hK : (fun x : ℝ ↦ (positiveAxisBesselK ν x).re) =O[atTop]
      fun x ↦ x ^ (-(1 / 2) : ℝ) * Real.exp (-1 * x) := by
    refine .of_bound (√(Real.pi / 2) * Real.exp (ν ^ 2 / 2)) ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [neg_one_mul, Real.norm_of_nonneg (r := x ^ (-(1 / 2) : ℝ) * Real.exp (-x)) (by positivity),
      ← mul_assoc]
    exact (Complex.abs_re_le_norm _).trans
      (by simpa using Complex.norm_positiveAxisBesselK_le_rpow_mul_exp ν hx)
  have hdecay : (fun x : ℝ ↦ x ^ ν * (positiveAxisBesselK ν x).re) =O[atTop] fun x ↦ x ^ s := by
    refine ((isBigO_refl (fun x : ℝ ↦ x ^ ν) atTop).mul (hK.trans
      ((isBigO_refl _ _).mul (isLittleO_exp_neg_mul_rpow_atTop one_pos
        (s - ν + 1 / 2)).isBigO))).congr' .rfl ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  have hscale := (hdecay.comp_tendsto (tendsto_id.atTop_div_const hθ)).const_mul_left
    (2 ^ (1 - ν) / Real.Gamma ν)
  refine (hscale.congr' ?_ ?_).trans (isBigO_const_mul_self (θ ^ s)⁻¹ _ _)
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [maternCorrelation_of_ne_zero ν θ ht.ne', abs_of_pos ht, mul_assoc, Function.comp_apply,
      id_eq]
  · filter_upwards [eventually_gt_atTop 0] with t ht
    rw [Function.comp_apply, id_eq, Real.div_rpow ht.le hθ.le, div_eq_inv_mul]

/-- The Matérn correlation is `O(|t|^s)` as `|t| → ∞`, for every real `s`. -/
theorem isBigO_maternCorrelation_cocompact (ν θ s : ℝ) :
    maternCorrelation ν θ =O[cocompact ℝ] fun t ↦ |t| ^ s := by
  simpa [Function.comp_def] using
    (isBigO_maternCorrelation_atTop ν θ s).comp_tendsto (tendsto_norm_cocompact_atTop (E := ℝ))

/-- The values of the Matérn correlation on an arithmetic progression with step `p ≠ 0` are
summable. -/
theorem summable_maternCorrelation_add_intCast_mul (ν θ t : ℝ) {p : ℝ} (hp : p ≠ 0) :
    Summable fun k : ℤ ↦ maternCorrelation ν θ (t + k * p) := by
  have htend : Tendsto (fun k : ℤ ↦ t + k * p) cofinite (cocompact ℝ) :=
    ((Homeomorph.addLeft t).isClosedEmbedding.tendsto_cocompact.comp
      (Homeomorph.mulRight₀ p hp).isClosedEmbedding.tendsto_cocompact).comp
      Int.tendsto_coe_cofinite
  refine summable_of_isBigO ?_ ((isBigO_maternCorrelation_cocompact ν θ (-2)).comp_tendsto htend)
  refine (((Real.summable_one_div_int_add_rpow (t / p) 2).2 one_lt_two).mul_left
    (|p| ^ (-2 : ℝ))).congr fun k ↦ ?_
  have h : t + k * p = p * (k + t / p) := by
    field_simp
    ring
  rw [Function.comp_apply, h, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _),
    Real.rpow_neg (abs_nonneg (k + t / p)), one_div]

end TauCeti
