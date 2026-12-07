/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# A linear function divided by the Japanese bracket

On a real inner product space `E`, the function `⟪x, v⟫ (1 + ‖x‖ ^ 2) ^ (-1 / 2)` is the symbol of
`(2πi)⁻¹ ∂_v J⁻¹`, a directional derivative composed with the Bessel potential of order `-1`, in
the form in which `TemperedDistribution.besselPotential_neg_one_lineDerivOp_eq` writes it. Its
derivative bounds are `TauCeti.exists_norm_iteratedFDeriv_inner_mul_one_add_norm_sq_rpow_le`.
This file records its size and its behaviour at high frequencies.

* It is bounded by `‖v‖` (`TauCeti.abs_inner_mul_one_add_norm_sq_rpow_neg_half_le`), so it lies
  in `L^∞` for every measure (`TauCeti.memLp_top_inner_mul_one_add_norm_sq_rpow_neg_half`).
* Under dilations `x ↦ c x` with `c → ∞` it tends to the homogeneous symbol `⟪x, v⟫ / ‖x‖` of
  `i R_v`, where `R_v` is the Riesz transform in direction `v`, at every `x ≠ 0`
  (`TauCeti.tendsto_inner_smul_mul_one_add_norm_sq_rpow_neg_half`). On the line it tends to
  `v sign x` at every `x`, the symbol of `i v H` with `H` the Hilbert transform
  (`TauCeti.tendsto_inner_smul_mul_one_add_norm_sq_rpow_neg_half_sign`).
-/

public section

open Filter Topology MeasureTheory
open scoped ENNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For `a ≥ 0`, `a ^ (-1 / 2) = (√a)⁻¹`. -/
private theorem rpow_neg_half_eq_inv_sqrt {a : ℝ} (ha : 0 ≤ a) : a ^ (-1 / 2 : ℝ) = (√a)⁻¹ := by
  rw [Real.rpow_div_two_eq_sqrt _ ha, Real.rpow_neg_one]

/-- The symbol `⟪x, v⟫ (1 + ‖x‖ ^ 2) ^ (-1 / 2)` is bounded by `‖v‖`. -/
theorem abs_inner_mul_one_add_norm_sq_rpow_neg_half_le (x v : E) :
    |inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)| ≤ ‖v‖ := by
  have h1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos h1 _), rpow_neg_half_eq_inv_sqrt h1.le,
    ← div_eq_mul_inv, div_le_iff₀ (Real.sqrt_pos.2 h1)]
  calc |inner ℝ x v| ≤ ‖x‖ * ‖v‖ := abs_real_inner_le_norm x v
    _ ≤ √(1 + ‖x‖ ^ 2) * ‖v‖ := by
        gcongr
        exact Real.le_sqrt_of_sq_le (by linarith)
    _ = ‖v‖ * √(1 + ‖x‖ ^ 2) := mul_comm _ _

/-- The symbol `⟪x, v⟫ (1 + ‖x‖ ^ 2) ^ (-1 / 2)` is essentially bounded for every measure. -/
theorem memLp_top_inner_mul_one_add_norm_sq_rpow_neg_half [MeasurableSpace E]
    [OpensMeasurableSpace E] (v : E) (μ : Measure E) :
    MemLp (fun x : E ↦ inner ℝ x v * (1 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) ∞ μ :=
  memLp_top_of_bound ((continuous_id.inner continuous_const).mul
      ((by fun_prop : Continuous fun x : E ↦ 1 + ‖x‖ ^ 2).rpow_const fun x ↦
        Or.inl (by positivity))).aestronglyMeasurable ‖v‖
    (ae_of_all _ fun x ↦ (Real.norm_eq_abs _).trans_le
      (abs_inner_mul_one_add_norm_sq_rpow_neg_half_le x v))

/-- **High-frequency limit.** As `c → ∞`, the dilated symbol
`⟪c x, v⟫ (1 + ‖c x‖ ^ 2) ^ (-1 / 2)` tends to `⟪x, v⟫ / ‖x‖` at every `x ≠ 0`: for `c > 0` it is
`⟪x, v⟫ (c⁻² + ‖x‖ ^ 2) ^ (-1 / 2)`. -/
theorem tendsto_inner_smul_mul_one_add_norm_sq_rpow_neg_half {ι : Type*} {l : Filter ι}
    {c : ι → ℝ} (hc : Tendsto c l atTop) (v : E) {x : E} (hx : x ≠ 0) :
    Tendsto (fun i ↦ inner ℝ (c i • x) v * (1 + ‖c i • x‖ ^ 2) ^ (-1 / 2 : ℝ)) l
      (𝓝 (inner ℝ x v / ‖x‖)) := by
  have hx' : 0 < ‖x‖ ^ 2 := by positivity
  have hlim : Tendsto (fun i ↦ inner ℝ x v * ((c i)⁻¹ ^ 2 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ)) l
      (𝓝 (inner ℝ x v * (0 ^ 2 + ‖x‖ ^ 2) ^ (-1 / 2 : ℝ))) :=
    tendsto_const_nhds.mul ((((tendsto_inv_atTop_zero.comp hc).pow 2).add_const _).rpow_const
      (Or.inl (by positivity)))
  rw [zero_pow two_ne_zero, zero_add, rpow_neg_half_eq_inv_sqrt hx'.le,
    Real.sqrt_sq (norm_nonneg x), ← div_eq_mul_inv] at hlim
  refine hlim.congr' ((hc.eventually_gt_atTop 0).mono fun i hi ↦ ?_)
  -- `1 + ‖c x‖ ^ 2 = c ^ 2 (c⁻² + ‖x‖ ^ 2)`.
  have h : 1 + ‖c i • x‖ ^ 2 = c i ^ 2 * ((c i)⁻¹ ^ 2 + ‖x‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg hi.le]
    field_simp
  dsimp only
  rw [h, Real.mul_rpow (by positivity) (by positivity), inner_smul_left,
    rpow_neg_half_eq_inv_sqrt (sq_nonneg _), Real.sqrt_sq hi.le]
  simp only [conj_trivial]
  field_simp

/-- **High-frequency limit on the line.** On `ℝ`, as `c → ∞`, the dilated symbol
`⟪c x, v⟫ (1 + ‖c x‖ ^ 2) ^ (-1 / 2)` tends to `v sign x` at every `x`. -/
theorem tendsto_inner_smul_mul_one_add_norm_sq_rpow_neg_half_sign {ι : Type*} {l : Filter ι}
    {c : ι → ℝ} (hc : Tendsto c l atTop) (v x : ℝ) :
    Tendsto (fun i ↦ inner ℝ (c i • x) v * (1 + ‖c i • x‖ ^ 2) ^ (-1 / 2 : ℝ)) l
      (𝓝 (v * Real.sign x)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using tendsto_const_nhds
  convert tendsto_inner_smul_mul_one_add_norm_sq_rpow_neg_half hc v hx using 2
  rw [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs]
  rcases hx.lt_or_gt with h | h
  · rw [Real.sign_of_neg h, abs_of_neg h]
    field_simp
  · rw [Real.sign_of_pos h, abs_of_pos h]
    field_simp

end TauCeti
