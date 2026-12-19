/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Unit-ball bounds of linear maps on `Lᵖ` spaces

An operator norm defined as a supremum over a unit ball, as for Fourier multipliers acting on
`L² ∩ Lᵖ`, is often measured in a seminorm `‖·‖_p` other than the norm of the space the operator
acts on. This file records that such a unit-ball bound is still homogeneous: a bound `S` on
`‖T f‖_s` over the functions with `‖f‖_p ≤ 1` gives `‖T f‖_s ≤ S ‖f‖_p` whenever `‖f‖_p` is
finite (`TauCeti.eLpNorm_le_mul_of_forall_eLpNorm_le_one`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- **Unit-ball bounds of linear maps are homogeneous in an auxiliary seminorm.** Let `T` be a
linear map between `Lq` spaces over `𝕜 = ℝ` or `ℂ`, measured in the seminorms `‖·‖_p` and `‖·‖_s`,
which may differ from the exponents of the spaces. If `‖T f‖_s ≤ S` whenever `‖f‖_p ≤ 1`, then
`‖T f‖_s ≤ S ‖f‖_p` for every `f` with `‖f‖_p < ∞`. -/
theorem eLpNorm_le_mul_of_forall_eLpNorm_le_one {𝕜 α β E F : Type*} [RCLike 𝕜]
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] {μ : Measure α} {ν : Measure β}
    {q r p s : ℝ≥0∞} (hp : p ≠ 0) (T : Lp E q μ →ₗ[𝕜] Lp F r ν)
    {S : ℝ≥0∞} (hS : ∀ f : Lp E q μ, eLpNorm f p μ ≤ 1 → eLpNorm (T f) s ν ≤ S)
    {f : Lp E q μ} (hf : eLpNorm f p μ ≠ ∞) :
    eLpNorm (T f) s ν ≤ S * eLpNorm f p μ := by
  set c := eLpNorm f p μ
  by_cases hc : c = 0
  · have hf0 : f = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      exact (eLpNorm_eq_zero_iff hp).1 hc
    rw [hf0, map_zero, eLpNorm_congr_ae (Lp.coeFn_zero F r ν), eLpNorm_zero]
    exact zero_le
  -- Rescale `f` by `t = 1 / ‖f‖_p` into the unit ball.
  set t : 𝕜 := (((c.toReal)⁻¹ : ℝ) : 𝕜)
  have ht : ‖t‖ₑ = c⁻¹ := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hc hf), ENNReal.ofReal_toReal hf]
  have h1 := hS (t • f) (by
    rw [eLpNorm_congr_ae (Lp.coeFn_smul t f), eLpNorm_const_smul, ht, ENNReal.inv_mul_cancel hc hf])
  rw [map_smul, eLpNorm_congr_ae (Lp.coeFn_smul t (T f)), eLpNorm_const_smul, ht] at h1
  calc eLpNorm (T f) s ν = c * (c⁻¹ * eLpNorm (T f) s ν) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc hf, one_mul]
    _ ≤ c * S := by gcongr
    _ = S * c := mul_comm _ _

end TauCeti
