/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.Analysis.Approximation.QuasiENorm.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.TriangleInequality

/-!
# The `Lᵖ` quasi-norms

For every exponent `p`, including the quasi-normed range `0 < p < 1`, the seminorm `eLpNorm` is a
quasi-norm on `Lp E p μ` (`TauCeti.lpQuasiENorm`), whose quasi-triangle constant is at most
Mathlib's `ENNReal.LpAddConst p`, that is `2 ^ (1 / p - 1)` for `0 < p < 1` and `1` otherwise
(`TauCeti.K_lpQuasiENorm_le`). It is a `ρ`-norm for `ρ = min 1 p`
(`TauCeti.isRhoNorm_lpQuasiENorm`), and it is definite for `p ≠ 0`
(`TauCeti.isDefinite_lpQuasiENorm`). With the counting measure on `ℕ` this is the quasi-norm of
the sequence space `ℓ^q`, for every `0 < q ≤ ∞`.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace ENNReal

/-- The constant `LpAddConst p` of the quasi-triangle inequality in `Lᵖ` is at least `1`. -/
theorem one_le_LpAddConst (p : ℝ≥0∞) : 1 ≤ LpAddConst p := by
  rw [LpAddConst]
  split_ifs with h
  · have h₁ : 1 < 1 / p.toReal := by
      rw [one_div, ← ENNReal.toReal_inv, ← ENNReal.toReal_one]
      exact ENNReal.toReal_strict_mono (by simpa using h.1.ne') (ENNReal.one_lt_inv.2 h.2)
    exact ENNReal.one_le_rpow one_le_two (sub_pos.2 h₁)
  · exact le_rfl

end ENNReal

namespace TauCeti

variable {α : Type*} (𝕜 : Type*) [MeasurableSpace α] [NormedField 𝕜] (E : Type*)
  [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] (p : ℝ≥0∞) (μ : Measure α)

/-- The **`Lᵖ` quasi-norm** `f ↦ ‖f‖_{Lᵖ}` on `Lp E p μ`, for every exponent `p`. For
`0 < p < 1` it is not a norm, but it satisfies the quasi-triangle inequality with Mathlib's
constant `ENNReal.LpAddConst p` and the `ρ`-triangle inequality with `ρ = min 1 p`. -/
def lpQuasiENorm : QuasiENorm 𝕜 (Lp E p μ) where
  toFun f := eLpNorm f p μ
  map_smul' c f := by
    rw [eLpNorm_congr_ae (Lp.coeFn_smul c f)]
    exact eLpNorm_const_smul c f p μ
  exists_add_le' := ⟨(ENNReal.LpAddConst p).toNNReal, fun f g => by
    rw [eLpNorm_congr_ae (Lp.coeFn_add f g), ENNReal.coe_toNNReal (ENNReal.LpAddConst_lt_top p).ne]
    exact eLpNorm_add_le' p⟩

variable {𝕜 E p μ}

@[simp]
theorem lpQuasiENorm_apply (f : Lp E p μ) : lpQuasiENorm 𝕜 E p μ f = eLpNorm f p μ :=
  (rfl)

/-- The quasi-triangle constant of the `Lᵖ` quasi-norm is at most `ENNReal.LpAddConst p`. -/
theorem K_lpQuasiENorm_le : ((lpQuasiENorm 𝕜 E p μ).K : ℝ≥0∞) ≤ ENNReal.LpAddConst p :=
  QuasiENorm.K_le _ (ENNReal.one_le_LpAddConst p) fun f g => by
    simp only [lpQuasiENorm_apply]
    rw [eLpNorm_congr_ae (Lp.coeFn_add f g)]
    exact eLpNorm_add_le' p

/-- The `Lᵖ` quasi-norm is a `ρ`-norm for `ρ = min 1 p`. -/
theorem isRhoNorm_lpQuasiENorm : (lpQuasiENorm 𝕜 E p μ).IsRhoNorm (min 1 p).toReal := by
  refine (QuasiENorm.isRhoNorm_iff _).2 fun f g => ?_
  simp only [lpQuasiENorm_apply]
  rw [eLpNorm_congr_ae (Lp.coeFn_add f g)]
  exact eLpNorm_add_rpow_min_le _ _

/-- The `Lᵖ` quasi-norm is definite for `p ≠ 0`. -/
theorem isDefinite_lpQuasiENorm (hp : p ≠ 0) : (lpQuasiENorm 𝕜 E p μ).IsDefinite := by
  refine (QuasiENorm.isDefinite_iff _).2 fun f hf => ?_
  rw [lpQuasiENorm_apply, eLpNorm_eq_zero_iff hp] at hf
  exact Lp.eq_zero_iff_ae_eq_zero.2 hf

end TauCeti
