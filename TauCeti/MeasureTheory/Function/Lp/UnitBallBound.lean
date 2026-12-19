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
finite (`TauCeti.eLpNorm_le_mul_of_forall_eLpNorm_le_one`). The rescaling argument behind it
works for any pair of absolutely homogeneous `ℝ≥0∞`-valued functionals, the first one definite
(`LinearMap.le_mul_of_forall_le_one`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

/-- **Unit-ball bounds of linear maps are homogeneous.** Let `T : E → F` be a linear map over
`𝕜 = ℝ` or `ℂ`, and measure `E` and `F` by absolutely homogeneous `ℝ≥0∞`-valued functionals `N`
and `N'`, with `N` definite. If `N' (T x) ≤ S` whenever `N x ≤ 1`, then `N' (T x) ≤ S N x` for
every `x` with `N x < ∞`. -/
theorem _root_.LinearMap.le_mul_of_forall_le_one {𝕜 E F : Type*} [RCLike 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [AddCommGroup F] [Module 𝕜 F] (T : E →ₗ[𝕜] F) {N : E → ℝ≥0∞} {N' : F → ℝ≥0∞}
    (hN : ∀ (c : 𝕜) x, N (c • x) = ‖c‖ₑ * N x) (hN0 : ∀ x, N x = 0 → x = 0)
    (hN' : ∀ (c : 𝕜) y, N' (c • y) = ‖c‖ₑ * N' y) {S : ℝ≥0∞}
    (hS : ∀ x, N x ≤ 1 → N' (T x) ≤ S) {x : E} (hx : N x ≠ ∞) :
    N' (T x) ≤ S * N x := by
  by_cases hc : N x = 0
  · have h0 : N' 0 = 0 := by simpa using hN' 0 0
    rw [hN0 x hc, map_zero, h0]
    exact zero_le
  -- Rescale `x` by `t = 1 / N x` into the unit ball.
  set t : 𝕜 := ((((N x).toReal)⁻¹ : ℝ) : 𝕜)
  have ht : ‖t‖ₑ = (N x)⁻¹ := by
    rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      ENNReal.ofReal_inv_of_pos (ENNReal.toReal_pos hc hx), ENNReal.ofReal_toReal hx]
  have h1 := hS (t • x) (by rw [hN, ht, ENNReal.inv_mul_cancel hc hx])
  rw [map_smul, hN', ht] at h1
  calc N' (T x) = N x * ((N x)⁻¹ * N' (T x)) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hc hx, one_mul]
    _ ≤ N x * S := by gcongr
    _ = S * N x := mul_comm _ _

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
    eLpNorm (T f) s ν ≤ S * eLpNorm f p μ :=
  T.le_mul_of_forall_le_one (N := fun f ↦ eLpNorm f p μ) (N' := fun g ↦ eLpNorm g s ν)
    (fun c f ↦ by rw [eLpNorm_congr_ae (Lp.coeFn_smul c f), eLpNorm_const_smul])
    (fun f hf ↦ Lp.eq_zero_iff_ae_eq_zero.2 ((eLpNorm_eq_zero_iff hp).1 hf))
    (fun c g ↦ by rw [eLpNorm_congr_ae (Lp.coeFn_smul c g), eLpNorm_const_smul]) hS hf

end TauCeti
