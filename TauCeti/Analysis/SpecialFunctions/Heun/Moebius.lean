/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Heun.Basic
import TauCeti.Analysis.Calculus.Deriv.Second

/-!
# Scaling Heun's equation

`heun_moebius_div` transports solutions of `IsHeunSolutionOn` along `z ↦ z / a`,
exchanging the `δ` and `ε` parameter slots at the nominal locations `1` and `a`.
-/

public section

namespace TauCeti

/-- For `a ≠ 0`, a Heun solution with parameters `(1/a, q/a, α, β, γ, ε)` on the image of
`U` under `z ↦ z / a` pulls back to a solution with parameters `(a, q, α, β, γ, δ)` on
`U`. The Fuchs relation fixes `ε = heunEps α β γ δ`; the scaling exchanges the poles
carrying `δ` and `ε` (Ronveaux, *Heun’s Differential Equations*, Part A, §2.1). -/
theorem heun_moebius_div {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ} (ha : a ≠ 0)
    (hw : IsHeunSolutionOn (1 / a) (q / a) α β γ (heunEps α β γ δ) w
      ((fun z ↦ z / a) '' U)) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ w (z / a)) U := by
  refine isHeunSolutionOn_iff.mpr ⟨?_, ?_⟩
  · exact hw.differentiableOn.comp (differentiable_id.div_const a).differentiableOn
      (fun z hz ↦ ⟨z, hz, rfl⟩)
  · intro z hz
    have hε : heunEps α β γ (heunEps α β γ δ) = δ := heunEps_heunEps α β γ δ
    have hza : z / a - 1 = (z - a) / a := (div_sub_same ha).symm
    have hp : γ / (z / a) + heunEps α β γ δ / (z / a - 1) + δ / (z / a - 1 / a) =
        a * (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) := by
      simp only [hza, div_sub_div_same z 1 a, div_div_eq_mul_div]
      ring
    have hr : (α * β * (z / a) - q / a) / (z / a * (z / a - 1) * (z / a - 1 / a)) =
        a ^ 2 * ((α * β * z - q) / (z * (z - 1) * (z - a))) := by
      -- Collect the factors of `a`, then cancel without dividing by any pole factor.
      simp only [← mul_div_assoc (α * β) z a, hza, div_sub_div_same, div_mul_div_comm]
      rw [div_div_div_comm, div_div_eq_mul_div, mul_div_assoc, mul_div_cancel_right₀ _ ha]
      ring
    have heq := hw.eq (z := z / a) ⟨z, hz, rfl⟩
    rw [hε, hp, hr] at heq
    have hscale : a ^ 2 * a⁻¹ = a := by rw [pow_two, mul_assoc, mul_inv_cancel₀ ha, mul_one]
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    rw [mul_zero, ← heq, mul_add, mul_add]
    simp only [div_eq_inv_mul, deriv_deriv_comp_mul_left, deriv_comp_mul_left, smul_eq_mul,
      ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha, one_pow, one_mul,
      mul_right_comm (a ^ 2) _ a⁻¹, hscale]

end TauCeti
