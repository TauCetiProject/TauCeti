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

/-- For `a ≠ 0`, a Heun solution with parameters `(a⁻¹, q/a, α, β, γ, ε)` on the image of
`U` under `z ↦ z / a` pulls back to a solution with parameters `(a, q, α, β, γ, δ)` on
`U`. The Fuchs relation fixes `ε = heunEps α β γ δ`; the scaling exchanges the poles
carrying `δ` and `ε` (Ronveaux, *Heun’s Differential Equations*, Part A, §2.1). -/
theorem heun_moebius_div {a q α β γ δ : ℂ} {w : ℂ → ℂ} {U : Set ℂ} (ha : a ≠ 0)
    (hw : IsHeunSolutionOn a⁻¹ (q / a) α β γ (heunEps α β γ δ) w
      ((fun z ↦ z / a) '' U)) :
    IsHeunSolutionOn a q α β γ δ (fun z ↦ w (z / a)) U := by
  refine isHeunSolutionOn_iff.mpr ⟨?_, ?_⟩
  · exact hw.differentiableOn.comp (differentiable_id.div_const a).differentiableOn
      (fun z hz ↦ ⟨z, hz, rfl⟩)
  · intro z hz
    have hza : z / a - 1 = (z - a) / a := (div_sub_same ha).symm
    have hz1 : z / a - a⁻¹ = (z - 1) / a := by rw [← div_sub_div_same, one_div]
    have hp : γ / (z / a) + heunEps α β γ δ / (z / a - 1) + δ / (z / a - a⁻¹) =
        a * (γ / z + δ / (z - 1) + heunEps α β γ δ / (z - a)) := by
      simp only [hza, hz1, div_div_eq_mul_div]
      ring
    have hr : (α * β * (z / a) - q / a) / (z / a * (z / a - 1) * (z / a - a⁻¹)) =
        a ^ 2 * ((α * β * z - q) / (z * (z - 1) * (z - a))) := by
      have hnum : α * β * (z / a) - q / a = (α * β * z - q) / a := by field_simp
      have hden : z / a * (z / a - 1) * (z / a - a⁻¹) = (z * (z - 1) * (z - a)) / a ^ 3 := by
        rw [hza, hz1]
        field_simp
      rw [hnum, hden, div_div_div_comm]
      field_simp [ha]
    have heq := hw.eq (z := z / a) ⟨z, hz, rfl⟩
    rw [heunEps_heunEps, hp, hr] at heq
    have hcomp : (fun t ↦ w (t / a)) = (fun t ↦ w (a⁻¹ * t)) := by
      simp only [div_eq_inv_mul]
    rw [hcomp, deriv_deriv_comp_mul_left, deriv_comp_mul_left]
    simp only [smul_eq_mul, ← div_eq_inv_mul]
    linear_combination (norm := field) (a ^ 2)⁻¹ * heq

end TauCeti
