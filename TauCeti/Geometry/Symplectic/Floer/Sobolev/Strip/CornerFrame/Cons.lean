/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Strip.CornerFrame.Holomorphic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Adjoining a member to a holomorphic corner frame

Let `a` be a holomorphic corner frame of `E` on the strip `-ε < Im z < 1 + ε`, and let
`L : E → F` be an injective linear map onto the kernel of a linear functional `ℓ` on `F`. A bounded
holomorphic function `n` with values in `F` on which `ℓ` is bounded away from zero is transverse to
the range of `L`, uniformly on the strip. The functions `L ∘ aⱼ` and `z ↦ exp (κ z) n(z)` therefore
form a holomorphic corner frame of `F`, whose rates are those of `a` and the rate `κ` at both ends
(`TauCeti.StripSobolev.IsHolomorphicCornerFrame.cons`).

For `κ ∈ (0, π)` the new member contributes neither to the kernel nor to the cokernel of the
Cauchy–Riemann operator. This is the contribution of a constant coordinate of a holomorphic strip,
which stays at a transverse intersection point of two curves: on the line `Im z = 1` the factor
`exp (κ z)` has turned by the angle `κ` between the two tangent lines.

## Main results

* `TauCeti.StripSobolev.IsHolomorphicCornerFrame.cons`: the enlarged frame.
-/

public section

noncomputable section

open Function Module Set Real

namespace TauCeti.StripSobolev

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

namespace IsHolomorphicCornerFrame

variable {m : ℕ} {a : Fin m → ℂ → E} {α β : Fin m → ℝ} {ε : ℝ}

/-- If the functional `ℓ` vanishes on the range of the injective map `L`, both terms of a sum
`y • n + L v` are controlled by the sum, uniformly for bounded `n` with `|ℓ n|` bounded away from
zero. -/
private theorem exists_norm_le_of_add_apply [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {L : E →ₗ[ℂ] F} (hL : Injective L) {ℓ : F →ₗ[ℂ] ℂ} (hℓ : ∀ v, ℓ (L v) = 0) (B : ℝ) {d : ℝ}
    (hd : 0 < d) : ∃ D > 0, ∀ n, ‖n‖ ≤ B → d ≤ ‖ℓ n‖ → ∀ (y : ℂ) (v : E),
      ‖y‖ ≤ D * ‖y • n + L v‖ ∧ ‖v‖ ≤ D * ‖y • n + L v‖ := by
  obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  set M := ‖LinearMap.toContinuousLinearMap ℓ‖ / d
  have hM : 0 ≤ M := by positivity
  have hN : 0 ≤ K * (1 + M * |B|) := by positivity
  refine ⟨M + K * (1 + M * |B|) + 1, by positivity, fun n hn hdn y v ↦ ?_⟩
  set S := y • n + L v
  have h₁ : ‖y‖ ≤ M * ‖S‖ := by
    have h := (LinearMap.toContinuousLinearMap ℓ).le_opNorm S
    rw [LinearMap.coe_toContinuousLinearMap', map_add, map_smul, hℓ, add_zero, norm_smul] at h
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    exact (mul_le_mul_of_nonneg_left hdn (norm_nonneg _)).trans h
  have h₂ : ‖v‖ ≤ K * ‖L v‖ := by simpa [dist_zero_right] using hK.le_mul_dist v 0
  have h₃ : ‖L v‖ ≤ ‖S‖ + M * ‖S‖ * |B| := by
    rw [eq_sub_of_add_eq' (rfl : y • n + L v = S)]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    gcongr
    exact hn.trans (le_abs_self B)
  have h₄ : ‖v‖ ≤ K * (1 + M * |B|) * ‖S‖ :=
    (h₂.trans (mul_le_mul_of_nonneg_left h₃ K.coe_nonneg)).trans_eq (by ring)
  exact ⟨h₁.trans (by gcongr; linarith), h₄.trans (by gcongr; linarith)⟩

/-- **Adjoining a member to a holomorphic corner frame.** Let `L : E → F` be linear and injective,
with values in the kernel of the linear functional `ℓ`, where `dim F = dim E + 1`. If `n` is
holomorphic and bounded on the strip, with `|ℓ (n z)|` bounded away from zero, the function
`z ↦ exp (κ z) n(z)` and the images under `L` of the members of a holomorphic corner frame of `E`
form a holomorphic corner frame of `F`. The new member has rate `κ` at both ends. -/
theorem cons (h : IsHolomorphicCornerFrame a α β ε) (hF : Module.rank ℂ F = m + 1)
    {L : E →ₗ[ℂ] F} (hL : Injective L) {ℓ : F →ₗ[ℂ] ℂ} (hℓ : ∀ v, ℓ (L v) = 0) {n : ℂ → F}
    (hn : DifferentiableOn ℂ n (Complex.im ⁻¹' Ioo (-ε) (1 + ε)))
    (hB : ∃ B, ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε), ‖n z‖ ≤ B)
    (hc : ∃ c > 0, ∀ z ∈ Complex.im ⁻¹' Ioo (-ε) (1 + ε), c ≤ ‖ℓ (n z)‖) (κ : ℝ) :
    IsHolomorphicCornerFrame
      (Fin.cons (fun z ↦ Complex.exp (κ * z) • n z) fun i z ↦ L (a i z))
      (Fin.cons κ α) (Fin.cons κ β) ε := by
  have := h.finiteDimensional
  have : FiniteDimensional ℂ F := Module.finite_of_rank_eq_nat (n := m + 1) (by exact_mod_cast hF)
  obtain ⟨c, hc₀, C, hb⟩ := h.exists_bounds
  obtain ⟨B, hB⟩ := hB
  obtain ⟨d, hd, hdn⟩ := hc
  obtain ⟨D, hD, hDn⟩ := exists_norm_le_of_add_apply hL hℓ B hd
  set L' : E →L[ℂ] F := LinearMap.toContinuousLinearMap L
  have hexp (z : ℂ) : ‖Complex.exp (κ * z)‖ = rexp (cornerExponent κ κ z.re) := by
    rw [Complex.norm_exp, cornerExponent_def, ← mul_add, min_add_max, add_zero]
    simp
  refine ⟨h.pos, Fin.cases ?_ fun i ↦ ?_, by simpa using hF, min D⁻¹ (c / D),
    by positivity, max B (‖L'‖ * C), fun z hz ↦ ⟨fun x i ↦ ?_, Fin.cases ?_ fun i ↦ ?_⟩⟩
  · exact (Complex.differentiable_exp.comp
      (differentiable_id.const_mul _)).differentiableOn.smul hn
  · exact L'.differentiable.comp_differentiableOn (h.differentiableOn i)
  · obtain ⟨h₀, h₁⟩ := hDn (n z) (hB z hz) (hdn z hz) (x 0 * Complex.exp (κ * z))
      (∑ i, x i.succ • a i z)
    have hS : ∑ j, x j • (Fin.cons (fun z ↦ Complex.exp (κ * z) • n z) fun i z ↦ L (a i z) :
        Fin (m + 1) → ℂ → F) j z =
        (x 0 * Complex.exp (κ * z)) • n z + L (∑ i, x i.succ • a i z) := by
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_sum, map_smul, mul_smul]
    rw [norm_mul, hexp, mul_comm ‖x 0‖] at h₀
    rw [hS, mul_assoc]
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.cons_zero]
      refine (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans ?_
      rwa [inv_mul_le_iff₀ hD]
    | succ i =>
      rw [Fin.cons_succ, Fin.cons_succ]
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀' hD, ← mul_assoc]
      exact ((hb z hz).1 (fun i ↦ x i.succ) i).trans h₁
  · simp only [Fin.cons_zero]
    rw [norm_smul, hexp, mul_comm]
    gcongr
    exact (hB z hz).trans (le_max_left _ _)
  · simp only [Fin.cons_succ]
    refine (L'.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ((hb z hz).2 i)
      (norm_nonneg _)).trans ?_)
    rw [← mul_assoc]
    gcongr
    exact le_max_right _ _

end IsHolomorphicCornerFrame

end TauCeti.StripSobolev
