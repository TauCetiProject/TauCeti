/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Operators constrained by linear conditions

Let `D : X →L[R] Y` be an operator and `ℓ : X →L[R] F` a linear condition. When `(D, ℓ)` has a
left inverse `S : Y × F →L[R] X`, the vector `x` is recovered from `D x` and `ℓ x`, and the part of
`x` not accounted for by `S (D x, 0)` is `S (0, ℓ x)`
(`ContinuousLinearMap.sub_comp_inl_apply_eq_of_comp_prod_eq_id`). This is how a condition `ℓ`
singles out one element of a family of approximate solutions of `D x = y` when `D` has a kernel.

If instead a family `ξ p` is selected by conditions `ℓ p` depending continuously on `p` in the
operator norm, and `ξ p - ξ p₀` is controlled by its value under `ℓ p₀` up to an error tending to
`0` at `p₀`, then the family is continuous wherever the values `ℓ p (ξ p)` are
(`TauCeti.continuousOn_of_norm_sub_le`): near `p₀` the difference between `ℓ p` and `ℓ p₀` is
absorbed by the bound.
-/

public section

open Filter Topology

namespace ContinuousLinearMap

variable {R X Y F : Type*} [Semiring R] [TopologicalSpace X] [AddCommGroup X] [Module R X]
  [TopologicalSpace Y] [AddCommGroup Y] [Module R Y] [TopologicalSpace F] [AddCommGroup F]
  [Module R F]

/-- A left inverse `S` of `(D, ℓ)` recovers `x` from `D x` and `ℓ x`: the difference between `x`
and `S (D x, 0)` is `S (0, ℓ x)`. -/
theorem sub_comp_inl_apply_eq_of_comp_prod_eq_id {D : X →L[R] Y} {ℓ : X →L[R] F}
    {S : Y × F →L[R] X} (hS : S.comp (D.prod ℓ) = ContinuousLinearMap.id R X) (x : X) :
    x - S.comp (inl R Y F) (D x) = S (0, ℓ x) := by
  have h : S (D x, ℓ x) = x := by
    simpa only [comp_apply, prod_apply, id_apply] using congr($hS x)
  calc x - S.comp (inl R Y F) (D x) = S (D x, ℓ x) - S (D x, 0) := by rw [h, comp_apply, inl_apply]
    _ = S (0, ℓ x) := by rw [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero]

end ContinuousLinearMap

namespace TauCeti

/-- **Continuity of a family selected by continuous conditions.** Let `ℓ p` be continuous linear
maps depending continuously on `p ∈ I` in the operator norm, and let `ξ p`, `p ∈ I`, be a family
such that `‖ξ p - ξ p₀‖ ≤ a ‖ℓ p₀ (ξ p - ξ p₀)‖ + g p₀ p`, where `g p₀ p → 0` as `p → p₀` within
`I`. If the values `ℓ p (ξ p)` are continuous on `I`, then so is `ξ`. -/
theorem continuousOn_of_norm_sub_le {𝕜 P X F : Type*} [NontriviallyNormedField 𝕜]
    [TopologicalSpace P] [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜 F] {ℓ : P → X →L[𝕜] F} {ξ : P → X} {I : Set P} {a : ℝ} {g : P → P → ℝ}
    (hℓ : ContinuousOn ℓ I) (hℓξ : ContinuousOn (fun p ↦ ℓ p (ξ p)) I)
    (hg : ∀ p₀ ∈ I, Tendsto (g p₀) (𝓝[I] p₀) (𝓝 0))
    (h : ∀ p ∈ I, ∀ p₀ ∈ I, ‖ξ p - ξ p₀‖ ≤ a * ‖ℓ p₀ (ξ p - ξ p₀)‖ + g p₀ p) :
    ContinuousOn ξ I := fun p₀ hp₀ ↦ by
  refine tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.1 (hℓ p₀ hp₀)
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.1 (hℓξ p₀ hp₀)
  have hlim := ((((h₁.mul_const ‖ξ p₀‖).add h₂).const_mul |a|).add (hg p₀ hp₀)).const_mul 2
  simp only [zero_mul, add_zero, mul_zero] at hlim
  -- Near `p₀` the conditions `ℓ p` are so close to `ℓ p₀` that the bound absorbs their difference.
  have hsmall : ∀ᶠ p in 𝓝[I] p₀, |a| * ‖ℓ p - ℓ p₀‖ ≤ 1 / 2 := by
    have h₃ := h₁.const_mul |a|
    rw [mul_zero] at h₃
    exact h₃.eventually (ge_mem_nhds (by norm_num))
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin, hsmall] with p hp hpa
  have hsplit : ℓ p₀ (ξ p - ξ p₀) =
      (ℓ p (ξ p) - ℓ p₀ (ξ p₀)) - (ℓ p - ℓ p₀) (ξ p - ξ p₀) - (ℓ p - ℓ p₀) (ξ p₀) := by
    simp only [map_sub, sub_apply]
    abel
  have hle : ‖ℓ p₀ (ξ p - ξ p₀)‖ ≤ ‖ℓ p (ξ p) - ℓ p₀ (ξ p₀)‖ +
      ‖ℓ p - ℓ p₀‖ * ‖ξ p - ξ p₀‖ + ‖ℓ p - ℓ p₀‖ * ‖ξ p₀‖ := by
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add le_rfl ((ℓ p - ℓ p₀).le_opNorm _))) ((ℓ p - ℓ p₀).le_opNorm _))
  have ha := mul_le_mul_of_nonneg_right (le_abs_self a) (norm_nonneg (ℓ p₀ (ξ p - ξ p₀)))
  have hle' := mul_le_mul_of_nonneg_left hle (abs_nonneg a)
  have hpa' := mul_le_mul_of_nonneg_right hpa (norm_nonneg (ξ p - ξ p₀))
  nlinarith [h p hp p₀ hp₀]

end TauCeti
