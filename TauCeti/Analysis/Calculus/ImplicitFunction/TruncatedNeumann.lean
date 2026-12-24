/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ImplicitFunction.Contracting
public import TauCeti.Analysis.Normed.Operator.TruncatedNeumann

/-!
# The truncated Neumann series of the derivative of a parametrized fixed point

Let `Φ : P × X → X` have uniformly `q`-contracting slices on a complete space `X`, and let
`w = TauCeti.fixedPointMap Φ hc`. Its derivative at `t` is `(1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ`, with the
partial derivatives taken at the fixed point `(t, w t)`. In practice the inverse is replaced by
the first `k` terms of its Neumann series, and the partial derivatives are evaluated at an
approximate fixed point `v`, giving `(∑_{i<k} (∂₂Φ (t, v)) ^ i) ∘ ∂₁Φ (t, v)`.

`TauCeti.norm_geom_sum_comp_sub_fderiv_fixedPointMap_le` bounds the error of this approximation
by a truncation term `q ^ k ‖w′ t‖` and a term proportional to the change of the partial
derivatives between `(t, v)` and `(t, w t)`.
`TauCeti.norm_geom_sum_comp_sub_fderiv_fixedPointMap_le_of_norm_sub_le` turns it into an
explicit bound in `‖v - w t‖`, when that change is controlled linearly in `‖v - w t‖`.
At the exact fixed point, `v = w t`, the latter applies with `ν₁ = ν₂ = 0`, and the error is at
most `q ^ k ‖∂₁Φ‖ / (1 - q)`.
These are the estimates on the sensitivity behind the error bound for truncated Neumann
approximations of hypergradients in Grazzi, Franceschi, Pontil and Salzo,
[On the Iteration Complexity of Hypergradient Computation](https://arxiv.org/abs/2006.16218),
Theorem 2.4, Proposition A.2 and Lemma A.1 (i).
-/

public section

open scoped NNReal
open ContinuousLinearMap Finset

namespace TauCeti

variable {𝕜 P X : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup P] [NormedSpace 𝕜 P]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
  {q : ℝ≥0} {Φ : P × X → X} {t : P} (hc : ∀ t, ContractingWith q fun x ↦ Φ (t, x))

/-- **Truncated Neumann series of the derivative of a fixed point.** With the partial
derivatives of `Φ` taken at any point `(t, v)`, the `k`-term Neumann approximation
`(∑_{i<k} (∂₂Φ) ^ i) ∘ ∂₁Φ` of the derivative `w′` of the fixed point `w` at `t` has error at
most `q ^ k ‖w′‖ + (‖Δ∂₁Φ‖ + ‖Δ∂₂Φ‖ ‖w′‖) ∑_{i<k} q ^ i`, where `Δ` is the change of a partial
derivative between `(t, w t)` and `(t, v)`. -/
theorem norm_geom_sum_comp_sub_fderiv_fixedPointMap_le
    (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t)) (v : X) (k : ℕ) :
    ‖(∑ i ∈ range k, spatialFDeriv (𝕜 := 𝕜) Φ v t ^ i) ∘L (fderiv 𝕜 Φ (t, v) ∘L .inl 𝕜 P X) -
        fderiv 𝕜 (fixedPointMap Φ hc) t‖ ≤
      q ^ k * ‖fderiv 𝕜 (fixedPointMap Φ hc) t‖ +
        (‖fderiv 𝕜 Φ (t, v) ∘L .inl 𝕜 P X -
            fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X‖ +
          ‖spatialFDeriv (𝕜 := 𝕜) Φ v t - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t‖ *
            ‖fderiv 𝕜 (fixedPointMap Φ hc) t‖) * ∑ i ∈ range k, (q : ℝ) ^ i := by
  refine norm_geom_sum_comp_sub_le ((hc t).toLipschitzWith.norm_spatialFDeriv_le v) ?_ k
  -- The derivative `(1 - ∂₂Φ)⁻¹ ∘ ∂₁Φ` solves the linearized fixed-point equation.
  have hinv := (hc t).isInvertible_one_sub_spatialFDeriv (𝕜 := 𝕜) (fixedPointMap Φ hc t)
  have h : (1 - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t) ∘L
      fderiv 𝕜 (fixedPointMap Φ hc) t = fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X := by
    rw [fderiv_fixedPointMap hc hΦ, ← comp_assoc, hinv.self_comp_inverse, id_comp]
  rw [sub_comp, one_def, id_comp] at h
  exact sub_eq_iff_eq_add.mp h

/-- **Truncated Neumann series at an approximate fixed point, explicit form.** Suppose
`‖∂₁Φ (t, w t)‖ ≤ L` and the partial derivatives at `(t, v)` differ from those at `(t, w t)` by
at most `ν₁ ‖v - w t‖` (for `∂₂Φ`) and `ν₂ ‖v - w t‖` (for `∂₁Φ`). Then the `k`-term Neumann
approximation at `(t, v)` of the derivative of the fixed point has error at most
`q ^ k L / (1 - q) + (ν₂ + ν₁ L / (1 - q)) ‖v - w t‖ (1 - q ^ k) / (1 - q)`. -/
theorem norm_geom_sum_comp_sub_fderiv_fixedPointMap_le_of_norm_sub_le
    (hΦ : DifferentiableAt 𝕜 Φ (t, fixedPointMap Φ hc t)) {v : X} {L ν₁ ν₂ : ℝ}
    (hL : ‖fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X‖ ≤ L)
    (hν₁ : ‖spatialFDeriv (𝕜 := 𝕜) Φ v t - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t‖ ≤
      ν₁ * ‖v - fixedPointMap Φ hc t‖)
    (hν₂ : ‖fderiv 𝕜 Φ (t, v) ∘L .inl 𝕜 P X -
        fderiv 𝕜 Φ (t, fixedPointMap Φ hc t) ∘L .inl 𝕜 P X‖ ≤ ν₂ * ‖v - fixedPointMap Φ hc t‖)
    (k : ℕ) :
    ‖(∑ i ∈ range k, spatialFDeriv (𝕜 := 𝕜) Φ v t ^ i) ∘L (fderiv 𝕜 Φ (t, v) ∘L .inl 𝕜 P X) -
        fderiv 𝕜 (fixedPointMap Φ hc) t‖ ≤
      q ^ k * L / (1 - q) +
        (ν₂ + ν₁ * L / (1 - q)) * ‖v - fixedPointMap Φ hc t‖ * (1 - q ^ k) / (1 - q) := by
  have hq : 0 < 1 - (q : ℝ) := sub_pos.mpr (hc t).1
  set M := L / (1 - (q : ℝ))
  set δ := ‖v - fixedPointMap Φ hc t‖
  set S := ∑ i ∈ range k, (q : ℝ) ^ i
  have hD : ‖fderiv 𝕜 (fixedPointMap Φ hc) t‖ ≤ M :=
    (norm_fderiv_fixedPointMap_le hc hΦ).trans (div_le_div_of_nonneg_right hL hq.le)
  have hM : 0 ≤ M := (norm_nonneg _).trans hD
  have hS : S = (1 - (q : ℝ) ^ k) / (1 - q) := by
    rw [eq_div_iff hq.ne', geom_sum_mul_neg]
  have hpert : ‖spatialFDeriv (𝕜 := 𝕜) Φ v t - spatialFDeriv (𝕜 := 𝕜) Φ (fixedPointMap Φ hc t) t‖ *
      ‖fderiv 𝕜 (fixedPointMap Φ hc) t‖ ≤ ν₁ * δ * M :=
    (mul_le_mul_of_nonneg_left hD (norm_nonneg _)).trans (mul_le_mul_of_nonneg_right hν₁ hM)
  calc _ ≤ _ := norm_geom_sum_comp_sub_fderiv_fixedPointMap_le hc hΦ v k
    _ ≤ q ^ k * M + (ν₂ * δ + ν₁ * δ * M) * S := by
      gcongr
    _ = _ := by
      rw [hS]
      simp only [M]
      ring

end TauCeti
