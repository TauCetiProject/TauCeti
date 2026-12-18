/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Remainder
public import TauCeti.Analysis.RoughPath.RoughIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Composition of controlled paths with smooth functions

Let `(Y, Y')` be controlled by an `α`-Hölder path `X` on `[0, T]`, `α ≥ 0`, and let
`φ : W → U` be differentiable with a Lipschitz derivative. Then the image path `φ ∘ Y` is again
controlled by `X`, with Gubinelli derivative `s ↦ Dφ(Y s) ∘ Y' s`. The remainder splits as
`Dφ(Y s) (Y t - Y s - Y' s (X t - X s))` plus the first-order Taylor remainder of `φ` at `Y s`,
which is at most `K ‖Y t - Y s‖²` for a `K`-Lipschitz derivative; both are `O(|t - s| ^ (2α))`
because `Y` is `α`-Hölder. The Gubinelli derivatives are bounded on `[0, T]`, so the new derivative
is again `α`-Hölder. A function with bounded second derivative has a Lipschitz derivative, which
gives the usual statement for `φ ∈ C_b²`.

## Main results

* `TauCeti.IsControlled.comp_of_lipschitzWith`: `(φ ∘ Y, Dφ(Y) ∘ Y')` is controlled by `X` when `φ`
  is differentiable with a Lipschitz derivative.
* `TauCeti.IsControlled.comp`: the same for a twice differentiable `φ` whose second derivative is
  bounded.

## References

* P. K. Friz and M. Hairer, *A Course on Rough Paths, with an Introduction to Regularity
  Structures*, 2nd ed., Universitext, Springer, 2020, Lemma 7.3, p. 121.
-/

public section

open Set
open scoped NNReal

namespace TauCeti

open RoughPath

variable {d : ℕ} {W U : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Composition of a controlled path with a function with Lipschitz derivative.** If `(Y, Y')`
is controlled by an `α`-Hölder path `X` on `[0, T]`, `α ≥ 0`, and `φ` is differentiable with a
Lipschitz derivative, then `φ ∘ Y` is controlled by `X` with Gubinelli derivative
`s ↦ Dφ(Y s) ∘ Y' s`. -/
theorem IsControlled.comp_of_lipschitzWith {α T : ℝ} (hα : 0 ≤ α) {X : ℝ → Vec d}
    {Y : ℝ → W} {Y' : ℝ → Vec d →L[ℝ] W} (hY : IsControlled α T X Y Y')
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α)
    {φ : W → U} {K : ℝ≥0} (hφ : Differentiable ℝ φ) (hK : LipschitzWith K (fderiv ℝ φ)) :
    IsControlled α T X (fun t ↦ φ (Y t)) fun s ↦ (fderiv ℝ φ (Y s)).comp (Y' s) := by
  obtain ⟨Cy, hCy⟩ := hY.exists_norm_sub_le hα hX
  obtain ⟨⟨Cd, hCd⟩, ⟨Cr, hCr⟩⟩ := hY
  -- The derivative of `φ` along `Y` is `α`-Hölder, so it is bounded on `[0, T]`, as is `Y'`.
  have hDY : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖fderiv ℝ φ (Y t) - fderiv ℝ φ (Y s)‖ ≤ K * Cy * |t - s| ^ α := fun s hs t ht ↦ by
    rw [mul_assoc]
    exact (hK.norm_sub_le _ _).trans (mul_le_mul_of_nonneg_left (hCy s hs t ht) K.coe_nonneg)
  obtain ⟨B, hB⟩ : ∃ B, ∀ s ∈ Icc 0 T, ‖Y' s‖ ≤ B :=
    ⟨_, fun s hs ↦ norm_le_norm_zero_add_mul_rpow_of_holder hα hCd hs⟩
  obtain ⟨D, hD⟩ : ∃ D, ∀ s ∈ Icc 0 T, ‖fderiv ℝ φ (Y s)‖ ≤ D :=
    ⟨_, fun s hs ↦ norm_le_norm_zero_add_mul_rpow_of_holder (f := (fderiv ℝ φ <| Y ·)) hα hDY hs⟩
  refine ⟨⟨K * Cy * B + D * Cd, fun s hs t ht ↦ ?_⟩, ⟨K * Cy ^ 2 + D * Cr, fun s hs t ht ↦ ?_⟩⟩
  · have hsplit : (fderiv ℝ φ (Y t)).comp (Y' t) - (fderiv ℝ φ (Y s)).comp (Y' s) =
        (fderiv ℝ φ (Y t) - fderiv ℝ φ (Y s)).comp (Y' t) +
          (fderiv ℝ φ (Y s)).comp (Y' t - Y' s) := by
      rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
      abel
    have h₁ := hDY s hs t ht
    have h₂ := hCd s hs t ht
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
      (ContinuousLinearMap.opNorm_comp_le _ _)).trans ?_)
    calc ‖fderiv ℝ φ (Y t) - fderiv ℝ φ (Y s)‖ * ‖Y' t‖ + ‖fderiv ℝ φ (Y s)‖ * ‖Y' t - Y' s‖
        ≤ K * Cy * |t - s| ^ α * B + D * (Cd * |t - s| ^ α) := by
          gcongr
          · exact (norm_nonneg _).trans h₁
          · exact hB t ht
          · exact (norm_nonneg _).trans (hD s hs)
          · exact hD s hs
      _ = (K * Cy * B + D * Cd) * |t - s| ^ α := by ring
  · have hsplit : φ (Y t) - φ (Y s) - (fderiv ℝ φ (Y s)).comp (Y' s) (X t - X s) =
        (φ (Y s + (Y t - Y s)) - φ (Y s) - fderiv ℝ φ (Y s) (Y t - Y s)) +
          fderiv ℝ φ (Y s) (Y t - Y s - Y' s (X t - X s)) := by
      rw [add_sub_cancel]
      simp only [ContinuousLinearMap.comp_apply, map_sub]
      abel
    have h₁ := hCy s hs t ht
    have h₂ := hCr s hs t ht
    have hn : 0 ≤ Cy * |t - s| ^ α := (norm_nonneg _).trans h₁
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add (hK.norm_add_sub_sub_fderiv_le hφ _ _)
      ((fderiv ℝ φ (Y s)).le_opNorm _)).trans ?_)
    calc K * ‖Y t - Y s‖ * ‖Y t - Y s‖ + ‖fderiv ℝ φ (Y s)‖ * ‖Y t - Y s - Y' s (X t - X s)‖
        ≤ K * (Cy * |t - s| ^ α) * (Cy * |t - s| ^ α) + D * (Cr * |t - s| ^ (2 * α)) := by
          have hD₀ := (norm_nonneg _).trans (hD s hs)
          gcongr
          exact hD s hs
      _ = (K * Cy ^ 2 + D * Cr) * |t - s| ^ (2 * α) := by
          rw [two_mul, Real.rpow_add_of_nonneg (abs_nonneg _) hα hα]; ring

/-- **Composition of a controlled path with a `C_b²` function.** If `(Y, Y')` is controlled by an
`α`-Hölder path `X` on `[0, T]`, `α ≥ 0`, and `φ` is twice differentiable with second derivative
bounded by `M`, then `φ ∘ Y` is controlled by `X` with Gubinelli derivative
`s ↦ Dφ(Y s) ∘ Y' s`. -/
theorem IsControlled.comp {α T M : ℝ} (hα : 0 ≤ α) {X : ℝ → Vec d} {Y : ℝ → W}
    {Y' : ℝ → Vec d →L[ℝ] W} (hY : IsControlled α T X Y Y')
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α)
    {φ : W → U} (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (fderiv ℝ φ))
    (hφb : ∀ y, ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M) :
    IsControlled α T X (fun t ↦ φ (Y t)) fun s ↦ (fderiv ℝ φ (Y s)).comp (Y' s) := by
  refine hY.comp_of_lipschitzWith hα hX hφ (K := M.toNNReal)
    (lipschitzWith_of_nnNorm_fderiv_le hφ' fun y ↦ ?_)
  -- The second derivative `D(Dφ)` and `iteratedFDeriv ℝ 2 φ` have the same norm.
  rw [← NNReal.coe_le_coe, coe_nnNorm, ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  exact (hφb y).trans (Real.le_coe_toNNReal M)

end TauCeti
