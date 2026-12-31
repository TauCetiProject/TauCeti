/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.Remainder
public import TauCeti.Analysis.RoughPath.RoughIntegral.Basic
import TauCeti.Analysis.Convex.Topology
import TauCeti.Topology.MetricSpace.Holder

/-!
# Composition of controlled paths with smooth functions

Let `(Y, Y')` be controlled by an `α`-Hölder path `X` on `[0, T]`, `α ≥ 0`, and let
`φ : W → U` be differentiable with a Lipschitz derivative. Then the image path `φ ∘ Y` is again
controlled by `X`, with Gubinelli derivative `s ↦ Dφ(Y s) ∘ Y' s`. The remainder splits as
`Dφ(Y s) (Y t - Y s - Y' s (X t - X s))` plus the first-order Taylor remainder of `φ` at `Y s`,
which is at most `K ‖Y t - Y s‖²` for a `K`-Lipschitz derivative; both are `O(|t - s| ^ (2α))`
because `Y` is `α`-Hölder. The Gubinelli derivatives are bounded on `[0, T]`, so the new derivative
is again `α`-Hölder. A function with bounded second derivative has a Lipschitz derivative, which
gives the usual statement for `φ ∈ C_b²`. Only the values of `Dφ` on the segments between the points
of the path matter; for a continuous path, `α > 0`, they lie in a compact set, so a locally
Lipschitz derivative is enough, and `φ` may be any function of class `C²`, without bounds.

## Main results

* `TauCeti.IsControlled.comp_of_lipschitzOnWith_fderiv`: `(φ ∘ Y, Dφ(Y) ∘ Y')` is controlled by
  `X` when `Dφ` is Lipschitz on a set that contains the segments between the points of `Y`.
* `TauCeti.IsControlled.comp_of_locallyLipschitz_fderiv`: the same for `α > 0` and a differentiable
  `φ` with a locally Lipschitz derivative.
* `TauCeti.IsControlled.comp_of_lipschitzWith_fderiv`: `(φ ∘ Y, Dφ(Y) ∘ Y')` is controlled by `X`
  when `φ` is differentiable with a Lipschitz derivative.
* `TauCeti.IsControlled.comp`: the same for a twice differentiable `φ` whose second derivative is
  bounded.
* `TauCeti.exists_norm_comp_sub_le_of_locallyLipschitz`: a locally Lipschitz function of an
  `α`-Hölder path on `[0, T]`, `α > 0`, is `α`-Hölder.
* `TauCeti.exists_holderOnWith_of_exists_norm_sub_le`: a Hölder bound with a real constant gives
  Mathlib's `HolderOnWith`.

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

/-- A Hölder bound `‖f t - f s‖ ≤ C |t - s| ^ r` on a set of times, with a real constant `C`, gives
`HolderOnWith`. -/
theorem exists_holderOnWith_of_exists_norm_sub_le {E : Type*} [SeminormedAddCommGroup E]
    {f : ℝ → E} {S : Set ℝ} {r : ℝ≥0}
    (hf : ∃ C, ∀ s ∈ S, ∀ t ∈ S, ‖f t - f s‖ ≤ C * |t - s| ^ (r : ℝ)) :
    ∃ C : ℝ≥0, HolderOnWith C r f S := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C.toNNReal, HolderOnWith.of_dist_le fun s hs t ht ↦ ?_⟩
  rw [dist_eq_norm, Real.dist_eq]
  exact (hC t ht s hs).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal C) (Real.rpow_nonneg (abs_nonneg _) _))

/-- A locally Lipschitz function of an `α`-Hölder path on `[0, T]`, `α > 0`, is `α`-Hölder. -/
theorem exists_norm_comp_sub_le_of_locallyLipschitz {E G : Type*} [SeminormedAddCommGroup E]
    [SeminormedAddCommGroup G] {α T : ℝ} (hα : 0 < α) {f : ℝ → E}
    (hf : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖f t - f s‖ ≤ C * |t - s| ^ α)
    {φ : E → G} (hφ : LocallyLipschitz φ) :
    ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖φ (f t) - φ (f s)‖ ≤ C * |t - s| ^ α := by
  obtain ⟨C, hC⟩ := hf
  have hc : ContinuousOn f (Icc 0 T) :=
    continuousOn_of_norm_sub_le_mul_rpow hα fun s hs t ht ↦ hC s hs t ht
  obtain ⟨K, hK⟩ := (hφ.locallyLipschitzOn (s := f '' Icc 0 T)).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.image_of_continuousOn hc)
  refine ⟨K * C, fun s hs t ht ↦ ?_⟩
  rw [mul_assoc]
  exact (hK.norm_sub_le (mem_image_of_mem f ht) (mem_image_of_mem f hs)).trans
    (mul_le_mul_of_nonneg_left (hC s hs t ht) K.coe_nonneg)

/-- **Composition of a controlled path with a function with Lipschitz derivative near the path.**
If `(Y, Y')` is controlled by an `α`-Hölder path `X` on `[0, T]`, `α ≥ 0`, and `φ` is differentiable
with a Lipschitz derivative on a set that contains the segments between the points of `Y`, then
`φ ∘ Y` is controlled by `X` with Gubinelli derivative `s ↦ Dφ(Y s) ∘ Y' s`. -/
theorem IsControlled.comp_of_lipschitzOnWith_fderiv {α T : ℝ} (hα : 0 ≤ α) {X : ℝ → Vec d}
    {Y : ℝ → W} {Y' : ℝ → Vec d →L[ℝ] W} (hY : IsControlled α T X Y Y')
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α)
    {φ : W → U} {K : ℝ≥0} {S : Set W}
    (hS : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, segment ℝ (Y s) (Y t) ⊆ S)
    (hφ : ∀ y ∈ S, DifferentiableAt ℝ φ y) (hK : LipschitzOnWith K (fderiv ℝ φ) S) :
    IsControlled α T X (fun t ↦ φ (Y t)) fun s ↦ (fderiv ℝ φ (Y s)).comp (Y' s) := by
  obtain ⟨Cy, hCy⟩ := hY.exists_norm_sub_le hα hX
  obtain ⟨⟨Cd, hCd⟩, ⟨Cr, hCr⟩⟩ := hY
  -- The derivative of `φ` along `Y` is `α`-Hölder, so it is bounded on `[0, T]`, as is `Y'`.
  have hDY : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖fderiv ℝ φ (Y t) - fderiv ℝ φ (Y s)‖ ≤ K * Cy * |t - s| ^ α := fun s hs t ht ↦ by
    rw [mul_assoc]
    exact (hK.norm_sub_le (hS s hs t ht (right_mem_segment ℝ _ _))
      (hS s hs t ht (left_mem_segment ℝ _ _))).trans
        (mul_le_mul_of_nonneg_left (hCy s hs t ht) K.coe_nonneg)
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
        (φ (Y t) - φ (Y s) - fderiv ℝ φ (Y s) (Y t - Y s)) +
          fderiv ℝ φ (Y s) (Y t - Y s - Y' s (X t - X s)) := by
      simp only [ContinuousLinearMap.comp_apply, map_sub]
      abel
    have h₁ := hCy s hs t ht
    have h₂ := hCr s hs t ht
    have h₃ := (hK.mono (hS s hs t ht)).norm_sub_sub_fderiv_le (fun y hy ↦ hφ y (hS s hs t ht hy))
      (convex_segment _ _) (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)
    rw [hsplit]
    refine (norm_add_le _ _).trans ((add_le_add h₃ ((fderiv ℝ φ (Y s)).le_opNorm _)).trans ?_)
    calc K * ‖Y t - Y s‖ ^ 2 + ‖fderiv ℝ φ (Y s)‖ * ‖Y t - Y s - Y' s (X t - X s)‖
        ≤ K * (Cy * |t - s| ^ α) ^ 2 + D * (Cr * |t - s| ^ (2 * α)) := by
          have hD₀ := (norm_nonneg _).trans (hD s hs)
          gcongr
          exact hD s hs
      _ = (K * Cy ^ 2 + D * Cr) * |t - s| ^ (2 * α) := by
          rw [two_mul, Real.rpow_add_of_nonneg (abs_nonneg _) hα hα]; ring

/-- **Composition of a controlled path with a function with Lipschitz derivative.** If `(Y, Y')`
is controlled by an `α`-Hölder path `X` on `[0, T]`, `α ≥ 0`, and `φ` is differentiable with a
Lipschitz derivative, then `φ ∘ Y` is controlled by `X` with Gubinelli derivative
`s ↦ Dφ(Y s) ∘ Y' s`. -/
theorem IsControlled.comp_of_lipschitzWith_fderiv {α T : ℝ} (hα : 0 ≤ α) {X : ℝ → Vec d}
    {Y : ℝ → W} {Y' : ℝ → Vec d →L[ℝ] W} (hY : IsControlled α T X Y Y')
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α)
    {φ : W → U} {K : ℝ≥0} (hφ : Differentiable ℝ φ) (hK : LipschitzWith K (fderiv ℝ φ)) :
    IsControlled α T X (fun t ↦ φ (Y t)) fun s ↦ (fderiv ℝ φ (Y s)).comp (Y' s) :=
  hY.comp_of_lipschitzOnWith_fderiv hα hX (fun _ _ _ _ ↦ subset_univ _) (fun y _ ↦ hφ y)
    hK.lipschitzOnWith

/-- **Composition of a controlled path with a function with locally Lipschitz derivative**, for
example of class `C²`. If `(Y, Y')` is controlled by an `α`-Hölder path `X` on `[0, T]`, `α > 0`,
and `φ` is differentiable with a locally Lipschitz derivative, then `φ ∘ Y` is controlled by `X`
with Gubinelli derivative `s ↦ Dφ(Y s) ∘ Y' s`. -/
theorem IsControlled.comp_of_locallyLipschitz_fderiv {α T : ℝ} (hα : 0 < α) {X : ℝ → Vec d}
    {Y : ℝ → W} {Y' : ℝ → Vec d →L[ℝ] W} (hY : IsControlled α T X Y Y')
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α)
    {φ : W → U} (hφ : Differentiable ℝ φ) (hφ' : LocallyLipschitz (fderiv ℝ φ)) :
    IsControlled α T X (fun t ↦ φ (Y t)) fun s ↦ (fderiv ℝ φ (Y s)).comp (Y' s) := by
  obtain ⟨C, hC⟩ := hY.exists_norm_sub_le hα.le hX
  have hc := isCompact_Icc.image_of_continuousOn
    (continuousOn_of_norm_sub_le_mul_rpow hα fun s hs t ht ↦ hC s hs t ht)
  obtain ⟨K, hK⟩ := hφ'.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hc.convexJoin (𝕜 := ℝ) hc)
  exact hY.comp_of_lipschitzOnWith_fderiv hα.le hX (fun s hs t ht ↦
    segment_subset_convexJoin (mem_image_of_mem Y hs) (mem_image_of_mem Y ht)) (fun y _ ↦ hφ y) hK

/-- **Composition of a controlled path with a `C_b²` function.** If `(Y, Y')` is controlled by an
`α`-Hölder path `X` on `[0, T]`, `α ≥ 0`, and `φ` is twice differentiable with second derivative
bounded by `M`, then `φ ∘ Y` is controlled by `X` with Gubinelli derivative
`s ↦ Dφ(Y s) ∘ Y' s`. -/
theorem IsControlled.comp {α T M : ℝ} (hα : 0 ≤ α) {X : ℝ → Vec d} {Y : ℝ → W}
    {Y' : ℝ → Vec d →L[ℝ] W} (hY : IsControlled α T X Y Y')
    (hX : ∃ C, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ‖X t - X s‖ ≤ C * |t - s| ^ α)
    {φ : W → U} (hφ : Differentiable ℝ φ) (hφ' : Differentiable ℝ (fderiv ℝ φ))
    (hφb : ∀ y, ‖iteratedFDeriv ℝ 2 φ y‖ ≤ M) :
    IsControlled α T X (fun t ↦ φ (Y t)) fun s ↦ (fderiv ℝ φ (Y s)).comp (Y' s) :=
  hY.comp_of_lipschitzWith_fderiv hα hX hφ
    (TauCeti.lipschitzWith_fderiv_of_norm_iteratedFDeriv_le hφ' hφb)

end TauCeti
