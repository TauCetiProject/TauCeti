/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Regularity of inversion on the set of invertible operators

Between Banach spaces the invertible operators form an open set on which inversion is smooth
(`ContinuousLinearMap.IsInvertible.contDiffAt_map_inverse`, and `ContDiffOn.clm_inverse` for
families of operators). Without completeness this set need not be open, but inversion is still
smooth within it: it is locally bounded there, and `A⁻¹ - B⁻¹ = A⁻¹ (B - A) B⁻¹`
(`ContinuousLinearMap.IsInvertible.inverse_sub_inverse`).

## Main results

* `ContinuousLinearMap.continuousOn_inverse`: inversion is continuous on the invertible operators.
* `ContinuousLinearMap.IsInvertible.hasFDerivWithinAt_inverse`: its derivative at `A` is
  `H ↦ -A⁻¹ H A⁻¹`.
* `ContinuousLinearMap.contDiffOn_inverse`: it is `C^n`, `n ≤ ∞`, on the invertible operators.
-/

public section

open Filter Set
open scoped Topology ContDiff

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Inversion is continuous on the set of invertible operators, also between incomplete spaces. -/
theorem continuousOn_inverse :
    ContinuousOn (inverse : (E →L[𝕜] F) → F →L[𝕜] E) {A | A.IsInvertible} := by
  intro B hB
  set c := ‖B.inverse‖
  have hlim (C : ℝ) :
      Tendsto (fun A : E →L[𝕜] F ↦ C * ‖A - B‖) (𝓝[{A | A.IsInvertible}] B) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds <| (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  -- Near `B` the inverses are bounded by `2 ‖B⁻¹‖`.
  have hbound {A : E →L[𝕜] F} (hA : A.IsInvertible) :
      ‖A.inverse - B.inverse‖ ≤ ‖A.inverse‖ * (c * ‖A - B‖) := by
    rw [hA.inverse_sub_inverse hB, norm_sub_rev A B, mul_comm c]
    exact (opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (hlim (2 * c * c))
  filter_upwards [self_mem_nhdsWithin, (hlim c).eventually (gt_mem_nhds (one_half_pos (α := ℝ)))]
    with A hA hAB
  have h₁ := hbound hA
  have h₂ : ‖A.inverse‖ ≤ 2 * c := by
    have h₃ := mul_le_mul_of_nonneg_left hAB.le (norm_nonneg A.inverse)
    have h₄ := norm_le_norm_sub_add A.inverse B.inverse
    linarith
  calc ‖A.inverse - B.inverse‖ ≤ ‖A.inverse‖ * (c * ‖A - B‖) := h₁
    _ ≤ 2 * c * (c * ‖A - B‖) := by gcongr
    _ = 2 * c * c * ‖A - B‖ := by ring

/-- Within the set of invertible operators, inversion has the derivative `H ↦ -B⁻¹ H B⁻¹` at `B`,
also between incomplete spaces. -/
theorem IsInvertible.hasFDerivWithinAt_inverse {B : E →L[𝕜] F} (hB : B.IsInvertible) :
    HasFDerivWithinAt (inverse : (E →L[𝕜] F) → F →L[𝕜] E)
      (-(compL 𝕜 F F E B.inverse ∘L (compL 𝕜 F E F).flip B.inverse)) {A | A.IsInvertible} B := by
  refine .of_isLittleO (Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_)
  have hlim : Tendsto (fun A : E →L[𝕜] F ↦ ‖A.inverse - B.inverse‖ * ‖B.inverse‖)
      (𝓝[{A | A.IsInvertible}] B) (𝓝 0) := by
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 (continuousOn_inverse B hB)).mul_const
      ‖B.inverse‖)
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with A hA hAε
  have heq : A.inverse - B.inverse -
      (-(compL 𝕜 F F E B.inverse ∘L (compL 𝕜 F E F).flip B.inverse)) (A - B) =
      -((A.inverse - B.inverse) ∘L (A - B) ∘L B.inverse) := by
    ext x
    have hx := DFunLike.congr_fun (hA.inverse_sub_inverse hB) x
    simp only [sub_apply, neg_apply, comp_apply, compL_apply, flip_apply, map_sub] at hx ⊢
    rw [hx]
    abel
  rw [heq, norm_neg]
  calc ‖(A.inverse - B.inverse) ∘L (A - B) ∘L B.inverse‖
      ≤ ‖A.inverse - B.inverse‖ * (‖A - B‖ * ‖B.inverse‖) :=
        (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
    _ = ‖A.inverse - B.inverse‖ * ‖B.inverse‖ * ‖A - B‖ := by ring
    _ ≤ ε * ‖A - B‖ := by gcongr

/-- **Inversion is smooth on the set of invertible operators**, also between incomplete spaces,
where this set need not be open. -/
theorem contDiffOn_inverse {n : ℕ∞} :
    ContDiffOn 𝕜 n (inverse : (E →L[𝕜] F) → F →L[𝕜] E) {A | A.IsInvertible} := by
  suffices h : ∀ m : ℕ, ContDiffOn 𝕜 m (inverse : (E →L[𝕜] F) → F →L[𝕜] E) {A | A.IsInvertible} from
    contDiffOn_iff_forall_nat_le.2 fun m _ ↦ h m
  intro m
  induction m with
  | zero => exact contDiffOn_zero.2 continuousOn_inverse
  | succ m ih =>
    -- The normed spaces are given explicitly: unification does not find them.
    have h₁ : ContDiffOn 𝕜 m (fun A : E →L[𝕜] F ↦ compL 𝕜 F F E A.inverse) {A | A.IsInvertible} :=
      ContDiff.comp_contDiffOn (g := fun B ↦ compL 𝕜 F F E B) (ContinuousLinearMap.contDiff (𝕜 := 𝕜)
        (E := F →L[𝕜] E) (F := (F →L[𝕜] F) →L[𝕜] F →L[𝕜] E) (compL 𝕜 F F E)) ih
    have h₂ : ContDiffOn 𝕜 m (fun A : E →L[𝕜] F ↦ (compL 𝕜 F E F).flip A.inverse)
        {A | A.IsInvertible} :=
      ContDiff.comp_contDiffOn (g := fun B ↦ (compL 𝕜 F E F).flip B) (ContinuousLinearMap.contDiff
        (𝕜 := 𝕜) (E := F →L[𝕜] E) (F := (E →L[𝕜] F) →L[𝕜] F →L[𝕜] F) (compL 𝕜 F E F).flip) ih
    push_cast
    refine (contDiffOn_succ_iff_hasFDerivWithinAt (by simp)).2 fun B hB ↦
      ⟨{A | A.IsInvertible}, by rw [insert_eq_of_mem hB]; exact self_mem_nhdsWithin, by simp,
        fun A ↦ -(compL 𝕜 F F E A.inverse ∘L (compL 𝕜 F E F).flip A.inverse),
        fun A hA ↦ IsInvertible.hasFDerivWithinAt_inverse hA, (h₁.clm_comp h₂).neg⟩

end ContinuousLinearMap
