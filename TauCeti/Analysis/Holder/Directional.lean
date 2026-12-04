/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Otis Chodosh, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.CompLinear
public import TauCeti.Analysis.Holder.Jet.Bounds

/-!
# Reconstructing Hölder jets from directional derivatives

A finite family of directions with a continuous linear decomposition of each vector controls
an entire derivative field through its directional derivatives. Such a decomposition includes
coordinates in a finite basis and does not require the directions to be independent.
-/

public section

open scoped NNReal

namespace TauCeti

variable {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- Hölder bounds for the top derivatives of a finite family of directional derivatives
bound the next derivative, weighted by the norms of the coordinate covectors. -/
theorem holderOnWith_iteratedFDeriv_succ_of_fderiv_apply
    (v : ι → E) (ℓ : ι → E →L[ℝ] ℝ) (hspan : ∀ w, ∑ i, ℓ i w • v i = w)
    {f : E → F} {s : Set E} {k : ℕ} {α : ℝ≥0} {C : ι → ℝ≥0}
    (hf : ∀ i, ∀ x ∈ s, ContDiffAt ℝ k (fun y ↦ fderiv ℝ f y (v i)) x)
    (hH : ∀ i, HolderOnWith (C i) α
      (iteratedFDeriv ℝ k (fun x ↦ fderiv ℝ f x (v i))) s) :
    HolderOnWith (∑ i, ‖ℓ i‖₊ * C i) α (iteratedFDeriv ℝ (k + 1) f) s := by
  let B (i : ι) : F →L[ℝ] E →L[ℝ] F := StrongDual.smulRightL ℝ E F (ℓ i)
  have heq : (fun x ↦ ∑ i, B i (fderiv ℝ f x (v i))) = fderiv ℝ f := by
    funext x
    apply ContinuousLinearMap.ext
    intro w
    simpa only [B, map_smul, map_sum, _root_.sum_apply,
      ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply] using
      congrArg (fderiv ℝ f x) (hspan w)
  have h := holderOnWith_iteratedFDeriv_sum_comp_left B
    (g := fun i x ↦ fderiv ℝ f x (v i)) (s := s) (n := k) (C := C) (α := α) hf hH
  rw [heq] at h
  refine holderOnWith_iteratedFDeriv_succ_iff.mpr (h.mono_const ?_)
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ zero_le
  have hB : ‖B i‖ ≤ ‖ℓ i‖ := by
    refine (B i).opNorm_le_bound (norm_nonneg _) fun z ↦ ?_
    refine ((B i) z).opNorm_le_bound (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun w ↦ ?_
    simp only [B, ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearMap.smulRight_apply,
      norm_smul]
    calc
      _ ≤ (‖ℓ i‖ * ‖w‖) * ‖z‖ :=
        mul_le_mul_of_nonneg_right ((ℓ i).le_opNorm w) (norm_nonneg z)
      _ = _ := by ring
  exact NNReal.coe_le_coe.mp hB

end TauCeti
