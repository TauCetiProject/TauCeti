/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic
public import TauCeti.Topology.Algebra.Module.Alternating.Basic

/-!
# Norm bound and normalization of alternatization

Mathlib's `ContinuousMultilinearMap.alternatization` is the signed permutation sum, bundled as a
continuous linear map in `ContinuousMultilinearMap.alternatizationL`. Here it gets its factorial
norm bound (`ContinuousMultilinearMap.norm_alternatization_le`). Its value on alternating maps is
given by the factorial identity in `TauCeti.Topology.Algebra.Module.Alternating.Basic`. Dividing by
the factorial gives a retraction onto alternating maps when the factorial is nonzero in the scalar
field (`ContinuousAlternatingMap.inv_factorial_smul_alternatizationL`), useful for transporting
smoothness from multilinear maps.

The construction uses Yury Kudryashov's alternatization in
`Mathlib.Topology.Algebra.Module.Alternating.Basic`.
-/

public section

noncomputable section

namespace ContinuousMultilinearMap

variable {𝕜 E F ι : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype ι] [DecidableEq ι]

/-- The norm of the signed permutation sum is at most the arity factorial times `‖f‖`. -/
theorem norm_alternatization_le
    (f : ContinuousMultilinearMap 𝕜 (fun _ : ι ↦ E) F) :
    ‖ContinuousMultilinearMap.alternatization f‖ ≤ (Fintype.card ι).factorial * ‖f‖ := by
  rw [← ContinuousAlternatingMap.norm_toContinuousMultilinearMap]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  -- An alternating map and its underlying multilinear map have the same evaluation
  -- by definition. Expose alternatization itself to use its signed-sum formula.
  change ‖ContinuousMultilinearMap.alternatization f m‖ ≤ _
  rw [ContinuousMultilinearMap.alternatization_apply_apply]
  calc
    _ ≤ ∑ σ : Equiv.Perm ι, ‖Equiv.Perm.sign σ • f (m ∘ σ)‖ := norm_sum_le _ _
    _ = ∑ σ : Equiv.Perm ι, ‖f (m ∘ σ)‖ := by simp only [norm_units_zsmul]
    _ ≤ ∑ _σ : Equiv.Perm ι, ‖f‖ * ∏ i, ‖m i‖ := by
      apply Finset.sum_le_sum
      intro σ _
      simpa only [Function.comp_apply, Equiv.prod_comp σ (fun i ↦ ‖m i‖)] using
        f.le_opNorm (m ∘ σ)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, nsmul_eq_mul,
        mul_assoc]

end ContinuousMultilinearMap

section Normalized

variable {𝕜 E F ι : Type*} [NormedField 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [ContinuousConstSMul 𝕜 F] [Fintype ι] [DecidableEq ι]

/-- Normalized alternatization recovers an alternating map when the arity factorial
is nonzero in the scalar field. -/
theorem ContinuousAlternatingMap.inv_factorial_smul_alternatizationL
    [NeZero ((Fintype.card ι).factorial : 𝕜)] (φ : E [⋀^ι]→L[𝕜] F) :
    ((Fintype.card ι).factorial : 𝕜)⁻¹ •
      ContinuousMultilinearMap.alternatizationL φ.toContinuousMultilinearMap = φ := by
  have h : ContinuousMultilinearMap.alternatizationL φ.toContinuousMultilinearMap =
      ContinuousMultilinearMap.alternatization φ.toContinuousMultilinearMap := by
    ext v
    rw [ContinuousMultilinearMap.alternatizationL_apply,
      ContinuousMultilinearMap.alternatization_apply_apply]
  rw [h, ContinuousAlternatingMap.alternatization_toContinuousMultilinearMap,
    ← Nat.cast_smul_eq_nsmul 𝕜, inv_smul_smul₀ (NeZero.ne ((Fintype.card ι).factorial : 𝕜))]

end Normalized
