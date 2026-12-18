/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Alternating.Basic

/-!
# Norm bound of alternatization

Mathlib's `ContinuousMultilinearMap.alternatization` is the signed permutation sum, bundled as a
continuous linear map in `ContinuousMultilinearMap.alternatizationL`. Here it gets its factorial
norm bound (`ContinuousMultilinearMap.norm_alternatization_le`). Dividing the alternatization
of an alternating map's underlying multilinear map by the arity factorial recovers the original
map when that factorial is nonzero in the scalar field
(`ContinuousAlternatingMap.inv_factorial_smul_alternatization` in
`TauCeti.Topology.Algebra.Module.Alternating.Basic`).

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
