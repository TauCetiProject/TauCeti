/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-!
# Common orthonormal eigenbases

A family of commuting symmetric operators on a finite-dimensional real or complex inner
product space has a common eigenbasis indexed by any finite type of the right cardinality.
The direct sum of joint eigenspaces supplies the basis.

## Main result

* `LinearMap.IsSymmetric.exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute` gives the
  common eigenbasis and its eigenvalue for each operator.
-/

public section

open Function Module Module.End

namespace LinearMap.IsSymmetric

/-- A commuting family of symmetric operators on a finite-dimensional inner product space
admits a common orthonormal eigenbasis. The family can have any index type. -/
theorem exists_orthonormalBasis_apply_eq_smul_of_pairwise_commute
    {𝕜 E ι κ : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [Fintype κ] {T : ι → E →ₗ[𝕜] E}
    (hT : ∀ i, (T i).IsSymmetric) (hC : Pairwise (Commute on T))
    (hκ : Fintype.card κ = finrank 𝕜 E) :
    ∃ (b : OrthonormalBasis κ 𝕜 E) (μ : ι → κ → 𝕜), ∀ i j, T i (b j) = μ i j • b j := by
  classical
  let V : (ι → 𝕜) → Submodule 𝕜 E := fun χ => ⨅ i, eigenspace (T i) (χ i)
  have hV : DirectSum.IsInternal V := directSum_isInternal_of_pairwise_commute hT hC
  have hO := orthogonalFamily_iInf_eigenspaces hT
  let J := {χ : ι → 𝕜 // V χ ≠ ⊥}
  let _ : Fintype J := hV.submodule_iSupIndep.fintypeNeBotOfFiniteDimensional
  have hVJ : DirectSum.IsInternal fun χ : J => V χ := DirectSum.isInternal_ne_bot_iff.mpr hV
  have hOJ := hO.comp (Subtype.val_injective (p := fun χ => V χ ≠ ⊥))
  let b := hVJ.subordinateOrthonormalBasis rfl hOJ
  let χ : Fin (finrank 𝕜 E) → J := fun j => hVJ.subordinateOrthonormalBasisIndex rfl j hOJ
  let e : κ ≃ Fin (finrank 𝕜 E) := Fintype.equivFinOfCardEq hκ
  refine ⟨b.reindex e.symm, fun i j => (χ (e j)).val i, fun i j => ?_⟩
  have hmem := hVJ.subordinateOrthonormalBasis_subordinate rfl (e j) hOJ
  rw [OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  exact mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hmem i)

end LinearMap.IsSymmetric
