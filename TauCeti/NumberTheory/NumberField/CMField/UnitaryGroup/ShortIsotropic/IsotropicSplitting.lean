/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.ShortIsotropic
import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.IsotropicSplitting.WittOrbit
import TauCeti.LinearAlgebra.Matrix.RowCol

/-!
# Short isotropic frame vectors at rational translates

Let `V` be a framed hermitian space over a CM field `E` and `D` an isotropic splitting of the form
of `V` along `p`, with isotropic frame `k`. If `g ∈ G(s)` has height `ht_V(g) > 1`, the space
`V · g` has an isotropic lattice vector of length `ht_V(g)⁻¹`
(`TauCeti.FramedHermitianSpace.exists_isotropic_vectorLength_eq_inv_height`), and Witt's theorem
carries it to any column `k_j` of the frame by a rational point. So `k_j` itself is a lattice vector
of length `ht_V(g)⁻¹` of `V · γ g` for a rational point `γ`.

## Main results

* `TauCeti.IsotropicSplitting.exists_k_col_mem_lattice_rationalEmbedding_mul`: for
  `ht_V(g) > 1` and every `j ∈ p` there is a rational point `γ` such that `k_j` lies in the lattice
  of `V · γ g`, with length `ht_V(g)⁻¹`.

## Attribution

Adapted from `New.SiegelWeil.exists_col_k_mem_latticeBall` in
`src/New/OneLift/FalseLifts/HyperbolicPlaneStep.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean). There the splitting is along one plane and the
conclusion is a bound on the length; here `p` is arbitrary and the length is computed.
-/

public section
noncomputable section

open Matrix NumberField

namespace TauCeti.IsotropicSplitting

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {n n₀ p : Type*} [Fintype n]
  [DecidableEq n] [Fintype n₀] [DecidableEq n₀] [Fintype p] [DecidableEq p] {s : n → ℤˣ}
  {V : FramedHermitianSpace E s} {A₀ : Matrix n₀ n₀ E} (D : IsotropicSplitting V.gram A₀ p)

/-- **The isotropic frame vectors are short at a rational translate**: if `g ∈ G(s)` has height
`ht_V(g) > 1`, then for every `j ∈ p` there is a rational point `γ` such that the column `k_j` of
the isotropic frame of `D` lies in the lattice of `V · γ g`, with length `ht_V(g)⁻¹`. -/
theorem exists_k_col_mem_lattice_rationalEmbedding_mul (j : p) {g : adelicUnitaryGroup E s}
    (hg : 1 < V.height g) :
    ∃ γ : unitaryGroupOf V.gram,
      D.k.col j ∈ (MulOpposite.op (V.rationalEmbedding γ * g) • V).lattice ∧
        (MulOpposite.op (V.rationalEmbedding γ * g) • V).vectorLength (D.k.col j) =
          (V.height g)⁻¹ := by
  obtain ⟨x, hx, hx0, hiso, hlen⟩ := V.exists_isotropic_vectorLength_eq_inv_height hg
  -- Witt's theorem: a rational point `γ` carries `k_j` to `x`.
  obtain ⟨γ, hγ⟩ := D.exists_mul_k_submatrix_eq
    (TauCeti.NumberField.IsCMField.exists_star_ne_self E)
    (X := replicateCol Unit x) ⟨fun _ ↦ j, fun _ _ _ ↦ Subsingleton.elim _ _⟩
    (mulVec_replicateCol_injective_iff.2 hx0)
    (conjTranspose_replicateCol_mul_mul_replicateCol_eq_zero_iff.2 hiso)
  have h_col : ((γ : GL n E) : Matrix n n E) *ᵥ D.k.col j = x := by
    funext i
    have h := congrFun (congrFun hγ i) ()
    simp only [Matrix.mul_apply, submatrix_apply, id_eq, replicateCol_apply] at h
    -- The embedding `Unit ↪ p` sends `()` to `j`.
    exact h
  have hk : D.k.col j = ((γ⁻¹ : unitaryGroupOf V.gram) : GL n E) *ᵥ x := by
    rw [← h_col, mulVec_mulVec, InvMemClass.coe_inv, Units.inv_mul, one_mulVec]
  set U := MulOpposite.op g • V
  refine ⟨γ⁻¹, ?_, ?_⟩
  · rw [← V.op_rationalEmbedding_smul_op_smul, hk]
    exact (U.mulVec_mem_lattice_smul_rationalEmbedding_iff γ⁻¹).2 hx
  · rw [← V.op_rationalEmbedding_smul_op_smul, hk, U.vectorLength_smul_rationalEmbedding_mulVec,
      hlen]

end TauCeti.IsotropicSplitting
