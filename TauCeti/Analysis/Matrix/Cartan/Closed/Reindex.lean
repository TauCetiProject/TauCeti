/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Cartan.Closed.Basic
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Basic
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# The Hermitian part of the Lie algebra of a reindexed matrix group

For a closed subgroup `H` of `GL n 𝕜` and an equivalence `e : n ≃ p` of index types, the image of
`H` under reindexing `Equiv.reindexGL e 𝕜 : GL n 𝕜 ≃* GL p 𝕜` is closed
(`Equiv.isClosed_map_reindexGL`). Reindexing commutes with the matrix exponential
(`Matrix.exp_reindex`) and preserves Hermitian matrices, so the Hermitian part
`Subgroup.hermitianLieSubmodule` of the Lie algebra of the reindexed group, the space `𝔭` of the
Cartan decomposition `Subgroup.cartanHomeomorphOfIsClosed`, consists of the reindexed Hermitian
matrices of the Lie algebra of `H`.
-/

public section

open Matrix

namespace Subgroup

variable {n p 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  {e : n ≃ p} {H : Subgroup (GL n 𝕜)}

/-- **The Hermitian part of the Lie algebra of a reindexed closed matrix group**: for `H` closed,
a matrix `X` lies in `𝔭` of the reindexed group exactly when reindexing it back gives an element
of `𝔭_H`. -/
theorem mem_hermitianLieSubmodule_map_reindexGL_iff (hH : IsClosed (H : Set (GL n 𝕜)))
    {X : Matrix p p 𝕜} :
    X ∈ (H.map (e.reindexGL 𝕜 : GL n 𝕜 →* GL p 𝕜)).hermitianLieSubmodule ↔
      reindex e.symm e.symm X ∈ H.hermitianLieSubmodule := by
  rw [mem_hermitianLieSubmodule_iff (Equiv.isClosed_map_reindexGL hH),
    mem_hermitianLieSubmodule_iff hH, isHermitian_reindex_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  -- an element `h` of the reindexed group corresponds to `e.symm.reindexGL 𝕜 h ∈ H`
  constructor
  · rintro ⟨h, hh, hhX⟩
    refine ⟨e.symm.reindexGL 𝕜 h, Equiv.mem_map_reindexGL_iff.1 hh, ?_⟩
    rw [Equiv.coe_reindexGL, hhX]
    simpa [reindex_apply, submatrix_smul] using (exp_reindex e.symm (t • X)).symm
  · rintro ⟨h, hh, hhX⟩
    refine ⟨e.reindexGL 𝕜 h, mem_map_of_mem _ hh, ?_⟩
    rw [Equiv.coe_reindexGL, hhX]
    simpa [reindex_apply, submatrix_smul] using (exp_reindex e (t • reindex e.symm e.symm X)).symm

end Subgroup
