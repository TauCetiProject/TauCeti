/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
import Mathlib.Logic.Equiv.Fintype

/-!
# Conjugating coordinate projectors by permutation matrices

For a set `s` of coordinates, the coordinate projector `diagonal (s.indicator 1)` over a field has
rank the cardinality of `s`. Two coordinate projectors of equal rank are therefore conjugate by a
permutation matrix `permutationGL σ`
(`TauCeti.exists_permutationGL_inv_mul_diagonal_indicator_mul`).

## References

* This follows the conjugation of coordinate projectors in `New.exists_mem_iwasawaSet_semiconjBy`
  in `src/Lib/Adelic/TraceFormula/CoprimeFactors.lean` of the community Riemann hypothesis
  repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`,
  Apache 2.0, descended from grh-lean, https://github.com/lsernau/grh-lean).
-/

public section

open Matrix

namespace TauCeti

variable {F n : Type*} [Field F] [Fintype n] [DecidableEq n]

/-- Two coordinate projectors of equal rank are conjugate by a permutation matrix:
`P⁻¹ (diagonal (s.indicator 1)) P = diagonal (T.indicator 1)` for some `P = permutationGL σ`. -/
theorem exists_permutationGL_inv_mul_diagonal_indicator_mul {s T : Set n}
    (h : (diagonal (s.indicator 1) : Matrix n n F).rank =
      (diagonal (T.indicator 1) : Matrix n n F).rank) :
    ∃ σ : Equiv.Perm n, (((permutationGL σ)⁻¹ : GL n F) : Matrix n n F) *
      diagonal (s.indicator 1) * ((permutationGL σ : GL n F) : Matrix n n F) =
        diagonal (T.indicator 1) := by
  classical
  have h_card : T.toFinset.card = s.toFinset.card := by
    simpa [rank_diagonal, Set.indicator_apply, Fintype.card_subtype] using h.symm
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_map_finset_eq _ _ h_card
  have h_mem (i : n) : σ i ∈ s ↔ i ∈ T := by
    rw [← Set.mem_toFinset, ← hσ, Finset.mem_map_equiv, Equiv.symm_apply_apply, Set.mem_toFinset]
  refine ⟨σ, ?_⟩
  -- Conjugation by the permutation matrix relabels the coordinates along `σ`.
  simp only [← map_inv, permutationGL_coe, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, submatrix_submatrix, Function.comp_id, Function.id_comp,
    Equiv.Perm.inv_def, Equiv.symm_symm, submatrix_diagonal_equiv]
  refine congrArg diagonal (funext fun i ↦ ?_)
  simp [Set.indicator_apply, h_mem]

end TauCeti
