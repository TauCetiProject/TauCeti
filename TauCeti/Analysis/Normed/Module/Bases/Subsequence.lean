/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Bases.Block

/-!
# Subsequences of Schauder bases

Every strictly increasing subsequence of a Schauder basis is a Schauder basis of its
closed linear span. Its coordinate functionals are restrictions of the original coordinates,
and its initial projections agree with the original projections at the selected indices.
Consequently its basis constant is at most the original basis constant in a Banach space.

This is the single-vector case of `SchauderBasis.blockBasis`, with one selected vector in
each interval `[u i, u (i+1))`. It preserves conditional summation along initial segments, so it
does not require the original basis to be unconditional. The construction and projection
identities require no completeness assumption.

## References

* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, Chapter 1, basic sequences.
-/

public section

noncomputable section

open Set

namespace SchauderBasis

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  (b : SchauderBasis 𝕜 E) (u : ℕ → ℕ) (hu : StrictMono u)

/-- The basis of the closed span of a strictly increasing subsequence of a Schauder basis. -/
def subsequence :
    SchauderBasis 𝕜 (Submodule.span 𝕜 (range fun i ↦ b (u i))).topologicalClosure :=
  b.blockBasis (fun i ↦ b (u i)) u (fun i ↦ b.linearIndependent.ne_zero (u i))
    (fun i ↦ by rw [proj_apply_basis_mem, proj_apply_basis_mem]; simp [hu.lt_iff_lt])

/-- The vectors of the subsequence basis are the selected vectors. -/
@[simp]
theorem coe_subsequence_apply (i : ℕ) :
    (b.subsequence u hu i : E) = b (u i) := by
  rw [subsequence, coe_blockBasis_apply]

/-- The subsequence coordinates are the restrictions of the selected coordinates. -/
@[simp]
theorem subsequence_coord_apply
    (x : (Submodule.span 𝕜 (range fun i ↦ b (u i))).topologicalClosure) (i : ℕ) :
    (b.subsequence u hu).coord i x = b.coord (u i) (x : E) := by
  rw [subsequence]
  simpa [b.ortho] using (b.coord_eq_blockBasis_coord_mul _ _ _ _ i (u i)
    ⟨le_rfl, hu (Nat.lt_succ_self i)⟩ x).symm

/-- Initial projections of the subsequence basis are restrictions of the original projections
at the selected indices. -/
@[simp↓] -- Restrict the projection before `proj_apply` expands it into a sum.
theorem coe_subsequence_proj (n : ℕ)
    (x : (Submodule.span 𝕜 (range fun i ↦ b (u i))).topologicalClosure) :
    ((b.subsequence u hu).proj n x : E) = b.proj (u n) (x : E) := by
  rw [subsequence, coe_blockBasis_proj]

/-- Restricting an initial projection to the subsequence span cannot increase its norm. -/
theorem norm_subsequence_proj_le (n : ℕ) :
    ‖(b.subsequence u hu).proj n‖ ≤ ‖b.proj (u n)‖ := by
  rw [subsequence]
  exact b.norm_blockBasis_proj_le _ _ _ _ n

/-- The basis constant of a subsequence does not exceed the original basis constant. -/
theorem subsequence_nnnormProjBound_le [CompleteSpace E] :
    (b.subsequence u hu).nnNormProjBound ≤ b.nnNormProjBound := by
  rw [subsequence]
  exact b.blockBasis_nnNormProjBound_le _ _ _ _

end SchauderBasis
