/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
import TauCeti.Analysis.InnerProductSpace.Projection.OrthogonalVector

/-!
# Orthonormal sequences in infinite-dimensional subspaces

Let `S n` be a sequence of infinite-dimensional subspaces of an inner product space. Then there is
an orthonormal sequence `u` with `u n ∈ S n` for every `n`
(`TauCeti.exists_orthonormal_forall_mem_of_not_finiteDimensional`). The vectors are chosen one after
the other: an infinite-dimensional subspace contains a unit vector orthogonal to any given finite
set (`TauCeti.exists_mem_norm_eq_one_forall_inner_eq_zero`). No completeness is needed, and the
subspaces need not be closed or nested.
-/

public section

open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- **Orthonormal sequences in infinite-dimensional subspaces.** If every `S n` is an
infinite-dimensional subspace of an inner product space, there is an orthonormal sequence `u` with
`u n ∈ S n` for every `n`. -/
theorem exists_orthonormal_forall_mem_of_not_finiteDimensional {S : ℕ → Submodule 𝕜 E}
    (hS : ∀ n, ¬FiniteDimensional 𝕜 (S n)) :
    ∃ u : ℕ → E, Orthonormal 𝕜 u ∧ ∀ n, u n ∈ S n := by
  classical
  choose f hfS hf1 hf using fun n ↦ exists_mem_norm_eq_one_forall_inner_eq_zero (hS n)
  -- `t n` is the set of the first `n` vectors, and `f n (t n)` is the next one.
  let t : ℕ → Finset E := fun n ↦ n.rec ∅ fun n s ↦ insert (f n s) s
  have hmono : Monotone t := monotone_nat_of_le_succ fun n ↦ Finset.subset_insert _ _
  have hlt {m n : ℕ} (hmn : m < n) : ⟪f m (t m), f n (t n)⟫_𝕜 = 0 :=
    hf n (t n) _ (hmono (Nat.succ_le_of_lt hmn) (Finset.mem_insert_self _ _))
  refine ⟨fun n ↦ f n (t n), ⟨fun n ↦ hf1 n _, fun m n hmn ↦ ?_⟩, fun n ↦ hfS n _⟩
  rcases hmn.lt_or_gt with h | h
  · exact hlt h
  · exact inner_eq_zero_symm.1 (hlt h)

end TauCeti
