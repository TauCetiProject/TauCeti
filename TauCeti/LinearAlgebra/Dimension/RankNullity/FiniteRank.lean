/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.RankNullity

/-!
# Rank-nullity for quotients of finite-rank modules

`Submodule.finrank_quotient_add_finrank_of_rank_lt_aleph0` extends
`Submodule.finrank_quotient_add_finrank` to modules of finite rank. This applies, for
example, to a submodule of a finite free module over a non-Noetherian domain.
-/

public section

universe u

/-- Rank-nullity in natural numbers when the ambient rank is finite. In particular
this applies to submodules of finite free modules over a non-Noetherian domain,
where the submodule need not be finitely generated. -/
theorem Submodule.finrank_quotient_add_finrank_of_rank_lt_aleph0
    {R : Type*} [Ring R] [HasRankNullity.{u} R] {M : Type u} [AddCommGroup M] [Module R M]
    (N : Submodule R M) (h : Module.rank R M < Cardinal.aleph0) :
    Module.finrank R (M ⧸ N) + Module.finrank R N = Module.finrank R M := by
  have he := N.rank_quotient_add_rank
  obtain ⟨hq, hn⟩ := Cardinal.add_lt_aleph0_iff.mp (he.trans_lt h)
  unfold Module.finrank
  rw [← Cardinal.toNat_add hq hn, he]
