/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The Steinitz exchange lemma

Of two linearly independent subfamilies of one family of vectors over a division ring, the one with
fewer members extends by a member of the other (`LinearIndepOn.exists_insert_of_encard_lt`). The
subfamilies are indexed by sets, so the statement also applies to families that repeat vectors. It
is the augmentation axiom for the matroid of the linearly independent subfamilies.
-/

public section

open Set Submodule

/-- **Steinitz exchange**: a linearly independent subfamily with fewer members than a second one
extends by a member of the second. -/
theorem LinearIndepOn.exists_insert_of_encard_lt {K V ι : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {v : ι → V} {I J : Set ι} (hI : LinearIndepOn K v I) (hJ : LinearIndepOn K v J)
    (hlt : I.encard < J.encard) : ∃ i ∈ J \ I, LinearIndepOn K v (insert i I) := by
  by_contra! hcon
  -- Otherwise the second subfamily lies in the span of the first, whose dimension is too small.
  have hle : span K (v '' J) ≤ span K (v '' I) := by
    refine span_le.2 (image_subset_iff.2 fun i hi ↦ hI.mem_span_iff.2 fun hins ↦ ?_)
    exact of_not_not fun hiI ↦ hcon i ⟨hi, hiI⟩ hins
  refine hlt.not_ge ?_
  rw [← toENat_rank_span_set hI, ← toENat_rank_span_set hJ]
  exact OrderHomClass.mono Cardinal.toENat (rank_mono hle)
