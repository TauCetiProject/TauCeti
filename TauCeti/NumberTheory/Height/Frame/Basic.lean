/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Frames with a prescribed set of vectors

A frame consists of linearly independent vectors in the set. Integral frames use the
set of vectors with integer coordinates.

## References

Both rational subspaces and families with centralizers use these frames to define heights.
For the nondivergence argument, see N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Module Submodule

namespace TauCeti

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
  {k : ℕ} {D : Set V} {W : Submodule K V} {v : Fin k → V} {x : V}

/-- A basis of a nonzero subspace whose vectors belong to a given set. -/
structure IsFrame (D : Set V) (W : Submodule K V) (v : Fin k → V) : Prop where
  /-- The frame is nonempty. -/
  pos : 0 < k
  /-- Each vector belongs to the specified set. -/
  mem : ∀ i, v i ∈ D
  /-- The vectors are linearly independent. -/
  independent : LinearIndependent K v
  /-- These vectors span the given subspace. -/
  span_eq : span K (range v) = W

namespace IsFrame

/-- Each vector of a frame belongs to the specified set and to the common span. -/
theorem mem_inter (h : IsFrame D W v) (i : Fin k) : v i ∈ D ∩ W := by
  rw [← h.span_eq]
  exact ⟨h.mem i, subset_span (mem_range_self i)⟩

/-- The dimension of a subspace equals the number of vectors in its frame. -/
theorem finrank_eq (h : IsFrame D W v) : finrank K W = k := by
  rw [← h.span_eq, finrank_span_eq_card h.independent, Fintype.card_fin]

/-- A subspace with a frame is nonzero. -/
theorem ne_bot (h : IsFrame D W v) : W ≠ ⊥ := by
  intro hW
  have hp := h.pos
  rw [← h.finrank_eq, hW, finrank_bot] at hp
  exact lt_irrefl _ hp

/-- A frame has at most as many vectors as the ambient dimension. -/
theorem le_card {ι : Type*} [Fintype ι] {D : Set (ι → K)} {W : Submodule K (ι → K)}
    {v : Fin k → ι → K} (h : IsFrame D W v) : k ≤ Fintype.card ι := by
  rw [← h.finrank_eq, ← finrank_pi K]
  exact W.finrank_le

/-- Each nonzero vector in `D` gives a frame for its span. -/
theorem singleton (hx : x ∈ D) (hne : x ≠ 0) : IsFrame D (K ∙ x) (fun _ : Fin 1 ↦ x) :=
  ⟨zero_lt_one, fun _ ↦ hx, linearIndependent_unique_iff.mpr hne, by simp⟩

/-- A vector of `D` outside the subspace extends its frame to the larger span. -/
theorem cons (h : IsFrame D W v) (hx : x ∈ D) (hne : ¬K ∙ x ≤ W) :
    IsFrame D (W ⊔ K ∙ x) (Fin.cons x v) := by
  refine ⟨Nat.succ_pos _, ?_, h.independent.finCons ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ j => exact h.mem j
  · rwa [h.span_eq, ← span_singleton_le_iff_mem]
  rw [Fin.range_cons, span_insert, h.span_eq, sup_comm]

end IsFrame

end TauCeti
