/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Order.Height
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Frames with a prescribed set of vectors

A frame consists of linearly independent vectors in the set. Integral frames use the
set of vectors with integer coordinates.

## References

Both rational subspaces and commuting families use these frames to define heights.
For the nondivergence argument, see N. A. Shah's thesis,
Theorem 1.12, pp. 8–9, and S. G. Dani and G. A. Margulis (1993), Theorem 6.1.
-/

public section

open Set Module Submodule

namespace TauCeti

variable {ι : Type*} {k : ℕ} {D : Set (ι → ℝ)}
  {W : Submodule ℝ (ι → ℝ)} {v : Fin k → ι → ℝ} {x : ι → ℝ}

/-- A basis of a nonzero real subspace whose vectors belong to a given set. -/
structure IsFrame (D : Set (ι → ℝ)) (W : Submodule ℝ (ι → ℝ)) (v : Fin k → ι → ℝ) : Prop where
  /-- The frame is nonempty. -/
  pos : 0 < k
  /-- Each vector belongs to the specified set. -/
  mem : ∀ i, v i ∈ D
  /-- The vectors are linearly independent. -/
  independent : LinearIndependent ℝ v
  /-- These vectors span the given subspace. -/
  span_eq : span ℝ (range v) = W

namespace IsFrame

/-- The dimension of a subspace equals the number of vectors in its frame. -/
theorem finrank_eq (h : IsFrame D W v) : finrank ℝ W = k := by
  rw [← h.span_eq, finrank_span_eq_card h.independent, Fintype.card_fin]

/-- A frame has at most as many vectors as the ambient dimension. -/
theorem le_card [Fintype ι] (h : IsFrame D W v) : k ≤ Fintype.card ι := by
  rw [← h.finrank_eq, ← finrank_pi ℝ]
  exact W.finrank_le

/-- Each nonzero vector in `D` gives a frame for its span. -/
theorem singleton (hx : x ∈ D) (hne : x ≠ 0) : IsFrame D (ℝ ∙ x) (fun _ : Fin 1 ↦ x) :=
  ⟨zero_lt_one, fun _ ↦ hx, linearIndependent_unique_iff.mpr hne, by simp⟩

/-- A vector of `D` outside the subspace extends its frame to the larger span. -/
theorem cons (h : IsFrame D W v) (hx : x ∈ D) (hne : ¬ℝ ∙ x ≤ W) :
    IsFrame D (W ⊔ ℝ ∙ x) (Fin.cons x v) := by
  refine ⟨Nat.succ_pos _, ?_, h.independent.finCons ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hx
    | succ j => exact h.mem j
  · rwa [h.span_eq, ← span_singleton_le_iff_mem]
  rw [Fin.range_cons, span_insert, h.span_eq, sup_comm]

/-- A strict chain of subspaces with nonempty frames has length at most the dimension. -/
theorem chainHeight_le [Fintype ι] (S : Set (Submodule ℝ (ι → ℝ)))
    (h : ∀ W ∈ S, ∃ n : ℕ, ∃ w : Fin n → ι → ℝ, IsFrame D W w) :
    S.chainHeight (· ≤ ·) ≤ Fintype.card ι := by
  have hcard : (Finset.Icc 1 (Fintype.card ι)).card = Fintype.card ι := by
    rw [Nat.card_Icc]
    omega
  conv_rhs => rw [← hcard]
  apply S.chainHeight_le_card_of_strictMonoOn (fun W ↦ finrank ℝ W)
  · exact fun _ _ _ _ h ↦ Submodule.finrank_lt_finrank_of_lt h
  intro W hW
  obtain ⟨_, v, hv⟩ := h W hW
  simp only [hv.finrank_eq]
  exact Finset.mem_Icc.mpr ⟨hv.pos, hv.le_card⟩

end IsFrame

end TauCeti
