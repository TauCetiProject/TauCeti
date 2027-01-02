/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.GradedModule.Coarsen

/-!
# The grading of a module concentrated in one degree

Every module has, for each index `i₀`, the internal grading with the whole module in degree `i₀`
and zero in every other degree. It is the coarsening of `TauCeti.trivialGrading` along the constant
map with value `i₀`. For `i₀ = 0` in `ℤ` its pieces are those of `TauCeti.trivialGrading`.

## Main definitions

* `TauCeti.InternalGrading.concentrated`: the grading with the whole module in one degree.

## Main results

* `TauCeti.InternalGrading.concentrated_piece_self`,
  `TauCeti.InternalGrading.concentrated_piece_of_ne`: the pieces of this grading.
* `TauCeti.InternalGrading.coe_decompose_concentrated`: the homogeneous components.
* `TauCeti.InternalGrading.instGradedMulConcentratedPiece`: a multiplication respects the grading
  concentrated in degree `0`.
-/

public section

namespace TauCeti

namespace InternalGrading

variable (R M : Type*) {ι : Type*} [Semiring R] [AddCommMonoid M] [Module R M] [DecidableEq ι]

/-- The grading of a module with every element in degree `i₀`. -/
noncomputable def concentrated (i₀ : ι) : InternalGrading R M ι :=
  (ofDecomposition (trivialGrading R M)).coarsen fun _ => i₀

/-- The piece of degree `i₀` is the whole module. -/
@[simp]
theorem concentrated_piece_self (i₀ : ι) : (concentrated R M i₀).piece i₀ = ⊤ := by
  rw [concentrated, eq_top_iff, ← trivialGrading_zero R M]
  exact fun _ hx => mem_coarsen_of_mem _ (fun _ => i₀) (by rwa [ofDecomposition_piece])

/-- The pieces of degree different from `i₀` are zero. -/
theorem concentrated_piece_of_ne {i₀ i : ι} (h : i ≠ i₀) : (concentrated R M i₀).piece i = ⊥ := by
  rw [concentrated, coarsen_piece, eq_bot_iff, coarsenGrading_le_iff]
  exact fun _ hi => absurd hi.symm h

@[simp]
theorem mem_concentrated_piece {i₀ i : ι} {x : M} :
    x ∈ (concentrated R M i₀).piece i ↔ i = i₀ ∨ x = 0 := by
  by_cases h : i = i₀
  · simp [h]
  · simp [concentrated_piece_of_ne R M h, h]

/-- The component of degree `i₀` of an element is the element, and its other components are zero. -/
@[simp]
theorem coe_decompose_concentrated (i₀ i : ι) (x : M) :
    (DirectSum.decompose (concentrated R M i₀).piece x i : M) = if i = i₀ then x else 0 := by
  have hx : x ∈ (concentrated R M i₀).piece i₀ := by simp
  split_ifs with h
  · rw [h, DirectSum.decompose_of_mem_same _ hx]
  · exact DirectSum.decompose_of_mem_ne _ hx (Ne.symm h)

/-- A multiplication respects the grading with every element in degree `0`. -/
instance instGradedMulConcentratedPiece {A : Type*} [NonUnitalNonAssocSemiring A] [Module R A]
    [AddZeroClass ι] : SetLike.GradedMul (concentrated R A (0 : ι)).piece where
  mul_mem {i j x y} hx hy := by
    rw [mem_concentrated_piece] at hx hy ⊢
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl <;> simp
    · simp

/-- In degree `0` of `ℤ`, the concentrated grading is the trivial grading. -/
theorem concentrated_zero_piece : (concentrated R M (0 : ℤ)).piece = trivialGrading R M := by
  ext i x
  rw [mem_concentrated_piece, mem_trivialGrading_iff]

end InternalGrading

end TauCeti
