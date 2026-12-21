/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Combinatorics.AssociationScheme.Idempotents
import Mathlib.Algebra.Order.Star.Real

/-!
# Frobenius projection onto the Bose–Mesner algebra

Using the adjacency matrices and valencies from `AssociationScheme.Basic` and the
inner product from `Matrix.frobeniusInnerProductSpace`,
`TauCeti.starProjection_bmAlgebra_eq_sum` computes the Frobenius orthogonal
projection onto `bmAlgebra`. The projection also has a primitive-idempotent expansion
and preserves positive semidefiniteness, as used in the clique–coclique bound
(Godsil, *Association Schemes*, Theorems 3.3.1 and 3.3.2).
-/

public section

noncomputable section

open Finset
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace TauCeti

variable {X : Type*} [Fintype X] {d : ℕ}

/-- The Frobenius inner products of `adjMat` are zero across distinct classes and equal to
`|X|` times the valency on the diagonal. -/
theorem inner_adjMat_adjMat (rel : X → X → Fin (d + 1)) (i j : Fin (d + 1)) :
    ⟪adjMat rel i, adjMat rel j⟫ =
      if i = j then (Fintype.card X : ℝ) * valency rel i else 0 := by
  classical
  rw [Matrix.frobenius_real_inner_eq_sum_mul,
    ← Fintype.sum_prod_type (fun p : X × X ↦ adjMat rel i p.1 p.2 * adjMat rel j p.1 p.2)]
  obtain rfl | hij := eq_or_ne i j
  · simp only [card_mul_valency, adjMat_apply, ite_zero_mul_ite_zero, and_self, mul_one,
      sum_boole, ite_true]
  · rw [ite_eq_right hij]
    refine sum_eq_zero fun p _ ↦ ?_
    simp only [adjMat_apply, ite_zero_mul_ite_zero]
    exact ite_eq_right fun h ↦ hij (h.1.symm.trans h.2)

/-- The Frobenius projection onto `bmAlgebra rel` in adjacency coordinates
(Godsil, *Association Schemes*, Theorem 3.2.1). This formula also holds for a class function
with empty classes, whose adjacency matrices vanish. -/
theorem starProjection_bmAlgebra_eq_sum (rel : X → X → Fin (d + 1))
    (M : Matrix X X ℝ) :
    (bmAlgebra rel).starProjection M =
      ∑ i, (⟪adjMat rel i, M⟫ / ((Fintype.card X : ℝ) * valency rel i)) • adjMat rel i := by
  classical
  let c (i : Fin (d + 1)) : ℝ :=
    ⟪adjMat rel i, M⟫ / ((Fintype.card X : ℝ) * valency rel i)
  have hc (i : Fin (d + 1)) :
      ⟪M, adjMat rel i⟫ = c i * ((Fintype.card X : ℝ) * valency rel i) := by
    by_cases h : (Fintype.card X : ℝ) * valency rel i = 0
    · have hi : adjMat rel i = 0 := inner_self_eq_zero.mp
        ((inner_adjMat_adjMat rel i i).trans ((ite_eq_left rfl).trans h))
      rw [hi, inner_zero_right, h, mul_zero]
    · rw [real_inner_comm (adjMat rel i) M]
      exact (div_mul_cancel₀ _ h).symm
  let P := ∑ j, c j • adjMat rel j
  have hgen (i : Fin (d + 1)) : ⟪M - P, adjMat rel i⟫ = 0 := by
    simp only [P, inner_sub_left, sum_inner, real_inner_smul_left, inner_adjMat_adjMat,
      mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true, hc, sub_self]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (v := P) ?_ ?_
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (adjMat_mem_bmAlgebra rel i)
  · intro N hN
    obtain ⟨a, rfl⟩ := (mem_bmAlgebra_iff_exists_sum rel).mp hN
    simp only [inner_sum, real_inner_smul_right, hgen, mul_zero, sum_const_zero]

/-- The Frobenius projection onto the Bose–Mesner algebra in primitive-idempotent coordinates. -/
theorem starProjection_bmAlgebra_eq_sum_idempotents [DecidableEq X]
    {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (M : Matrix X X ℝ) :
    (bmAlgebra rel).starProjection M =
      ∑ i, ((E i * M).trace / (E i).trace) • E i := by
  classical
  have hinner (j i : Fin (d + 1)) :
      ⟪E j, E i⟫ = if j = i then (E i).trace else 0 := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hE.transpose_eq_self h,
      hE.complete.toOrthogonalIdempotents.mul_eq]
    split_ifs with hij
    · subst j
      rfl
    · exact Matrix.trace_zero X ℝ
  have hM (i : Fin (d + 1)) : ⟪M, E i⟫ = (E i * M).trace := by
    rw [real_inner_comm, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hE.transpose_eq_self h]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hE.mem_bmAlgebra i)
  · intro N hN
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp
      (hE.span_eq_bmAlgebra.symm ▸ hN)
    have hgen (i : Fin (d + 1)) :
        ⟪M - ∑ j, ((E j * M).trace / (E j).trace) • E j, E i⟫ = 0 := by
      simp only [inner_sub_left, sum_inner, real_inner_smul_left, hinner, hM,
        mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true,
        div_mul_cancel₀ _ (hE.trace_ne_zero i), sub_self]
    simp only [inner_sum, real_inner_smul_right, hgen, mul_zero, sum_const_zero]

/-- Frobenius projection onto the Bose–Mesner algebra of an association scheme preserves
positive semidefiniteness. -/
theorem IsAssocScheme.posSemidef_starProjection_bmAlgebra
    {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {M : Matrix X X ℝ} (hM : M.PosSemidef) :
    ((bmAlgebra rel).starProjection M).PosSemidef := by
  classical
  obtain ⟨E, hE⟩ := h.exists_isPrimitiveIdempotents
  rw [starProjection_bmAlgebra_eq_sum_idempotents h hE]
  apply Matrix.posSemidef_sum
  intro i _
  apply (hE.posSemidef h i).smul
  apply div_nonneg _ (hE.posSemidef h i).trace_nonneg
  have htrace := (hM.mul_mul_conjTranspose_same (E i)).trace_nonneg
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hE.transpose_eq_self h,
    Matrix.trace_mul_cycle, (hE.complete.idem i).eq] at htrace

end TauCeti
