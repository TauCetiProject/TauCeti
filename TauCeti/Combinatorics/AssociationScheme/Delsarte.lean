/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Combinatorics.AssociationScheme.Idempotents
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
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
  have hv (i j : Fin (d + 1)) (hij : i ≠ j) : ⟪adjMat rel i, adjMat rel j⟫ = 0 := by
    rw [inner_adjMat_adjMat, ite_eq_right hij]
  rw [(bmAlgebra rel).starProjection_eq_sum_of_pairwise_orthogonal hv
    (bmAlgebra_eq_span rel).symm]
  simp only [inner_adjMat_adjMat, ite_true]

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
  have hM (i : Fin (d + 1)) : ⟪E i, M⟫ = (E i * M).trace := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hE.transpose_eq_self h]
  have hv (i j : Fin (d + 1)) (hij : i ≠ j) : ⟪E i, E j⟫ = 0 := by
    rw [hinner, ite_eq_right hij]
  rw [(bmAlgebra rel).starProjection_eq_sum_of_pairwise_orthogonal hv
    hE.span_eq_bmAlgebra]
  simp only [hM, hinner, ite_true]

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
