/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Frobenius
public import TauCeti.Combinatorics.AssociationScheme.Idempotents
import TauCeti.Combinatorics.AssociationScheme.InnerDistribution
import TauCeti.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Data.Matrix.DotProduct
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# Frobenius projection onto the Bose–Mesner algebra and the clique–coclique bound

Using the adjacency matrices and valencies from `AssociationScheme.Basic` and the
inner product from `Matrix.frobeniusInnerProductSpace`,
`TauCeti.starProjection_bmAlgebra_eq_sum` computes the Frobenius orthogonal
projection onto `bmAlgebra`. The projection also has a primitive-idempotent expansion
and preserves positive semidefiniteness.

For a set `R` of classes, an `R`-clique `C` (any two distinct points have class in `R`) and an
`R`-coclique `D` (no two distinct points do), let `y` and `x` be their characteristic vectors and
`N` the projection of `y yᵀ`. In adjacency coordinates only the diagonal class contributes to
`xᵀ N x`, which is `|C| |D| / |X|`; in idempotent coordinates every term is nonnegative and the
term of `E 0 = J / |X|` is `|C|² |D|² / |X|²`. Comparing the two gives the clique–coclique bound
`TauCeti.IsAssocScheme.card_mul_card_le`: `|C| · |D| ≤ |X|`.

## References

* C. Godsil, *Association Schemes*, lecture notes, University of Waterloo, 2010, Theorem 3.2.1,
  Theorems 3.3.1 and 3.3.2 and inequality (3.3.1).
* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, Theorem 11.3.3.
-/

public section

noncomputable section

open Finset Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

namespace TauCeti

variable {X : Type*} [Fintype X] {d : ℕ}

/-- The sum of the class sums is the sum of all matrix entries. -/
theorem sum_inner_adjMat (rel : X → X → Fin (d + 1)) (B : Matrix X X ℝ) :
    ∑ i, ⟪adjMat rel i, B⟫ = ∑ x, ∑ y, B x y := by
  rw [← sum_inner, sum_adjMat, frobenius_real_inner_eq_sum_mul]
  simp

/-- On a scheme the class sum of the diagonal class is the trace, since `A_0 = I`. -/
theorem IsAssocScheme.inner_adjMat_zero {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) (B : Matrix X X ℝ) : ⟪adjMat rel 0, B⟫ = B.trace := by
  classical
  rw [h.adjMat_zero, frobenius_inner_eq_trace_conjTranspose_mul, conjTranspose_one, one_mul]

/-- A matrix vanishing on a class has zero Frobenius pairing with its adjacency matrix. -/
theorem inner_adjMat_eq_zero_of_forall (rel : X → X → Fin (d + 1))
    (B : Matrix X X ℝ) (i : Fin (d + 1))
    (hB : ∀ x y, rel x y = i → B x y = 0) : ⟪adjMat rel i, B⟫ = 0 := by
  rw [frobenius_real_inner_eq_sum_mul, sum_adjMat_mul_of_eq rel (f := B) hB, mul_zero]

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
  refine div_nonneg ?_ (hE.posSemidef h i).trace_nonneg
  simpa using (hE.posSemidef h i).trace_conjTranspose_mul_mul_mul_nonneg hM 1

/-- The quadratic form of the adjacency matrix of class `i` vanishes on the characteristic vector
of a set in which no pair has class `i`. -/
private theorem indicator_dotProduct_adjMat_mulVec_indicator_eq_zero [DecidableEq X]
    {rel : X → X → Fin (d + 1)} {Y : Finset X} {i : Fin (d + 1)}
    (hY : ∀ a ∈ Y, ∀ b ∈ Y, rel a b ≠ i) :
    (fun x ↦ if x ∈ Y then (1 : ℝ) else 0) ⬝ᵥ
        (adjMat rel i *ᵥ fun x ↦ if x ∈ Y then 1 else 0) = 0 := by
  rw [dotProduct_adjMat_mulVec_indicator, card_mul_innerDistribution, Nat.cast_eq_zero,
    card_eq_zero, filter_eq_empty_iff]
  rintro ⟨a, b⟩ hab
  rw [mem_product] at hab
  exact hY a hab.1 b hab.2

/-- Evaluated in adjacency coordinates: if `C` is an `R`-clique and `D` an `R`-coclique, the
quadratic form at the characteristic vector of `D` of the projection of `y yᵀ` onto the Bose–Mesner
algebra, for `y` the characteristic vector of `C`, is `|C| |D| / |X|`. Every class other than `0`
is missing from `C` or from `D`, so only the diagonal class contributes. -/
private theorem IsAssocScheme.dotProduct_starProjection_mulVec_eq [DecidableEq X]
    {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {R : Set (Fin (d + 1))} {C D : Finset X}
    (hC : (C : Set X).Pairwise fun x y ↦ rel x y ∈ R)
    (hD : (D : Set X).Pairwise fun x y ↦ rel x y ∉ R) :
    (fun x ↦ if x ∈ D then (1 : ℝ) else 0) ⬝ᵥ ((bmAlgebra rel).starProjection
        (vecMulVec (fun x ↦ if x ∈ C then 1 else 0) (fun x ↦ if x ∈ C then 1 else 0)) *ᵥ
          fun x ↦ if x ∈ D then 1 else 0) = (#C : ℝ) * #D / Fintype.card X := by
  have hinner (i : Fin (d + 1)) (y : X → ℝ) : ⟪adjMat rel i, vecMulVec y y⟫ =
      y ⬝ᵥ (adjMat rel i *ᵥ y) := by
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, h.transpose_adjMat, trace_mul_comm,
      dotProduct_mulVec_eq_trace_vecMulVec_mul]
  rw [starProjection_bmAlgebra_eq_sum rel, sum_mulVec, dotProduct_sum,
    sum_eq_single (0 : Fin (d + 1))]
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hinner, h.adjMat_zero,
      h.valency_zero, one_mulVec, one_mulVec]
    simp only [dotProduct, mul_ite, mul_one, mul_zero, sum_ite_mem, univ_inter, inter_self,
      sum_const, nsmul_eq_mul]
    ring
  · intro i _ hi0
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, hinner]
    by_cases hiR : i ∈ R
    · rw [indicator_dotProduct_adjMat_mulVec_indicator_eq_zero (Y := D), mul_zero]
      intro a ha b hb hab
      rcases eq_or_ne a b with rfl | hne
      · exact hi0 (hab.symm.trans (h.rel_self a))
      · exact hD ha hb hne (hab ▸ hiR)
    · rw [indicator_dotProduct_adjMat_mulVec_indicator_eq_zero (Y := C), zero_div, zero_mul]
      intro a ha b hb hab
      rcases eq_or_ne a b with rfl | hne
      · exact hi0 (hab.symm.trans (h.rel_self a))
      · exact hiR (hab ▸ hC ha hb hne)
  · simp

/-- The quadratic form of `E 0 = J / |X|` at `v` is `(∑ a, v a)² / |X|`. -/
private theorem IsPrimitiveIdempotents.dotProduct_apply_zero_mulVec [DecidableEq X]
    {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}
    (hE : IsPrimitiveIdempotents rel E) (v : X → ℝ) :
    v ⬝ᵥ (E 0 *ᵥ v) = (∑ a, v a) ^ 2 / Fintype.card X := by
  rw [hE.apply_zero, smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [dotProduct, mulVec, of_apply, one_mul, ← sum_mul]
  ring

/-- Evaluated in idempotent coordinates: the quadratic form at `x` of the projection of `y yᵀ`
onto the Bose–Mesner algebra is at least `(∑ y)² (∑ x)² / |X|²`. Every term of the expansion in
the primitive idempotents is nonnegative, and the term of `E 0 = J / |X|` alone is this bound. -/
private theorem IsAssocScheme.sum_sq_mul_sum_sq_div_le_dotProduct_starProjection_mulVec
    {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel) (x y : X → ℝ) :
    (∑ a, y a) ^ 2 / Fintype.card X * ((∑ a, x a) ^ 2 / Fintype.card X) ≤
      x ⬝ᵥ ((bmAlgebra rel).starProjection (vecMulVec y y) *ᵥ x) := by
  classical
  obtain ⟨E, hE⟩ := h.exists_isPrimitiveIdempotents
  have hquad (j : Fin (d + 1)) (v : X → ℝ) : 0 ≤ v ⬝ᵥ (E j *ᵥ v) := by
    simpa using (hE.posSemidef h j).dotProduct_mulVec_nonneg v
  have htrace (j : Fin (d + 1)) : (E j * vecMulVec y y).trace = y ⬝ᵥ (E j *ᵥ y) := by
    rw [dotProduct_mulVec_eq_trace_vecMulVec_mul, trace_mul_comm]
  rw [starProjection_bmAlgebra_eq_sum_idempotents h hE, sum_mulVec, dotProduct_sum]
  simp only [smul_mulVec, dotProduct_smul, smul_eq_mul, htrace]
  have h0 := single_le_sum (f := fun j ↦ (y ⬝ᵥ (E j *ᵥ y)) / (E j).trace * (x ⬝ᵥ (E j *ᵥ x)))
    (fun j _ ↦ mul_nonneg (div_nonneg (hquad j y) (hE.posSemidef h j).trace_nonneg)
      (hquad j x)) (mem_univ 0)
  simpa only [hE.trace_apply_zero, div_one, hE.dotProduct_apply_zero_mulVec] using h0

/-- **The clique–coclique bound.** In a symmetric association scheme on `X`, let `R` be a set of
classes, `C` a set any two distinct points of which have class in `R` (an `R`-clique), and `D` a
set no two distinct points of which have class in `R` (an `R`-coclique). Then
`|C| · |D| ≤ |X|`.

See C. Godsil, *Association Schemes*, Theorems 3.3.1 and 3.3.2 and inequality (3.3.1), and
A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Theorem 11.3.3. -/
theorem IsAssocScheme.card_mul_card_le {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {R : Set (Fin (d + 1))} {C D : Finset X}
    (hC : (C : Set X).Pairwise fun x y ↦ rel x y ∈ R)
    (hD : (D : Set X).Pairwise fun x y ↦ rel x y ∉ R) :
    #C * #D ≤ Fintype.card X := by
  classical
  -- The projection of `y yᵀ` onto the Bose–Mesner algebra, for `y` the characteristic vector of
  -- `C`, evaluated at the characteristic vector of `D` in both coordinate systems.
  have hlower := h.sum_sq_mul_sum_sq_div_le_dotProduct_starProjection_mulVec
    (fun x ↦ if x ∈ D then (1 : ℝ) else 0) (fun x ↦ if x ∈ C then (1 : ℝ) else 0)
  rw [h.dotProduct_starProjection_mulVec_eq hC hD] at hlower
  simp only [sum_boole, filter_mem_eq_inter, univ_inter] at hlower
  -- With `t = |C| |D| / |X| ≥ 0`, this reads `t² ≤ t`, so `t ≤ 1`.
  have hX : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr h.nonempty)
  have ht : 0 ≤ (#C : ℝ) * #D / Fintype.card X := by positivity
  have hsq : (#C : ℝ) ^ 2 / Fintype.card X * ((#D : ℝ) ^ 2 / Fintype.card X) =
      ((#C : ℝ) * #D / Fintype.card X) ^ 2 := by ring
  have hle : (#C : ℝ) * #D / Fintype.card X ≤ 1 := by nlinarith [ht, hsq]
  rw [div_le_one hX] at hle
  exact_mod_cast hle

end TauCeti
