/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Partial matrices on a graph pattern and their completions

A *partial matrix* with pattern a simple graph `G` on the index type `V` specifies the diagonal
entries and the entries at the edges of `G`, and leaves the others free. We represent it by any
matrix `A : Matrix V V R` whose entries off the pattern are ignored.

* `SimpleGraph.IsPartiallyPosDef G A`: every principal submatrix of `A` on a clique of `G`
  (singletons included) is positive definite. These are exactly the principal submatrices that
  the pattern specifies completely, so this is the obvious necessary condition for `A` to have a
  positive definite completion (`SimpleGraph.IsPatternCompletion.isPartiallyPosDef`).
* `SimpleGraph.IsPatternCompletion G A B`: `B` agrees with `A` on the diagonal and on the edges
  of `G`, so `B` completes the partial matrix `A`.

Whether partial positive definiteness is also sufficient depends on the pattern: by the theorem of
Grone, Johnson, Sá and Wolkowicz, for a finite pattern `G` and matrices over an `RCLike` field it
is sufficient for every partial matrix exactly when `G` is chordal.

## Main results

* `SimpleGraph.IsPartiallyPosDef.posDef_submatrix`: the principal submatrix along any injective
  family whose range is a clique is positive definite.
* `SimpleGraph.IsPatternCompletion.isPartiallyPosDef_iff`: partial positive definiteness only
  depends on the entries in the pattern.
* `SimpleGraph.isPartiallyPosDef_top_iff`: for the complete pattern, partial positive definiteness
  is positive definiteness.
* `SimpleGraph.isPartiallyPosDef_bot_iff`: for the empty pattern over a nontrivial star-ordered
  ring without zero divisors, it is positivity of the diagonal.
* `SimpleGraph.IsPatternCompletion.trace_mul_eq`: the trace pairing of a completion with a matrix
  vanishing off the pattern only depends on the partial matrix.
* `SimpleGraph.isPatternCompletion_top_iff`, `SimpleGraph.isPatternCompletion_bot_iff`: for the
  complete pattern a completion is the matrix itself, and for the empty pattern it is any matrix
  with the same diagonal.

## References

* M. Bakonyi and H. J. Woerdeman, *Matrix Completions, Moments, and Sums of Hermitian Squares*,
  Princeton University Press, 2011, Section 2.2.
-/

public section

open Matrix

namespace SimpleGraph

variable {V R : Type*} [Ring R] [PartialOrder R] [StarRing R]

/-- A matrix `A`, read as a partial matrix with pattern `G`, is **partially positive definite**
when every principal submatrix of `A` on a clique of `G` (singletons included) is positive
definite. Entries of `A` off the pattern are ignored. -/
def IsPartiallyPosDef (G : SimpleGraph V) (A : Matrix V V R) : Prop :=
  ∀ s : Finset V, G.IsClique (s : Set V) → (A.submatrix (Subtype.val : s → V) Subtype.val).PosDef

/-- `B` **completes** the partial matrix `A` with pattern `G`: they agree on the diagonal and on
the edges of `G`. -/
def IsPatternCompletion {α : Type*} (G : SimpleGraph V) (A B : Matrix V V α) : Prop :=
  ∀ i j, (i = j ∨ G.Adj i j) → B i j = A i j

variable {G H : SimpleGraph V} {A B : Matrix V V R}

/-- Unfolding lemma for `SimpleGraph.IsPartiallyPosDef`. -/
theorem isPartiallyPosDef_iff : G.IsPartiallyPosDef A ↔ ∀ s : Finset V, G.IsClique (s : Set V) →
    (A.submatrix (Subtype.val : s → V) Subtype.val).PosDef :=
  Iff.rfl

/-- Unfolding lemma for `SimpleGraph.IsPatternCompletion`. -/
theorem isPatternCompletion_iff {α : Type*} {A B : Matrix V V α} :
    G.IsPatternCompletion A B ↔ ∀ i j, (i = j ∨ G.Adj i j) → B i j = A i j :=
  Iff.rfl

namespace IsPatternCompletion

variable {α : Type*} {A B C : Matrix V V α}

theorem apply_eq (h : G.IsPatternCompletion A B) {i j : V} (hij : i = j ∨ G.Adj i j) :
    B i j = A i j :=
  h i j hij

@[refl, simp]
theorem refl (G : SimpleGraph V) (A : Matrix V V α) : G.IsPatternCompletion A A :=
  fun _ _ _ ↦ rfl

@[symm]
theorem symm (h : G.IsPatternCompletion A B) : G.IsPatternCompletion B A :=
  fun i j hij ↦ (h i j hij).symm

@[trans]
theorem trans (h : G.IsPatternCompletion A B) (h' : G.IsPatternCompletion B C) :
    G.IsPatternCompletion A C :=
  fun i j hij ↦ (h' i j hij).trans (h i j hij)

/-- A completion with respect to a pattern is a completion with respect to every smaller one. -/
theorem anti (hGH : G ≤ H) (h : H.IsPatternCompletion A B) : G.IsPatternCompletion A B :=
  fun i j hij ↦ h i j (hij.imp_right fun h ↦ hGH h)

/-- If `M` vanishes off the pattern `G`, then `tr (B * M)` depends only on the entries of `B` in
the pattern. -/
theorem trace_mul_eq [Fintype V] [NonUnitalNonAssocSemiring α] {M : Matrix V V α}
    (h : G.IsPatternCompletion A B)
    (hM : ∀ i j, i ≠ j → ¬G.Adj i j → M i j = 0) : (B * M).trace = (A * M).trace := by
  simp only [trace, diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j ∨ G.Adj i j
  · rw [h.apply_eq hij]
  · obtain ⟨hne, hadj⟩ := not_or.1 hij
    rw [hM j i (Ne.symm hne) (mt Adj.symm hadj), mul_zero, mul_zero]

end IsPatternCompletion

/-- A completion with respect to the complete pattern is the matrix itself. -/
@[simp]
theorem isPatternCompletion_top_iff {α : Type*} {A B : Matrix V V α} :
    (⊤ : SimpleGraph V).IsPatternCompletion A B ↔ B = A := by
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ h i j ?_, fun h ↦ h ▸ .refl _ _⟩
  rw [top_adj]
  exact eq_or_ne i j

/-- A completion with respect to the empty pattern is any matrix with the same diagonal. -/
@[simp]
theorem isPatternCompletion_bot_iff {α : Type*} {A B : Matrix V V α} :
    (⊥ : SimpleGraph V).IsPatternCompletion A B ↔ ∀ i, B i i = A i i := by
  simp [isPatternCompletion_iff]

namespace IsPartiallyPosDef

/-- **The principal submatrices on cliques are positive definite**: if `A` is partially positive
definite with pattern `G`, then `A.submatrix f f` is positive definite for every injective family
`f` whose range is a clique of `G`. -/
theorem posDef_submatrix (hA : G.IsPartiallyPosDef A) {ι : Type*} {f : ι → V}
    (hf : Function.Injective f) (hc : G.IsClique (Set.range f)) : (A.submatrix f f).PosDef := by
  classical
  -- every finite principal submatrix of `A.submatrix f f` is one of `A` on a clique
  refine posDef_iff_submatrix_finset.2 fun t ↦ ?_
  have hsA := hA (t.map ⟨f, hf⟩) (hc.subset (by simp))
  exact hsA.submatrix (t.equivMap ⟨f, hf⟩).injective

/-- Partial positive definiteness with respect to a pattern implies it for every smaller one. -/
theorem anti (hGH : G ≤ H) (hA : H.IsPartiallyPosDef A) : G.IsPartiallyPosDef A :=
  fun s hs ↦ hA s (hs.mono hGH)

end IsPartiallyPosDef

/-- **Partial positive definiteness only depends on the pattern**: a matrix agreeing with `A` on
the diagonal and on the edges of `G` is partially positive definite exactly when `A` is. -/
theorem IsPatternCompletion.isPartiallyPosDef_iff (h : G.IsPatternCompletion A B) :
    G.IsPartiallyPosDef B ↔ G.IsPartiallyPosDef A := by
  suffices ∀ s : Finset V, G.IsClique (s : Set V) →
      B.submatrix (Subtype.val : s → V) Subtype.val = A.submatrix Subtype.val Subtype.val from
    forall₂_congr fun s hs ↦ by rw [this s hs]
  intro s hs
  ext i j
  exact h i j ((eq_or_ne (i : V) j).imp_right fun hij ↦ hs i.property j.property hij)

/-- A positive definite matrix is partially positive definite with respect to every pattern. -/
theorem _root_.Matrix.PosDef.isPartiallyPosDef (hA : A.PosDef) (G : SimpleGraph V) :
    G.IsPartiallyPosDef A :=
  fun _ _ ↦ hA.submatrix Subtype.val_injective

/-- **Partial positive definiteness is necessary for a positive definite completion.** -/
theorem IsPatternCompletion.isPartiallyPosDef (h : G.IsPatternCompletion A B) (hB : B.PosDef) :
    G.IsPartiallyPosDef A :=
  h.isPartiallyPosDef_iff.1 (hB.isPartiallyPosDef G)

/-- For the complete pattern, partial positive definiteness is positive definiteness. -/
@[simp]
theorem isPartiallyPosDef_top_iff : (⊤ : SimpleGraph V).IsPartiallyPosDef A ↔ A.PosDef :=
  ⟨fun hA : (⊤ : SimpleGraph V).IsPartiallyPosDef A ↦ by
    simpa using hA.posDef_submatrix Function.injective_id
      ((isClique_univ.2 rfl).subset (Set.subset_univ _)), fun hA ↦ hA.isPartiallyPosDef ⊤⟩

/-- For the empty pattern over a nontrivial star-ordered ring without zero divisors, partial
positive definiteness is positivity of the diagonal. -/
@[simp]
theorem isPartiallyPosDef_bot_iff [StarOrderedRing R] [NoZeroDivisors R] [Nontrivial R] :
    (⊥ : SimpleGraph V).IsPartiallyPosDef A ↔ ∀ i, 0 < A i i := by
  classical
  refine ⟨fun hA i ↦ (hA {i} (by simp)).diag_pos (i := ⟨i, Finset.mem_singleton_self i⟩),
    fun hA s hs ↦ ?_⟩
  have : Subsingleton s := (isClique_bot_iff.1 hs).coe_sort
  have hdiag : A.submatrix (Subtype.val : s → V) Subtype.val = diagonal fun k : s ↦ A k k :=
    (isDiag_of_subsingleton _).diagonal_diag.symm
  rw [hdiag, posDef_diagonal_iff]
  exact fun k ↦ hA k

end SimpleGraph
