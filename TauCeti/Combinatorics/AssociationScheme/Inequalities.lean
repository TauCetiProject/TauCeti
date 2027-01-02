/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.AssociationScheme.ClassGraph
public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.AssociationScheme.InnerDistribution
import Mathlib.Tactic.FieldSimp
import TauCeti.Data.Matrix.DotProduct

/-!
# Delsarte's inequalities for association schemes

For a subset `Y` with inner distribution `a` and characteristic vector `χ`, the second
eigenmatrix expansion gives `|Y| (aQ)_j = |X| ‖E_j χ‖²`. This yields both Delsarte's
inequalities and their equality criterion (Brouwer and Haemers, *Spectra of Graphs*,
Theorems 11.3.1 and 11.3.2).

Together with the nonnegativity of the inner distribution, Delsarte's inequalities say that the
inner distribution of a nonempty code avoiding a set `R` of classes is a feasible point of
Delsarte's linear program, `TauCeti.IsDelsarteFeasible`, whose objective value is the size of
the code.

## Main definitions

* `TauCeti.IsDelsarteFeasible rel E R a`: `a` is feasible for Delsarte's linear program.

## Main results

* `Finset.card_mul_sum_innerDistribution_mul_dualEigenmatrix`: the identity
  `|Y| (aQ)_j = |X| χᵀ E_j χ`, for any class function and any `E j` in the adjacency span.
* `TauCeti.sum_innerDistribution_mul_dualEigenmatrix_nonneg`: Delsarte's inequalities and their
  equality criterion.
* `TauCeti.isDelsarteFeasible_innerDistribution`: the inner distribution of a nonempty code
  avoiding the classes of `R` is feasible.
-/

public section

open Finset Matrix TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {d : ℕ}

/-- The transform `aQ` of the inner distribution `a` of a set `Y` by the second eigenmatrix `Q`,
as a quadratic form in the characteristic vector `χ` of `Y`: `|Y| (aQ)_j = |X| χᵀ E_j χ`. -/
theorem Finset.card_mul_sum_innerDistribution_mul_dualEigenmatrix
    {rel : X → X → Fin (d + 1)} {E : Fin (d + 1) → Matrix X X ℝ}
    (Y : Finset X) (j : Fin (d + 1)) (hEj : E j ∈ bmAlgebra rel) :
    (#Y : ℝ) * ∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j =
      Fintype.card X * ((fun x ↦ if x ∈ Y then (1 : ℝ) else 0) ⬝ᵥ
        (E j *ᵥ (fun x ↦ if x ∈ Y then 1 else 0))) := by
  obtain hX | hX := isEmpty_or_nonempty X
  · simp [Y.eq_empty_of_isEmpty]
  conv_rhs => rw [eq_inv_card_smul_sum_dualEigenmatrix_smul_adjMat hEj, Finset.smul_sum]
  simp only [smul_smul, sum_mulVec, dotProduct_sum, smul_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_adjMat_mulVec_indicator, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  field_simp

namespace TauCeti

/-- Delsarte's inequalities. If `a` is the inner distribution of `Y` and `Q` is the second
eigenmatrix, then `(aQ)_j` is nonnegative and vanishes exactly when `E j` annihilates the
characteristic vector of `Y`. -/
theorem sum_innerDistribution_mul_dualEigenmatrix_nonneg {rel : X → X → Fin (d + 1)}
    (h : IsAssocScheme rel) {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E)
    (Y : Finset X) (j : Fin (d + 1)) :
    0 ≤ ∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j ∧
      (∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j = 0 ↔
        E j *ᵥ (fun x => if x ∈ Y then 1 else 0) = 0) := by
  obtain rfl | hY := Y.eq_empty_or_nonempty
  · simp [← Pi.zero_def]
  let χ : X → ℝ := fun x ↦ if x ∈ Y then 1 else 0
  have hsymm : (E j).IsSymm := hE.transpose_eq_self h j
  have hproj : (E j *ᵥ χ) ⬝ᵥ (E j *ᵥ χ) = χ ⬝ᵥ (E j *ᵥ χ) := by
    rw [hsymm.dotProduct_mulVec_comm, mulVec_mulVec, (hE.complete.idem j).eq]
  have hsum : (#Y : ℝ) * (∑ i, innerDistribution rel Y i * dualEigenmatrix rel E i j) =
      (Fintype.card X : ℝ) * ((E j *ᵥ χ) ⬝ᵥ (E j *ᵥ χ)) := by
    rw [hproj]
    exact Y.card_mul_sum_innerDistribution_mul_dualEigenmatrix j (hE.mem_bmAlgebra j)
  have hcard : 0 < (#Y : ℝ) := Nat.cast_pos.mpr hY.card_pos
  constructor
  · rw [← mul_nonneg_iff_of_pos_left hcard, hsum]
    exact mul_nonneg (Nat.cast_nonneg _) (dotProduct_self_nonneg _)
  · rw [← mul_eq_zero_iff_left hcard.ne', hsum, mul_eq_zero_iff_left h.natCast_card_ne_zero,
      dotProduct_self_eq_zero]

omit [DecidableEq X] in
/-- **Delsarte's linear program.** The vector `a` of class coordinates is feasible for Delsarte's
linear program on the classes `R` when `a 0 = 1`, every `a i` is nonnegative, `a i = 0` for the
nonzero classes `i ∈ R`, and its transform `aQ` by the second eigenmatrix is nonnegative. The
objective is `∑ i, a i`. The inner distribution of a nonempty code avoiding the classes of `R` is
feasible, and its objective value is the size of the code. -/
structure IsDelsarteFeasible (rel : X → X → Fin (d + 1))
    (E : Fin (d + 1) → Matrix X X ℝ) (R : Set (Fin (d + 1))) (a : Fin (d + 1) → ℝ) : Prop where
  /-- The coordinate of the diagonal class is `1`. -/
  apply_zero : a 0 = 1
  /-- Every coordinate is nonnegative. -/
  nonneg (i : Fin (d + 1)) : 0 ≤ a i
  /-- The coordinates of the nonzero classes of `R` vanish. -/
  eq_zero_of_mem (i : Fin (d + 1)) : i ∈ R → i ≠ 0 → a i = 0
  /-- The transform `aQ` by the second eigenmatrix is nonnegative. -/
  sum_mul_dualEigenmatrix_nonneg (j : Fin (d + 1)) : 0 ≤ ∑ i, a i * dualEigenmatrix rel E i j

/-- The inner distribution of a nonempty code `Y` avoiding the classes of `R`, that is, an
independent set of the class graph `G_R`, is feasible for Delsarte's linear program. -/
theorem isDelsarteFeasible_innerDistribution {rel : X → X → Fin (d + 1)} (h : IsAssocScheme rel)
    {E : Fin (d + 1) → Matrix X X ℝ} (hE : IsPrimitiveIdempotents rel E) {R : Set (Fin (d + 1))}
    {Y : Finset X} (hY : Y.Nonempty) (hind : (classGraph rel R).IsIndepSet (Y : Set X)) :
    IsDelsarteFeasible rel E R (innerDistribution rel Y) where
  apply_zero := h.innerDistribution_zero hY
  nonneg := innerDistribution_nonneg rel Y
  eq_zero_of_mem i hi hi0 := by
    rw [classGraph_isIndepSet_iff] at hind
    rw [innerDistribution_def, Finset.card_eq_zero.2, Nat.cast_zero, zero_div]
    refine filter_eq_empty_iff.2 fun p hp hpi ↦ ?_
    rw [mem_product] at hp
    obtain hxy | hxy := eq_or_ne p.1 p.2
    · exact hi0 (hpi ▸ hxy ▸ h.rel_self p.1)
    · exact hind hp.1 hp.2 hxy (hpi ▸ hi)
  sum_mul_dualEigenmatrix_nonneg j := (sum_innerDistribution_mul_dualEigenmatrix_nonneg h hE Y j).1

end TauCeti
