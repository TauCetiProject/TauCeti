/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Factorization
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Word.Basic

import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.Cluster.ExchangeMatrix.Divisibility

/-!
# Mutation of cluster degrees

A degree map on the exponent lattice assigns a degree to every coordinate. If it vanishes
on the divided exchange columns, pulling it back by the left mutation factor gives a degree
map vanishing on the next divided columns. The condition uses divided columns so it also
works for polynomial exchanges with degrees in an abelian group with torsion.

For principal coefficients the initial degree matrix is `(Id | -B₀)`. The mutable columns
of the transported degree map are the g-vectors. The frozen columns stay fixed, so the
vanishing on the principal extended columns gives `Gₜ Bₜ = B₀ Cₜ` for every word.

## References

* S. Fomin and A. Zelevinsky, *Cluster algebras IV: Coefficients*, §6, especially
  Propositions 6.1 and 6.6.
-/

public section

namespace TauCeti.ExchangeMatrix

open Matrix

variable {I K H : Type*} [DecidableEq I] [DecidableEq K] [AddCommGroup H] [Fintype I]
  {row : K ↪ I}

/-- The left mutation factor sends a mutated divided column to an integral combination
of the original divided columns. -/
theorem matrixMutationLeft_mulVec_dividedColumn (A : ExchangeMatrix row) (r : K → ℤ)
    (hr : ∀ j, 0 < r j) (hdvd : ∀ i j, r j ∣ A.matrix i j) (k j : K) :
    matrixMutationLeft row A.matrix k 1 *ᵥ (fun i ↦ (A.mutation k).matrix i j / r j) =
      if j = k then -(fun i ↦ A.matrix i j / r j)
      else (fun i ↦ A.matrix i j / r j) +
        (r k * (A.matrix (row k) j / r j)⁺) • (fun i ↦ A.matrix i k / r k) := by
  ext i
  let D : Matrix I K ℤ := Matrix.of fun i j ↦ (A.mutation k).matrix i j / r j
  have hcol : D.col j = (fun i ↦ (A.mutation k).matrix i j / r j) := by
    funext a
    simp only [Matrix.col_apply, D, Matrix.of_apply]
  have he := congrFun (Matrix.col_mul_eq_mulVec_col
    (M := matrixMutationLeft row A.matrix k 1) (N := D) (i := j)) i
  rw [Matrix.col_apply, hcol] at he
  rw [← he, matrixMutationLeft_mul_apply]
  have hD (a : I) :
      D a j = if a = row k ∨ j = k then -(A.matrix a j / r j)
        else A.matrix a j / r j + r k * (A.matrix a k / r k)⁺ * (A.matrix (row k) j / r j)⁺ -
          r k * (A.matrix a k / r k)⁻ * (A.matrix (row k) j / r j)⁻ :=
    by simpa only [D, Matrix.of_apply, mutation_matrix] using
      (matrixMutation_ediv_apply (row := row) r hr hdvd k a j)
  rw [hD i]
  by_cases hi : i = row k
  · subst i
    by_cases hj : j = k
    · subst j
      simp
    · simp [hj]
  by_cases hj : j = k
  · subst j
    rw [hD (row k)]
    simp [hi]
  rw [hD (row k)]
  simp only [hi, hj, false_or, true_or, ite_false, ite_true, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, neg_one_mul, posPart_neg]
  have hn : (A.matrix i k)⁻ = r k * (A.matrix i k / r k)⁻ :=
    negPart_eq_mul_ediv (hr k).le (hdvd i k)
  rw [hn]
  linear_combination
    r k * (A.matrix (row k) j / r j)⁺ * posPart_sub_negPart (A.matrix i k / r k) +
    r k * (A.matrix i k / r k)⁻ * posPart_sub_negPart (A.matrix (row k) j / r j)

/-- Transport a degree map through mutation by assigning the selected coordinate the degree
of the negative-endpoint exchange monomial. The other coordinates retain their degrees. -/
noncomputable def degreeMutation (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) : (I →₀ ℤ) →ₗ[ℤ] H :=
  g.comp (Matrix.toLin Finsupp.basisSingleOne Finsupp.basisSingleOne
    (matrixMutationLeft row A.matrix k 1))

omit [DecidableEq K] in
/-- Evaluate the transported degree by applying the left mutation factor to the exponent. -/
theorem degreeMutation_apply (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (a : I →₀ ℤ) :
    A.degreeMutation k g a =
      g (Finsupp.equivFunOnFinite.symm (matrixMutationLeft row A.matrix k 1 *ᵥ (a : I → ℤ))) := by
  rw [degreeMutation, LinearMap.comp_apply]
  refine congrArg g ?_
  apply Finsupp.ext
  intro i
  have h := Matrix.repr_toLin Finsupp.basisSingleOne Finsupp.basisSingleOne
    (matrixMutationLeft row A.matrix k 1) a
  simpa only [Finsupp.basisSingleOne_repr, LinearEquiv.refl_apply,
    Finsupp.coe_equivFunOnFinite_symm] using congrFun h i

omit [DecidableEq K] in
/-- On a basis exponent, degree transport reads the corresponding column of the left factor. -/
theorem degreeMutation_single (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (i : I) :
    A.degreeMutation k g (Finsupp.single i 1) =
      g (Finsupp.equivFunOnFinite.symm ((matrixMutationLeft row A.matrix k 1).col i)) := by
  rw [degreeMutation_apply, Finsupp.single_eq_pi_single, Matrix.mulVec_single_one]

omit [DecidableEq K] in
/-- Mutating leaves the degree of every unselected coordinate unchanged. -/
@[simp]
theorem degreeMutation_single_of_ne (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) {i : I} (hi : i ≠ row k) :
    A.degreeMutation k g (Finsupp.single i 1) = g (Finsupp.single i 1) := by
  rw [A.degreeMutation_single]
  congr 1
  ext j
  simp [matrixMutationLeft_apply_of_ne row A.matrix k 1 j hi, Matrix.one_apply,
    Finsupp.single_apply, eq_comm]

omit [DecidableEq K] in
/-- The selected coordinate acquires the degree of the inverse old coordinate times
the monomial of negative column entries. -/
theorem degreeMutation_single_self (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) :
    A.degreeMutation k g (Finsupp.single (row k) 1) =
      g (Finsupp.equivFunOnFinite.symm fun i ↦ (A.matrix i k)⁻) -
        g (Finsupp.single (row k) 1) := by
  rw [← map_sub, A.degreeMutation_single]
  congr 1
  ext i
  simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.col_apply, matrixMutationLeft_apply_col,
    neg_one_mul, posPart_neg, Finsupp.sub_apply, Finsupp.single_apply]
  by_cases hi : i = row k
  · subst i
    simp
  · simp [hi, Ne.symm hi]

/-- A degree map annihilating the divided columns still annihilates them after mutation. -/
theorem degreeMutation_dividedColumn_eq_zero (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (r : K → ℤ) (hr : ∀ j, 0 < r j)
    (hdvd : ∀ i j, r j ∣ A.matrix i j)
    (hg : ∀ j, g (Finsupp.equivFunOnFinite.symm fun i ↦ A.matrix i j / r j) = 0)
    (j : K) :
    A.degreeMutation k g
        (Finsupp.equivFunOnFinite.symm fun i ↦ (A.mutation k).matrix i j / r j) = 0 := by
  rw [degreeMutation_apply, Finsupp.coe_equivFunOnFinite_symm,
    A.matrixMutationLeft_mulVec_dividedColumn r hr hdvd]
  let e := (Finsupp.linearEquivFunOnFinite ℤ ℤ I).symm
  have he (v : I → ℤ) : Finsupp.equivFunOnFinite.symm v = e v := by
    ext i
    simp only [e, Finsupp.coe_equivFunOnFinite_symm, Finsupp.linearEquivFunOnFinite_symm_apply]
  simp only [he] at hg ⊢
  split
  · rw [map_neg, map_neg, hg, neg_zero]
  · rw [map_add, map_smul, map_add, map_smul, hg, hg, smul_zero, add_zero]

omit [DecidableEq K] in
/-- A degree map that kills the exchange column gives the same degree to the two
endpoint monomials. In particular its mutated coordinate degree can be computed
using the positive part of the column. -/
theorem degreeMutation_single_self_of_column_eq_zero (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hg : g (Finsupp.equivFunOnFinite.symm (A.matrix.col k)) = 0) :
    A.degreeMutation k g (Finsupp.single (row k) 1) =
      g (Finsupp.equivFunOnFinite.symm fun i ↦ (A.matrix i k)⁺) -
        g (Finsupp.single (row k) 1) := by
  have he :
      (Finsupp.equivFunOnFinite.symm fun i ↦ (A.matrix i k)⁺) -
        (Finsupp.equivFunOnFinite.symm fun i ↦ (A.matrix i k)⁻) =
        Finsupp.equivFunOnFinite.symm (A.matrix.col k) := by
    ext i
    simp [Finsupp.sub_apply, posPart_sub_negPart]
  have h := congrArg g he
  rw [map_sub, hg, sub_eq_zero] at h
  rw [degreeMutation_single_self, h]

/-- Two mutations in the same direction restore a degree map that annihilates the
exchange column of that direction. -/
@[simp]
theorem degreeMutation_mutation_degreeMutation (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hg : g (Finsupp.equivFunOnFinite.symm (A.matrix.col k)) = 0) :
    (A.mutation k).degreeMutation k (A.degreeMutation k g) = g := by
  refine Finsupp.basisSingleOne.ext fun i ↦ ?_
  simp only [Finsupp.coe_basisSingleOne]
  by_cases hi : i = row k
  · subst i
    let v : I → ℤ := fun i ↦ (A.matrix i k)⁺
    have hv : v (row k) = 0 := by simp [v]
    have hfix : matrixMutationLeft row A.matrix k 1 *ᵥ v = v := by
      funext i
      have h := congrArg (fun M : Matrix I Unit ℤ ↦ M i ())
        (Matrix.replicateCol_mulVec (ι := Unit) (matrixMutationLeft row A.matrix k 1) v)
      rw [Matrix.replicateCol_apply, matrixMutationLeft_mul_apply] at h
      by_cases hi : i = row k <;> simpa [hi, hv, Matrix.replicateCol_apply] using h
    rw [degreeMutation_single_self]
    simp only [mutation_matrix, matrixMutation_apply_col, negPart_neg]
    rw [A.degreeMutation_apply k g (Finsupp.equivFunOnFinite.symm v),
      Finsupp.coe_equivFunOnFinite_symm, hfix,
      A.degreeMutation_single_self_of_column_eq_zero k g hg, sub_sub_cancel]
  · rw [degreeMutation_single_of_ne _ _ _ hi, degreeMutation_single_of_ne _ _ _ hi]

/-- Transport a degree map through the successive exchanges of a word in reading order. -/
noncomputable def degreeMutationWord (A : ExchangeMatrix row) (g : (I →₀ ℤ) →ₗ[ℤ] H) :
    List K → (I →₀ ℤ) →ₗ[ℤ] H
  | [] => g
  | k :: w => (A.mutation k).degreeMutationWord (A.degreeMutation k g) w

/-- The empty word leaves the original degree map unchanged. -/
@[simp]
theorem degreeMutationWord_nil (A : ExchangeMatrix row) (g : (I →₀ ℤ) →ₗ[ℤ] H) :
    A.degreeMutationWord g [] = g := (rfl)

/-- A nonempty word applies its first mutation before transporting through its tail. -/
@[simp]
theorem degreeMutationWord_cons (A : ExchangeMatrix row) (g : (I →₀ ℤ) →ₗ[ℤ] H) (k : K)
    (w : List K) :
    A.degreeMutationWord g (k :: w) = (A.mutation k).degreeMutationWord (A.degreeMutation k g) w :=
  (rfl)

/-- Transport along a concatenation uses the exchange matrix at the end of the first word. -/
theorem degreeMutationWord_append (A : ExchangeMatrix row) (g : (I →₀ ℤ) →ₗ[ℤ] H) (w v : List K) :
    A.degreeMutationWord g (w ++ v) =
      (A.mutationWord w).degreeMutationWord (A.degreeMutationWord g w) v := by
  induction w generalizing A g with
  | nil => simp
  | cons k w ih => simp [ih]

/-- The divided-column vanishing condition persists along every finite mutation word. -/
theorem degreeMutationWord_dividedColumn_eq_zero (A : ExchangeMatrix row)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (r : K → ℤ) (hr : ∀ j, 0 < r j)
    (hdvd : ∀ i j, r j ∣ A.matrix i j)
    (hg : ∀ j, g (Finsupp.equivFunOnFinite.symm fun i ↦ A.matrix i j / r j) = 0)
    (w : List K) (j : K) :
    A.degreeMutationWord g w
        (Finsupp.equivFunOnFinite.symm fun i ↦ (A.mutationWord w).matrix i j / r j) = 0 := by
  induction w generalizing A g with
  | nil => simpa using hg j
  | cons k w ih =>
    rw [degreeMutationWord_cons, mutationWord_cons]
    exact ih (A.mutation k) (A.degreeMutation k g)
      (fun i j ↦ by
        rw [mutation_matrix]
        exact dvd_matrixMutation (fun a ↦ hdvd a j) k i)
      (A.degreeMutation_dividedColumn_eq_zero k g r hr hdvd hg)

/-- If the initial exchange columns have degree zero, the columns after any word
have degree zero in the transported grading. -/
theorem degreeMutationWord_column_eq_zero (A : ExchangeMatrix row)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (hg : ∀ j, g (Finsupp.equivFunOnFinite.symm (A.matrix.col j)) = 0)
    (w : List K) (j : K) :
    A.degreeMutationWord g w
        (Finsupp.equivFunOnFinite.symm ((A.mutationWord w).matrix.col j)) = 0 := by
  have hcol (M : Matrix I K ℤ) (i : K) : (fun a ↦ M a i / (1 : ℤ)) = M.col i := by
    funext a
    simp only [Int.ediv_one, Matrix.col_apply]
  simpa only [Pi.one_apply, hcol] using
    A.degreeMutationWord_dividedColumn_eq_zero g (1 : K → ℤ)
      (fun _ ↦ zero_lt_one) (fun _ _ ↦ one_dvd _)
      (by simpa only [Pi.one_apply, hcol] using hg) w j

/-- The degrees of coordinates outside the mutable image stay fixed through every mutation. -/
theorem degreeMutationWord_single_of_notMem_range (A : ExchangeMatrix row)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (w : List K) {i : I} (hi : i ∉ Set.range row) :
    A.degreeMutationWord g w (Finsupp.single i 1) = g (Finsupp.single i 1) := by
  induction w generalizing A g with
  | nil => simp
  | cons k w ih =>
    rw [degreeMutationWord_cons, ih, degreeMutation_single_of_ne _ _ _ (fun h ↦ hi ⟨k, h.symm⟩)]

end TauCeti.ExchangeMatrix
