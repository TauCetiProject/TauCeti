/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.ExchangeMatrix.Divisibility
public import TauCeti.Algebra.Cluster.ExchangeMatrix.Factorization

import Mathlib.Tactic.LinearCombination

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

/-- Transport a degree map through mutation by assigning the selected coordinate the degree
of the negative-endpoint exchange monomial. The other coordinates retain their degrees. -/
noncomputable def mutateDegree (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) : (I →₀ ℤ) →ₗ[ℤ] H :=
  g.comp (A.latticeMutation k)

omit [DecidableEq K] in
/-- The transported degree evaluates by applying the lattice mutation to the exponent. -/
theorem mutateDegree_apply (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (a : I →₀ ℤ) :
    A.mutateDegree k g a = g (A.latticeMutation k a) :=
  (rfl)

omit [DecidableEq K] in
/-- Mutating leaves the degree of every unselected coordinate unchanged. -/
@[simp]
theorem mutateDegree_single_of_ne (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) {i : I} (hi : i ≠ row k) :
    A.mutateDegree k g (Finsupp.single i 1) = g (Finsupp.single i 1) := by
  rw [mutateDegree_apply, A.latticeMutation_single]
  congr 1
  ext j
  simp [matrixMutationLeft_apply_of_ne row A.matrix k 1 j hi, Matrix.one_apply,
    Finsupp.single_apply, eq_comm]

omit [DecidableEq K] in
/-- The selected coordinate acquires the degree of the inverse old coordinate times
the monomial of negative column entries. -/
theorem mutateDegree_single_self (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) :
    A.mutateDegree k g (Finsupp.single (row k) 1) =
      g (Finsupp.equivFunOnFinite.symm fun i ↦ (A.matrix i k)⁻) -
        g (Finsupp.single (row k) 1) := by
  rw [← map_sub, mutateDegree_apply, A.latticeMutation_single]
  congr 1
  ext i
  simp only [Finsupp.coe_equivFunOnFinite_symm, Matrix.col_apply, matrixMutationLeft_apply_col,
    neg_one_mul, posPart_neg, Finsupp.sub_apply, Finsupp.single_apply]
  by_cases hi : i = row k
  · subst i
    simp
  · simp [hi, Ne.symm hi]

/-- Pulling a mutated divided column back by the left mutation factor expresses it as
an integral combination of the original divided columns. -/
private theorem latticeMutation_dividedColumn (A : ExchangeMatrix row) (r : K → ℤ)
    (hr : ∀ j, 0 < r j) (hdvd : ∀ i j, r j ∣ A.matrix i j) (k j : K) :
    A.latticeMutation k
        (Finsupp.equivFunOnFinite.symm fun i ↦ (A.mutation k).matrix i j / r j) =
      if j = k then -(Finsupp.equivFunOnFinite.symm fun i ↦ A.matrix i j / r j)
      else (Finsupp.equivFunOnFinite.symm fun i ↦ A.matrix i j / r j) +
        (r k * (A.matrix (row k) j / r j)⁺) •
          (Finsupp.equivFunOnFinite.symm fun i ↦ A.matrix i k / r k) := by
  classical
  ext i
  let D : Matrix I K ℤ := Matrix.of fun i j ↦ (A.mutation k).matrix i j / r j
  have he : (A.latticeMutation k
        (Finsupp.equivFunOnFinite.symm fun i ↦ (A.mutation k).matrix i j / r j)) i =
      (matrixMutationLeft row A.matrix k 1 * D) i j := by
    have hmul := congrFun (Matrix.col_mul_eq_mulVec_col
      (M := matrixMutationLeft row A.matrix k 1) (N := D) (i := j)) i
    rw [← Matrix.col_apply (matrixMutationLeft row A.matrix k 1 * D), hmul]
    have hcol : D.col j = (fun i ↦ (A.mutation k).matrix i j / r j) := rfl
    rw [← hcol]
    simpa only [Finsupp.coe_equivFunOnFinite_symm] using
      congrFun (A.coe_latticeMutation k (Finsupp.equivFunOnFinite.symm (D.col j))) i
  rw [he, matrixMutationLeft_mul_apply]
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
  simp only [hi, hj, false_or, true_or, ite_false, ite_true, Finsupp.add_apply,
    Finsupp.coe_equivFunOnFinite_symm, Finsupp.smul_apply, smul_eq_mul, neg_one_mul,
    posPart_neg]
  have hn : (A.matrix i k)⁻ = r k * (A.matrix i k / r k)⁻ := by
    simp only [negPart_def, mul_max_of_nonneg _ _ (hr k).le, mul_zero,
      mul_neg, Int.mul_ediv_cancel' (hdvd i k)]
  rw [hn]
  linear_combination
    r k * (A.matrix (row k) j / r j)⁺ * posPart_sub_negPart (A.matrix i k / r k) +
    r k * (A.matrix i k / r k)⁻ * posPart_sub_negPart (A.matrix (row k) j / r j)

/-- A degree map annihilating the divided columns still annihilates them after mutation. -/
theorem mutateDegree_dividedColumn_eq_zero (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (r : K → ℤ) (hr : ∀ j, 0 < r j)
    (hdvd : ∀ i j, r j ∣ A.matrix i j)
    (hg : ∀ j, g (Finsupp.equivFunOnFinite.symm fun i ↦ A.matrix i j / r j) = 0)
    (j : K) :
    A.mutateDegree k g
        (Finsupp.equivFunOnFinite.symm fun i ↦ (A.mutation k).matrix i j / r j) = 0 := by
  rw [mutateDegree_apply, A.latticeMutation_dividedColumn r hr hdvd]
  split <;> simp [hg]

omit [DecidableEq K] in
/-- A degree map that kills the exchange column gives the same degree to the two
endpoint monomials. In particular its mutated coordinate degree can be computed
using the positive part of the column. -/
theorem mutateDegree_single_self_of_column_eq_zero (A : ExchangeMatrix row) (k : K)
    (g : (I →₀ ℤ) →ₗ[ℤ] H)
    (hg : g (Finsupp.equivFunOnFinite.symm (A.matrix.col k)) = 0) :
    A.mutateDegree k g (Finsupp.single (row k) 1) =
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
  rw [mutateDegree_single_self, h]

/-- Transport a degree map through the successive exchanges of a word in reading order. -/
noncomputable def mutateDegreeWord (A : ExchangeMatrix row) (g : (I →₀ ℤ) →ₗ[ℤ] H) :
    List K → (I →₀ ℤ) →ₗ[ℤ] H
  | [] => g
  | k :: w => (A.mutation k).mutateDegreeWord (A.mutateDegree k g) w

/-- The empty word leaves the original degree map unchanged. -/
@[simp]
theorem mutateDegreeWord_nil (A : ExchangeMatrix row) (g : (I →₀ ℤ) →ₗ[ℤ] H) :
    A.mutateDegreeWord g [] = g := (rfl)

/-- A nonempty word applies its first mutation before transporting through its tail. -/
@[simp]
theorem mutateDegreeWord_cons (A : ExchangeMatrix row) (g : (I →₀ ℤ) →ₗ[ℤ] H) (k : K)
    (w : List K) :
    A.mutateDegreeWord g (k :: w) = (A.mutation k).mutateDegreeWord (A.mutateDegree k g) w :=
  (rfl)

/-- Transport along a concatenation uses the exchange matrix at the end of the first word. -/
theorem mutateDegreeWord_append (A : ExchangeMatrix row) (g : (I →₀ ℤ) →ₗ[ℤ] H) (w v : List K) :
    A.mutateDegreeWord g (w ++ v) =
      (A.mutationWord w).mutateDegreeWord (A.mutateDegreeWord g w) v := by
  induction w generalizing A g with
  | nil => simp
  | cons k w ih => simp [ih]

/-- The divided-column vanishing condition persists along every finite mutation word. -/
theorem mutateDegreeWord_dividedColumn_eq_zero (A : ExchangeMatrix row)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (r : K → ℤ) (hr : ∀ j, 0 < r j)
    (hdvd : ∀ i j, r j ∣ A.matrix i j)
    (hg : ∀ j, g (Finsupp.equivFunOnFinite.symm fun i ↦ A.matrix i j / r j) = 0)
    (w : List K) (j : K) :
    A.mutateDegreeWord g w
        (Finsupp.equivFunOnFinite.symm fun i ↦ (A.mutationWord w).matrix i j / r j) = 0 := by
  induction w generalizing A g with
  | nil => simpa using hg j
  | cons k w ih =>
    rw [mutateDegreeWord_cons, mutationWord_cons]
    exact ih (A.mutation k) (A.mutateDegree k g)
      (fun i j ↦ by
        rw [mutation_matrix]
        exact dvd_matrixMutation (fun a ↦ hdvd a j) k i)
      (A.mutateDegree_dividedColumn_eq_zero k g r hr hdvd hg)

/-- The degrees of coordinates outside the mutable image stay fixed through every mutation. -/
theorem mutateDegreeWord_single_of_notMem_range (A : ExchangeMatrix row)
    (g : (I →₀ ℤ) →ₗ[ℤ] H) (w : List K) {i : I} (hi : i ∉ Set.range row) :
    A.mutateDegreeWord g w (Finsupp.single i 1) = g (Finsupp.single i 1) := by
  induction w generalizing A g with
  | nil => simp
  | cons k w ih =>
    rw [mutateDegreeWord_cons, ih, mutateDegree_single_of_ne _ _ _ (fun h ↦ hi ⟨k, h.symm⟩)]

end TauCeti.ExchangeMatrix
