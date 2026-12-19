/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.HasseDerivBound
public import TauCeti.Analysis.Matrix.DeterminantBound
public import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.JetEvaluation

/-!
# Bounds on multivariate jet minors

The matrix of Hasse jets on a coefficient-supported polynomial space has one row per jet
and one column per monomial. Bounds on the coordinates of the evaluation points give
product-binomial bounds on its entries. This file applies these bounds to a full-row minor
on any chosen columns, using either the factorial entry estimate or Hadamard's inequality.

`MvPolynomial.norm_det_jetMatrix_submatrix_le_factorial_prod_sup'` uses the maximum of the
product-binomial bounds over a finite support. For real or complex coefficients,
`MvPolynomial.norm_det_jetMatrix_submatrix_le_prod_sqrt_sum` instead uses the Euclidean row
norms, bounded by square roots of sums of squared product-binomial bounds on the chosen
columns. Neither estimate assumes that the minor is nonzero or that the nodes are distinct.
An empty row family gives the determinant and bounds `1`.

The entry estimates are from `MvPolynomial.norm_eval_hasseDeriv_monomial_one_le`; the
determinant estimates use `Matrix.norm_det_le_factorial_prod` and
`Matrix.norm_det_le_prod_norm_toLp`.
-/

public section

open scoped BigOperators

namespace MvPolynomial

variable {σ ι R : Type*} [Fintype σ]

section SeminormedCommRing

variable [SeminormedCommRing R] [NormOneClass R]
  {T : Set (σ →₀ ℕ)} {a : ι → σ → R} {d : ι → σ →₀ ℕ} {A : ι → σ → ℝ}

/-- Coordinate bounds on the nodes give product-binomial bounds on the jet matrix entries. -/
theorem norm_jetMatrix_le (ha : ∀ i s, ‖a i s‖ ≤ A i s) (i : ι) (μ : T) :
    ‖jetMatrix T a d i μ‖ ≤
      ∏ s, (((μ : σ →₀ ℕ) s).choose (d i s) : ℝ) * A i s ^ ((μ : σ →₀ ℕ) s - d i s) := by
  rw [jetMatrix_apply_eq_eval]
  refine (norm_eval_hasseDeriv_monomial_one_le (d i) μ (a i)).trans ?_
  gcongr with s
  exact ha i s

/-- A Euclidean row bound on a jet matrix restricted to chosen columns. Repeated columns are
counted with their multiplicities in the sum. -/
theorem norm_jetMatrix_submatrix_row_le {κ : Type*} [Fintype κ]
    (ha : ∀ i s, ‖a i s‖ ≤ A i s) (c : κ → T) (i : ι) :
    ‖WithLp.toLp 2 (((jetMatrix T a d).submatrix id c) i)‖ ≤
      Real.sqrt (∑ j, (∏ s, (((c j : σ →₀ ℕ) s).choose (d i s) : ℝ) *
        A i s ^ ((c j : σ →₀ ℕ) s - d i s)) ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  simp only [Matrix.submatrix_apply, id_eq]
  gcongr with j
  exact norm_jetMatrix_le ha i (c j)

variable [Fintype ι] [DecidableEq ι]

/-- The factorial bound on a full-row jet minor, from row bounds on the product-binomial
expressions at the selected columns. The column choice need not be injective. -/
theorem norm_det_jetMatrix_submatrix_le_factorial_prod
    (ha : ∀ i s, ‖a i s‖ ≤ A i s) (c : ι → T) {B : ι → ℝ}
    (hB : ∀ i j, (∏ s, (((c j : σ →₀ ℕ) s).choose (d i s) : ℝ) *
      A i s ^ ((c j : σ →₀ ℕ) s - d i s)) ≤ B i) :
    ‖((jetMatrix T a d).submatrix id c).det‖ ≤
      (Fintype.card ι).factorial * ∏ i, B i := by
  apply Matrix.norm_det_le_factorial_prod
  intro i j
  exact (norm_jetMatrix_le ha i (c j)).trans (hB i j)

/-- A uniform choice of row bounds for every full-row jet minor: take the maximum of the
product-binomial expression over the finite support. -/
theorem norm_det_jetMatrix_submatrix_le_factorial_prod_sup'
    {T : Finset (σ →₀ ℕ)} (hT : T.Nonempty) {a : ι → σ → R} {d : ι → σ →₀ ℕ}
    {A : ι → σ → ℝ} (ha : ∀ i s, ‖a i s‖ ≤ A i s) (c : ι → (T : Set (σ →₀ ℕ))) :
    ‖((jetMatrix (T : Set (σ →₀ ℕ)) a d).submatrix id c).det‖ ≤
      (Fintype.card ι).factorial * ∏ i, T.sup' hT
        (fun μ ↦ ∏ s, ((μ s).choose (d i s) : ℝ) * A i s ^ (μ s - d i s)) := by
  apply Matrix.norm_det_le_factorial_prod
  intro i j
  rw [Matrix.submatrix_apply, id_eq, jetMatrix_apply_eq_eval]
  exact norm_eval_hasseDeriv_monomial_one_le_sup' (ha i) (d i) (c j).property

end SeminormedCommRing

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {T : Set (σ →₀ ℕ)} {a : ι → σ → 𝕜} {d : ι → σ →₀ ℕ} {A : ι → σ → ℝ}

/-- Hadamard's bound on a full-row jet minor over the real or complex numbers, using the
product-binomial bounds on the selected monomials. This retains the Euclidean row norms
instead of replacing them by a factorial entry bound. -/
theorem norm_det_jetMatrix_submatrix_le_prod_sqrt_sum [Fintype ι] [DecidableEq ι]
    (ha : ∀ i s, ‖a i s‖ ≤ A i s) (c : ι → T) :
    ‖((jetMatrix T a d).submatrix id c).det‖ ≤
      ∏ i, Real.sqrt (∑ j, (∏ s, (((c j : σ →₀ ℕ) s).choose (d i s) : ℝ) *
        A i s ^ ((c j : σ →₀ ℕ) s - d i s)) ^ 2) := by
  refine (Matrix.norm_det_le_prod_norm_toLp _).trans ?_
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
    (fun i _ ↦ norm_jetMatrix_submatrix_row_le ha c i)

end RCLike

end MvPolynomial
