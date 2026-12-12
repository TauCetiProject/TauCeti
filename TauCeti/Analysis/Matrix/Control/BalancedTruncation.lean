/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Square-root balanced truncation

Let `U * Uᵀ` and `L * Lᵀ` be the Gramians of a real system. Given a factorization
`Uᵀ * L = Z * diagonal η * Yᵀ`, choose columns by a map `e`. The square-root method forms
trial and test matrices `V` and `W` by scaling the selected columns of `U Z` and `L Y`
by the inverse square roots of the corresponding singular values.

For distinct columns with positive retained values we have `Wᵀ V = I`. Regardless of
positivity or distinctness, both projected Lyapunov equations have the same diagonal
solution `S = diagonal (η ∘ e)`. The proof uses `U Uᵀ W = V S` and its dual, not stability
or a spectral gap. Taking `e = Fin.castLE hr` retains the first `r` singular directions.

## Main results

* `Matrix.transpose_balancingBasis_mul_balancingBasis`: biorthogonality.
* `Matrix.balancingBasis_lyapunov`: the projected controllability equation.
* `Matrix.balancingBasis_lyapunov_transpose`: the projected observability equation.

## References

* P. Benner, S. Gugercin and K. Willcox, *A Survey of Projection-Based Model Reduction Methods
  for Parametric Dynamical Systems*, SIAM Review 57 (2015), p. 501, (3.15)–(3.16).
-/

public section

namespace Matrix

variable {n r m q : Type*} [Fintype n] [Fintype r] [DecidableEq r]

/-- A square-root balancing basis. Apply this to the controllability factor and left
singular vectors for the trial matrix, or to the observability factor and right singular
vectors for the test matrix. The map `e` selects the retained columns. -/
noncomputable def balancingBasis (U Z : Matrix n n ℝ) (η : n → ℝ) (e : r → n) :
    Matrix n r ℝ :=
  U * Z.submatrix id e * diagonal fun i => (√(η (e i)))⁻¹

theorem balancingBasis_def (U Z : Matrix n n ℝ) (η : n → ℝ) (e : r → n) :
    balancingBasis U Z η e =
      U * Z.submatrix id e * diagonal fun i => (√(η (e i)))⁻¹ := (rfl)

variable [DecidableEq n] {U Z L Y : Matrix n n ℝ} {η : n → ℝ}

/-- A Gramian sends the dual basis to the primal basis scaled by the retained singular
values. Neither positivity nor distinctness of the selected indices is needed. -/
theorem mul_transpose_mul_balancingBasis (hY : Y ∈ orthogonalGroup n ℝ)
    (h : Uᵀ * L = Z * diagonal η * Yᵀ) (e : r → n) :
    U * Uᵀ * balancingBasis L Y η e = balancingBasis U Z η e * diagonal (η ∘ e) := by
  have hcol : Uᵀ * L * Y.submatrix id e = Z.submatrix id e * diagonal (η ∘ e) := by
    have he : Uᵀ * L * Y = Z * diagonal η := by
      rw [h, Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ _).mp hY, Matrix.mul_one]
    have hh := congrArg (fun M : Matrix n n ℝ => M.submatrix id e) he
    rw [submatrix_mul _ _ id id e Function.bijective_id, submatrix_id_id] at hh
    rw [hh]
    ext i j
    simp only [submatrix_apply, id_eq, mul_diagonal, Function.comp_apply]
  unfold balancingBasis
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc U Uᵀ L,
    Matrix.mul_assoc U (Uᵀ * L), hcol, ← Matrix.mul_assoc, Matrix.mul_assoc,
    Matrix.mul_assoc (U * _), diagonal_mul_diagonal, diagonal_mul_diagonal]
  simp only [Function.comp_apply, mul_comm]

/-- Distinct retained columns with positive singular values give biorthogonal test and
trial matrices. Discarded singular values need not be positive. -/
theorem transpose_balancingBasis_mul_balancingBasis (hZ : Z ∈ orthogonalGroup n ℝ)
    (hY : Y ∈ orthogonalGroup n ℝ) (h : Uᵀ * L = Z * diagonal η * Yᵀ)
    {e : r → n} (he : Function.Injective e) (hη : ∀ i, 0 < η (e i)) :
    (balancingBasis L Y η e)ᵀ * balancingBasis U Z η e = 1 := by
  have hf : (L * Y)ᵀ * (U * Z) = diagonal η := by
    have hs := congrArg Matrix.transpose h
    simp only [transpose_mul, transpose_transpose, diagonal_transpose] at hs
    rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Yᵀ, hs,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ _).mp hY,
      Matrix.one_mul, Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ _).mp hZ, Matrix.mul_one]
  have hr := congrArg (fun M : Matrix n n ℝ => M.submatrix e e) hf
  rw [submatrix_mul _ _ e id e Function.bijective_id, submatrix_diagonal η e he] at hr
  have hcut (X T : Matrix n n ℝ) : X * T.submatrix id e = (X * T).submatrix id e := by
    rw [submatrix_mul _ _ id id e Function.bijective_id, submatrix_id_id]
  unfold balancingBasis
  rw [hcut, hcut, transpose_mul, diagonal_transpose, ← Matrix.mul_assoc,
    Matrix.mul_assoc (diagonal _), transpose_submatrix, hr,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  rw [← diagonal_one]
  congr 1
  funext i
  change (√(η (e i)))⁻¹ * η (e i) * (√(η (e i)))⁻¹ = 1
  rw [mul_comm _ (η (e i)), mul_assoc, ← mul_inv, Real.mul_self_sqrt (hη i).le,
    mul_inv_cancel₀ (hη i).ne']

/-- The projected controllability Lyapunov equation. It holds with arbitrary column
selection, even if a selected singular value vanishes. Only orthogonality on the test side
is needed. -/
theorem balancingBasis_lyapunov [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hP : A * (U * Uᵀ) + U * Uᵀ * Aᵀ + B * Bᵀ = 0)
    (hY : Y ∈ orthogonalGroup n ℝ) (h : Uᵀ * L = Z * diagonal η * Yᵀ) (e : r → n) :
    let V := balancingBasis U Z η e
    let W := balancingBasis L Y η e
    let S := diagonal (η ∘ e)
    Wᵀ * A * V * S + S * (Wᵀ * A * V)ᵀ + Wᵀ * B * (Wᵀ * B)ᵀ = 0 := by
  intro V W S
  have hw : U * Uᵀ * W = V * S := mul_transpose_mul_balancingBasis hY h e
  have ht := congrArg Matrix.transpose hw
  have hs : Sᵀ = S := diagonal_transpose _
  simp only [transpose_mul, transpose_transpose, hs] at ht
  have he := congrArg (fun M => Wᵀ * M * W) hP
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_zero, Matrix.zero_mul] at he
  rw [← Matrix.mul_assoc Wᵀ (U * Uᵀ), ht] at he
  rw [Matrix.mul_assoc Wᵀ (A * _) W, Matrix.mul_assoc A (U * Uᵀ) W, hw] at he
  simp only [Matrix.mul_assoc, transpose_mul, transpose_transpose] at he ⊢
  exact he

/-- The projected observability Lyapunov equation follows from the controllability
equation for the transposed system. Only the trial-side orthogonality is needed. -/
theorem balancingBasis_lyapunov_transpose [Fintype q] {A : Matrix n n ℝ} {C : Matrix q n ℝ}
    (hQ : Aᵀ * (L * Lᵀ) + L * Lᵀ * A + Cᵀ * C = 0)
    (hZ : Z ∈ orthogonalGroup n ℝ) (h : Uᵀ * L = Z * diagonal η * Yᵀ) (e : r → n) :
    let V := balancingBasis U Z η e
    let W := balancingBasis L Y η e
    let S := diagonal (η ∘ e)
    (Wᵀ * A * V)ᵀ * S + S * (Wᵀ * A * V) + (C * V)ᵀ * (C * V) = 0 := by
  have ht : Lᵀ * U = Y * diagonal η * Zᵀ := by
    simpa only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose h
  have hdual := balancingBasis_lyapunov (A := Aᵀ) (B := Cᵀ)
    (by simpa only [transpose_transpose] using hQ) hZ ht e
  simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using hdual

end Matrix
