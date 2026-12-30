/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.LinearAlgebra.Matrix.Submatrix.Basic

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

* `Matrix.balancingBasis_eq_submatrix`: a truncated basis is a column selection of the full one.
* `Matrix.transpose_balancingBasis_mul_mul_balancingBasis`, `Matrix.transpose_balancingBasis_mul`,
  `Matrix.mul_balancingBasis`: the truncated system is the subsystem of the fully projected one
  on the selected coordinates.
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

@[simp]
theorem balancingBasis_apply (U Z : Matrix n n ℝ) (η : n → ℝ) (e : r → n) (i : n) (j : r) :
    balancingBasis U Z η e i j = (U * Z) i (e j) * (√(η (e j)))⁻¹ := by
  simp only [balancingBasis_def, mul_submatrix_id_left, mul_diagonal, submatrix_apply, id_eq]

variable [DecidableEq n] {U Z L Y : Matrix n n ℝ} {η : n → ℝ}

/-- The truncated balancing basis consists of the selected columns of the full one. -/
theorem balancingBasis_eq_submatrix (U Z : Matrix n n ℝ) (η : n → ℝ) (e : r → n) :
    balancingBasis U Z η e = (balancingBasis U Z η id).submatrix id e := by
  ext i j
  simp only [balancingBasis_apply, submatrix_apply, id_eq]

/-- The projected state matrix of the square-root method is the block of the fully projected
state matrix on the selected coordinates. -/
theorem transpose_balancingBasis_mul_mul_balancingBasis {A : Matrix n n ℝ} (e : r → n) :
    (balancingBasis L Y η e)ᵀ * A * balancingBasis U Z η e =
      ((balancingBasis L Y η id)ᵀ * A * balancingBasis U Z η id).submatrix e e := by
  rw [balancingBasis_eq_submatrix L, balancingBasis_eq_submatrix U, transpose_submatrix,
    submatrix_mul_mul_submatrix]

/-- The projected input matrix consists of the selected rows of the fully projected one. -/
theorem transpose_balancingBasis_mul {B : Matrix n m ℝ} (e : r → n) :
    (balancingBasis L Y η e)ᵀ * B = ((balancingBasis L Y η id)ᵀ * B).submatrix e id := by
  rw [balancingBasis_eq_submatrix L, transpose_submatrix,
    submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]

/-- The projected output matrix consists of the selected columns of the fully projected one. -/
theorem mul_balancingBasis {C : Matrix q n ℝ} (e : r → n) :
    C * balancingBasis U Z η e = (C * balancingBasis U Z η id).submatrix id e := by
  rw [balancingBasis_eq_submatrix U, mul_submatrix_id_left]

/-- A Gramian sends the dual basis to the primal basis scaled by the retained singular
values. Neither positivity nor distinctness of the selected indices is needed. -/
theorem mul_transpose_mul_balancingBasis (hY : Y ∈ orthogonalGroup n ℝ)
    (h : Uᵀ * L = Z * diagonal η * Yᵀ) (e : r → n) :
    U * Uᵀ * balancingBasis L Y η e = balancingBasis U Z η e * diagonal (η ∘ e) := by
  have hcol : Uᵀ * L * Y.submatrix id e = Z.submatrix id e * diagonal (η ∘ e) := by
    have he : Uᵀ * L * Y = Z * diagonal η := by
      rw [h, Matrix.mul_assoc, (mem_orthogonalGroup_iff' _ _).mp hY, Matrix.mul_one]
    rw [mul_submatrix_id_left, he]
    ext i j
    simp only [submatrix_apply, id_eq, mul_diagonal, Function.comp_apply]
  let d := fun i => (√(η (e i)))⁻¹
  calc
    _ = U * ((Uᵀ * L * Y.submatrix id e) * diagonal d) := by
      simp only [balancingBasis_def, d, Matrix.mul_assoc]
    _ = U * (Z.submatrix id e * (diagonal (η ∘ e) * diagonal d)) := by
      rw [hcol]
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [(Matrix.commute_diagonal (η ∘ e) d).eq]
      simp only [balancingBasis_def, d, Matrix.mul_assoc]

/-- Distinct retained columns with positive singular values give biorthogonal test and
trial matrices. Discarded singular values need not be positive. -/
theorem transpose_balancingBasis_mul_balancingBasis (hZ : Z ∈ orthogonalGroup n ℝ)
    (hY : Y ∈ orthogonalGroup n ℝ) (h : Uᵀ * L = Z * diagonal η * Yᵀ)
    {e : r → n} (he : Function.Injective e) (hη : ∀ i, 0 < η (e i)) :
    (balancingBasis L Y η e)ᵀ * balancingBasis U Z η e = 1 := by
  have hf : (L * Y)ᵀ * (U * Z) = diagonal η := by
    have hs := congrArg Matrix.transpose h
    simp only [transpose_mul, transpose_transpose, diagonal_transpose] at hs
    calc
      _ = Yᵀ * ((Lᵀ * U) * Z) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = (Yᵀ * Y) * (diagonal η * (Zᵀ * Z)) := by
        rw [hs]
        simp only [Matrix.mul_assoc]
      _ = diagonal η := by
        rw [(mem_orthogonalGroup_iff' _ _).mp hY, (mem_orthogonalGroup_iff' _ _).mp hZ,
          Matrix.one_mul, Matrix.mul_one]
  have hr := congrArg (fun M : Matrix n n ℝ => M.submatrix e e) hf
  rw [submatrix_mul _ _ e id e Function.bijective_id, submatrix_diagonal η e he] at hr
  let d := fun i => (√(η (e i)))⁻¹
  calc
    _ = diagonal d * (((L * Y)ᵀ).submatrix e id * (U * Z).submatrix id e) * diagonal d := by
      rw [balancingBasis_def, balancingBasis_def, mul_submatrix_id_left L Y e,
        mul_submatrix_id_left U Z e]
      simp only [d, transpose_mul, diagonal_transpose, transpose_submatrix, Matrix.mul_assoc]
    _ = diagonal d * diagonal (η ∘ e) * diagonal d := by rw [hr]
    _ = 1 := by
      rw [diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one, diagonal_eq_diagonal_iff]
      intro i
      simp only [d, Function.comp_apply]
      rw [mul_comm _ (η (e i)), mul_assoc, ← mul_inv, Real.mul_self_sqrt (hη i).le,
        mul_inv_cancel₀ (hη i).ne']

/-- The projected controllability Lyapunov equation. It holds with arbitrary column
selection, even if a selected singular value vanishes. Only orthogonality on the test side
is needed. -/
theorem balancingBasis_lyapunov [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hP : A * (U * Uᵀ) + U * Uᵀ * Aᵀ + B * Bᵀ = 0)
    (hY : Y ∈ orthogonalGroup n ℝ) (h : Uᵀ * L = Z * diagonal η * Yᵀ) (e : r → n) :
    (balancingBasis L Y η e)ᵀ * A * balancingBasis U Z η e * diagonal (η ∘ e) +
      diagonal (η ∘ e) * ((balancingBasis L Y η e)ᵀ * A * balancingBasis U Z η e)ᵀ +
      (balancingBasis L Y η e)ᵀ * B * ((balancingBasis L Y η e)ᵀ * B)ᵀ = 0 := by
  let W := balancingBasis L Y η e
  have hw := mul_transpose_mul_balancingBasis hY h e
  have ht := congrArg Matrix.transpose hw
  simp only [transpose_mul, transpose_transpose, diagonal_transpose] at ht
  calc
    _ = Wᵀ * A * (U * Uᵀ * W) + Wᵀ * (U * Uᵀ) * Aᵀ * W + Wᵀ * B * (Wᵀ * B)ᵀ := by
      simp only [W]
      rw [hw, ht]
      simp only [Matrix.mul_assoc, transpose_mul, transpose_transpose]
    _ = Wᵀ * (A * (U * Uᵀ) + U * Uᵀ * Aᵀ + B * Bᵀ) * W := by
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, transpose_mul,
        transpose_transpose]
    _ = 0 := by rw [hP, Matrix.mul_zero, Matrix.zero_mul]

/-- The projected observability Lyapunov equation follows from the controllability
equation for the transposed system. Only the trial-side orthogonality is needed. -/
theorem balancingBasis_lyapunov_transpose [Fintype q] {A : Matrix n n ℝ} {C : Matrix q n ℝ}
    (hQ : Aᵀ * (L * Lᵀ) + L * Lᵀ * A + Cᵀ * C = 0)
    (hZ : Z ∈ orthogonalGroup n ℝ) (h : Uᵀ * L = Z * diagonal η * Yᵀ) (e : r → n) :
    ((balancingBasis L Y η e)ᵀ * A * balancingBasis U Z η e)ᵀ * diagonal (η ∘ e) +
      diagonal (η ∘ e) * ((balancingBasis L Y η e)ᵀ * A * balancingBasis U Z η e) +
      (C * balancingBasis U Z η e)ᵀ * (C * balancingBasis U Z η e) = 0 := by
  have ht : Lᵀ * U = Y * diagonal η * Zᵀ := by
    simpa only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc] using
      congrArg Matrix.transpose h
  have hdual := balancingBasis_lyapunov (A := Aᵀ) (B := Cᵀ)
    (by simpa only [transpose_transpose] using hQ) hZ ht e
  simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using hdual

end Matrix
