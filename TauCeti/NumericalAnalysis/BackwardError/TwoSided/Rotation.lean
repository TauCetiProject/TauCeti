/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.BackwardError.OrthogonalSimilarity
public import TauCeti.NumericalAnalysis.BackwardError.Rotation

/-!
# Backward error of computed two-sided rotations

A similarity `G B Gᵀ` by a plane rotation `G = givens p q c s` is computed by rotating the columns
of `B` and then the rows of the result, with computed values `c'`, `s'` of `c`, `s`. If
`|c' - c| ≤ η |c|`, `|s' - s| ≤ η |s|` and `2 u < 1`, each pass has relative error at most
`K = √2 ((1 + η) (1 + γ₂) - 1)`, and the computed matrix is `G (B + E) Gᵀ` with
`‖E‖ ≤ (2 K + K²) ‖B‖`. The constant does not depend on the size of the matrix. If `N` such steps
take a real symmetric matrix `A` to a diagonal one, the diagonal entries approximate the
eigenvalues of `A` with error at most `((1 + 2 K + K²)^N - 1) ‖A‖`. All matrix norms are Frobenius
norms (`open scoped Matrix.Norms.Frobenius`).

The two-pass computation model and its backward error proof follow
`TauCeti.IsComputedTwoSidedReflection` and `TauCeti.IsComputedTwoSidedReflection.exists_eq`.

## Main definitions

* `TauCeti.IsComputedTwoSidedRotation u η p q c s B B'`: `B'` is a computed value of
  `G * B * Gᵀ` for the rotation `G = givens p q c s`.

## Main results

* `TauCeti.IsComputedTwoSidedRotation.exists_eq`: the backward error of one two-sided rotation.
* `Matrix.IsHermitian.abs_eigenvalues₀_sub_le_of_isComputedTwoSidedRotation`: the eigenvalue
  error of a diagonalization by two-sided rotations.

## References

* N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, 1st ed., SIAM, 1996,
  Lemma 18.3, p. 367, and Lemmas 18.6–18.7, p. 373.
* J. W. Demmel, *Applied Numerical Linear Algebra*, SIAM, 1997, Theorem 3.5, p. 124, and the
  remark on backward stability, p. 198.
-/

public section

open Matrix
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace TauCeti

/-- `B'` is a computed value of the similarity `G * B * Gᵀ` by the plane rotation
`G = givens p q c s`, where `p ≠ q` and `c² + s² = 1`, under the standard model with unit roundoff
`u`. Both passes use the same computed `c'`, `s'`, of relative error at most `η`: the first rotates
the columns of `B` and gives `C`, the second rotates the rows of `C` and gives `D`. An entry of `B'`
is the one of `D`, or `0` where the exact similarity vanishes. -/
structure IsComputedTwoSidedRotation (u η : ℝ) (p q : ι) (c s : ℝ) (B B' : Matrix ι ι ℝ) :
    Prop where
  /-- The two coordinates of the plane are distinct. -/
  ne : p ≠ q
  /-- The exact `c` and `s` are the cosine and the sine of an angle. -/
  sq_add_sq : c ^ 2 + s ^ 2 = 1
  /-- The computed cosine and sine, and the two computed passes. -/
  exists_passes : ∃ (c' s' : ℝ) (C D : Matrix ι ι ℝ), |c' - c| ≤ η * |c| ∧ |s' - s| ≤ η * |s| ∧
    (∀ j, IsComputedRotation u p q c' s' (B.col j) (C.col j)) ∧
    (∀ i, IsComputedRotation u p q c' s' (C.row i) (D.row i)) ∧
    ∀ i j, B' i j = D i j ∨ B' i j = 0 ∧ (givens p q c s * B * (givens p q c s)ᵀ) i j = 0

/-- **Backward error of a computed two-sided rotation.** If `2 u < 1`, a computed value `B'` of
`G * B * Gᵀ`, `G = givens p q c s`, satisfies `B' = G * (B + E) * Gᵀ` with
`‖E‖ ≤ (2 K + K²) ‖B‖`, where `K = √2 ((1 + η) (1 + γ₂) - 1)`. -/
theorem IsComputedTwoSidedRotation.exists_eq {u η : ℝ} {p q : ι} {c s : ℝ} {B B' : Matrix ι ι ℝ}
    (h : IsComputedTwoSidedRotation u η p q c s B B') (h2 : 2 * u < 1) :
    let K := Real.sqrt 2 * ((1 + η) * (1 + roundingGamma u 2) - 1)
    ∃ E : Matrix ι ι ℝ, B' = givens p q c s * (B + E) * (givens p q c s)ᵀ ∧
      ‖E‖ ≤ (2 * K + K ^ 2) * ‖B‖ := by
  intro K
  obtain ⟨c', s', C, D, hc, hs, hC, hD, hB'⟩ := h.exists_passes
  rw [← conjTranspose_eq_transpose_of_trivial] at hB' ⊢
  refine exists_eq_conj_of_forall_norm_col_row_le (givens_mem_orthogonalGroup h.ne h.sq_add_sq)
    (fun j ↦ (hC j).norm_sub_givens_mulVec_le h.ne h.sq_add_sq hc hs h2) (fun i ↦ ?_) hB'
  rw [conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
  exact (hD i).norm_sub_givens_mulVec_le h.ne h.sq_add_sq hc hs h2

end TauCeti

open TauCeti

/-- **Eigenvalue error of a diagonalization by computed two-sided rotations.** Let `2 u < 1`, let
`B 0` be real symmetric, and let `N` computed two-sided rotations, in any planes and with any
angles, lead from `B 0` to `B N = diagonal d`. With `K = √2 ((1 + η) (1 + γ₂) - 1)` and `Q` the
product `G_(N-1) ⋯ G_0` of the exact rotations, `B 0 + ΔA = Qᵀ * diagonal d * Q` is symmetric for
some `ΔA` with `‖ΔA‖ ≤ ((1 + (2 K + K²))^N - 1) ‖B 0‖`, and the entries of `d`, sorted decreasingly,
differ from the decreasingly sorted eigenvalues of `B 0` by at most the same bound. -/
theorem Matrix.IsHermitian.abs_eigenvalues₀_sub_le_of_isComputedTwoSidedRotation
    {u η : ℝ} {N : ℕ}
    {p q : Fin N → ι} {c s : Fin N → ℝ} {B : Fin (N + 1) → Matrix ι ι ℝ} {d : ι → ℝ}
    (hA : (B 0).IsHermitian)
    (hB : ∀ k : Fin N,
      IsComputedTwoSidedRotation u η (p k) (q k) (c k) (s k) (B k.castSucc) (B k.succ))
    (h2 : 2 * u < 1) (hd : B (Fin.last N) = diagonal d) :
    let K := Real.sqrt 2 * ((1 + η) * (1 + roundingGamma u 2) - 1)
    let Q := (List.ofFn fun k : Fin N ↦ givens (p k.rev) (q k.rev) (c k.rev) (s k.rev)).prod
    ∃ ΔA : Matrix ι ι ℝ, B 0 + ΔA = Qᵀ * diagonal d * Q ∧ (B 0 + ΔA).IsHermitian ∧
      ‖ΔA‖ ≤ ((1 + (2 * K + K ^ 2)) ^ N - 1) * ‖B 0‖ ∧
      ∀ j, |hA.eigenvalues₀ j - (isHermitian_diagonal d).eigenvalues₀ j| ≤
        ((1 + (2 * K + K ^ 2)) ^ N - 1) * ‖B 0‖ := by
  intro _ _
  choose E hBE hE using fun k ↦ (hB k).exists_eq h2
  exact abs_eigenvalues₀_sub_le_of_two_sided_steps hA
    (fun k ↦ givens (p k) (q k) (c k) (s k))
    (fun k ↦ givens_transpose_mul_self (hB k).ne (hB k).sq_add_sq) B E rfl hBE hE hd
