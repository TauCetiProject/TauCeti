/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Eigenvalues.Order
import Mathlib.LinearAlgebra.Matrix.Hadamard

/-!
# Schur's lower eigenvalue bound for Hadamard products

For positive-semidefinite matrices `A` and `B` over an `RCLike` field, every eigenvalue of the
Hadamard (entrywise) product `A ⊙ B` is at least `λ_min(A) · minᵢ bᵢᵢ`. The proof is in the
Loewner order: if `a • 1 ≤ A` then `A - a • 1` is positive semidefinite, so by Schur's product
theorem `(A - a • 1) ⊙ B = A ⊙ B - a • diagonal (bᵢᵢ)` is too, and `a • diagonal (bᵢᵢ)` dominates
`(a * d) • 1` when `0 ≤ a` and `d ≤ bᵢᵢ` for every `i`.

## Main results

* `Matrix.PosSemidef.hadamard_sub_mul_smul_one`: if `a • 1 ≤ A` with `0 ≤ a`, `B` is positive
  semidefinite and `d ≤ re bᵢᵢ` for every `i`, then `(a * d) • 1 ≤ A ⊙ B`.
* `Matrix.PosSemidef.iInf_mul_iInf_le_eigenvalues₀_hadamard`: **Schur's lower eigenvalue
  bound**, `λ_min(A) · minᵢ re bᵢᵢ ≤ λₖ(A ⊙ B)` for every `k`.

## References

* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  Theorem 5.3.4, p. 316.
* I. Schur, Bemerkungen zur Theorie der beschränkten Bilinearformen mit unendlich vielen
  Veränderlichen, *J. Reine Angew. Math.* 140 (1911), 1–28.
-/

public section

open scoped ComplexOrder

namespace Matrix

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι 𝕜}

omit [Fintype ι] in
/-- **Loewner form of Schur's bound.** If `A - a • 1` is positive semidefinite (`a • 1 ≤ A`) with
`0 ≤ a`, `B` is positive semidefinite and `d ≤ re (B i i)` for every `i`, then
`A ⊙ B - (a * d) • 1` is positive semidefinite (`(a * d) • 1 ≤ A ⊙ B`). -/
theorem PosSemidef.hadamard_sub_mul_smul_one {a d : ℝ}
    (hA : (A - a • (1 : Matrix ι ι 𝕜)).PosSemidef) (ha : 0 ≤ a) (hB : B.PosSemidef)
    (hd : ∀ i, d ≤ RCLike.re (B i i)) :
    (A ⊙ B - (a * d) • (1 : Matrix ι ι 𝕜)).PosSemidef := by
  -- Schur's product theorem: `(A - a • 1) ⊙ B = A ⊙ B - a • diagonal (B i i)` is positive
  -- semidefinite.
  have h₁ := hA.hadamard hB
  have e : (A - a • (1 : Matrix ι ι 𝕜)) ⊙ B + a • diagonal B.diag = A ⊙ B := by
    rw [← one_hadamard, ← smul_hadamard, ← add_hadamard, sub_add_cancel]
  -- The diagonal matrix with entries `B i i - d` is positive semidefinite.
  have h₂ : (diagonal B.diag - d • (1 : Matrix ι ι 𝕜)).PosSemidef := by
    rw [← diagonal_one, ← diagonal_smul, diagonal_sub, posSemidef_diagonal_iff]
    intro i
    have hi := hB.diag_nonneg (i := i)
    rw [RCLike.nonneg_iff] at hi ⊢
    simp only [diag_apply, Pi.smul_apply, RCLike.real_smul_eq_coe_mul, mul_one, map_sub,
      RCLike.ofReal_re, RCLike.ofReal_im, sub_nonneg, sub_zero]
    exact ⟨hd i, hi.2⟩
  have h := h₁.add (h₂.smul ha)
  rwa [smul_sub, smul_smul, ← add_sub_assoc, e] at h

/-- **Schur's lower eigenvalue bound.** For positive-semidefinite `A` and `B`, every sorted
eigenvalue of the Hadamard product `A ⊙ B` is at least the least eigenvalue of `A` times the least
diagonal entry of `B`. -/
theorem PosSemidef.iInf_mul_iInf_le_eigenvalues₀_hadamard (hA : A.PosSemidef) (hB : B.PosSemidef)
    (k : Fin (Fintype.card ι)) :
    (⨅ j, hA.isHermitian.eigenvalues₀ j) * (⨅ i, RCLike.re (B i i)) ≤
      (hA.hadamard hB).isHermitian.eigenvalues₀ k := by
  have : Nonempty (Fin (Fintype.card ι)) := ⟨k⟩
  have hlow : ∀ j, ⨅ j, hA.isHermitian.eigenvalues₀ j ≤ hA.isHermitian.eigenvalues₀ j :=
    ciInf_le (Set.finite_range _).bddBelow
  have h := PosSemidef.hadamard_sub_mul_smul_one
    ((hA.isHermitian.posSemidef_sub_smul_one_iff _).2 hlow)
    (le_ciInf hA.eigenvalues₀_nonneg) hB (ciInf_le (Set.finite_range _).bddBelow)
  exact ((hA.hadamard hB).isHermitian.posSemidef_sub_smul_one_iff _).1 h k

end Matrix
