/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.MatrixTree
import TauCeti.LinearAlgebra.Matrix.Determinant.RankOne

/-!
# Rooted forests of the complete graph

On `n` vertices, the spanning forests of the complete graph rooted at a set `R` of `k` vertices
number `k nⁿ⁻ᵏ⁻¹`. In the division-free form proved here, `n · #forests = k nⁿ⁻ᵏ`, the count also
covers `k = n`, where the only such forest is the empty one, and `k = 0`, where there is none on a
nonempty vertex set. For a single root `R = {q}` the forests are the spanning trees
(`SimpleGraph.rootedForests_singleton`), so the case `k = 1` is Cayley's count `nⁿ⁻²` in the form
`n · #trees = nⁿ⁻¹`.

## Main results

* `SimpleGraph.natCast_mul_det_submatrix_lapMatrix_top`: over every commutative ring, `n` times
  the principal minor of the Laplacian of the complete graph off a set of `k` vertices is
  `k nⁿ⁻ᵏ`.
* `SimpleGraph.mul_card_rootedForests_top`: on `n` vertices, `n` times the number of spanning
  forests of the complete graph rooted at a set of `k` vertices is `k nⁿ⁻ᵏ`.

## Implementation notes

The count is the rooted-forest theorem (`SimpleGraph.det_submatrix_lapMatrix`) evaluated on the
complete graph. Its Laplacian is `n I - J`, with `J` the all-ones matrix, so the principal minor
off `R` is `det (n I_m - J_m)` for `m = n - k`, which is `nᵐ - m nᵐ⁻¹` by the matrix determinant
lemma `Matrix.det_smul_one_add_vecMulVec`; multiplied by `n` it is `k nᵐ`.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999,
  Proposition 5.3.2, p. 26.
-/

public section

open Finset Matrix

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Over every commutative ring, `n` times the principal minor of the Laplacian `n I - J` of the
complete graph on `n` vertices, taken off a set `R` of `k` vertices, is `k nⁿ⁻ᵏ`. -/
theorem natCast_mul_det_submatrix_lapMatrix_top (K : Type*) [CommRing K] (R : Finset V) :
    (Fintype.card V : K) *
        (((⊤ : SimpleGraph V).lapMatrix K).submatrix (fun x : {x // x ∉ R} => x.val)
          fun x => x.val).det =
      #R * (Fintype.card V : K) ^ (Fintype.card V - #R) := by
  have hm : Fintype.card {x // x ∉ R} + #R = Fintype.card V := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Nat.sub_add_cancel R.card_le_univ]
  -- The principal minor of `n I - J` is `n I_m - J_m`, a scalar matrix plus a rank-one matrix.
  have hL : ((⊤ : SimpleGraph V).lapMatrix K).submatrix (fun x : {x // x ∉ R} => x.val)
      (fun x => x.val) =
        (Fintype.card V : K) • (1 : Matrix {x // x ∉ R} {x // x ∉ R} K) +
          vecMulVec (fun _ => -1) fun _ => 1 := by
    ext i j
    rcases eq_or_ne i j with rfl | h
    · simp [vecMulVec_apply, Matrix.natCast_apply, sub_eq_add_neg]
    · simp [vecMulVec_apply, Matrix.natCast_apply, one_apply_ne h, Subtype.val_injective.ne h]
  rw [hL, det_smul_one_add_vecMulVec, ← hm, Nat.add_sub_cancel]
  simp only [dotProduct, mul_one, sum_const, card_univ, nsmul_eq_mul, mul_neg]
  -- With `m = n - k`, it remains that `n (nᵐ - m nᵐ⁻¹) = k nᵐ` for `n = m + k`.
  generalize Fintype.card {x // x ∉ R} = m
  cases m with
  | zero => simp
  | succ m => simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ]; ring

/-- **Forests with prescribed roots.** On `n` vertices, the spanning forests of the complete graph
rooted at a set `R` of `k` vertices number `k nⁿ⁻ᵏ⁻¹`, in the division-free form
`n · #forests = k nⁿ⁻ᵏ`, which also covers `k = n`. -/
theorem mul_card_rootedForests_top (R : Finset V) :
    Fintype.card V * #((⊤ : SimpleGraph V).rootedForests R) =
      #R * Fintype.card V ^ (Fintype.card V - #R) := by
  have h := natCast_mul_det_submatrix_lapMatrix_top ℤ R
  rw [det_submatrix_lapMatrix] at h
  exact_mod_cast h

end SimpleGraph
