/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Block
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Isotropic.Basic
public import TauCeti.Analysis.InnerProductSpace.AlgebraicCurvature.Reaction.Basic
import Mathlib.Algebra.Order.Star.Real
import TauCeti.LinearAlgebra.Matrix.PosSemidef.LDL

/-!
# The complement block of the isotropic expression of the reaction

Let `r` be a four-tensor on a real inner product space `V` and `e` a four-frame. Writing the
reaction tensor `Q(r)` as a contraction over an orthonormal basis `b`
(`TauCeti.FourTensor.reactionTensor_apply_orthonormalBasis`), the isotropic expression
`Q(r)₀₂₀₂ + Q(r)₀₃₀₃ + Q(r)₁₂₁₂ + Q(r)₁₃₁₃ - 2 Q(r)₀₁₂₃` of `Q(r)` at `e` is a double sum, over the
basis indices `p, q`, of a quantity `reactionIsotropicTerm r e (b p) (b q)`
(`TauCeti.FourTensor.isotropicExpression_reactionTensor`).

When `e` extends to an orthonormal basis `(e, f)`, this double sum splits into a frame block, two
mixed blocks and the complement block over pairs of vectors of `f`. Brendle and Schoen show that
nonnegative isotropic curvature is preserved by the reaction by treating these blocks separately.
For the complement block they introduce the matrices, indexed by the vectors of `f`,

* `A_pq = r(e₀, f_p, e₀, f_q) + r(e₁, f_p, e₁, f_q)`,
* `B_pq = r(e₂, f_p, e₂, f_q) + r(e₃, f_p, e₃, f_q)`,
* `C_pq = r(e₂, f_p, e₀, f_q) + r(e₃, f_p, e₁, f_q)`,
* `D_pq = r(e₃, f_p, e₀, f_q) - r(e₂, f_p, e₁, f_q)`,
* `E_pq = r(e₀, e₁, f_p, f_q)`, `F_pq = r(e₂, e₃, f_p, f_q)`

(`TauCeti.FourTensor.isotropicComplementA`, …, `TauCeti.FourTensor.isotropicComplementF`), and
the block matrix `L = [[B, -F, -C, -D], [F, B, D, -C], [-Cᵀ, Dᵀ, A, -E], [-Dᵀ, -Cᵀ, E, A]]`
(`TauCeti.FourTensor.isotropicComplementMatrix`). At an orthonormal four-frame where a tensor
with nonnegative isotropic curvature has vanishing isotropic expression, Brendle and Schoen deduce
from the second variation of the isotropic expression that `L` is positive semidefinite; that
deduction is not part of this file, which takes positive semidefiniteness as a hypothesis.

For an algebraic curvature tensor, the first Bianchi identity rewrites the complement block as
`2 (tr(AB) + tr(EF) - tr(C²) - tr(D²))` plus a sum of squares, and with the signed block
permutation `U = [[0, 0, 1, 0], [0, 0, 0, -1], [-1, 0, 0, 0], [0, 1, 0, 0]]` the trace expression
is `tr(L U L Uᵀ) / 4`, the trace pairing of the two positive semidefinite matrices `L` and
`U L Uᵀ` (`TauCeti.FourTensor.trace_pairing_isotropicComplementMatrix`). So the complement block
is nonnegative whenever `L` is positive semidefinite
(`TauCeti.FourTensor.IsAlgebraicCurvature.sum_reactionIsotropicTerm_nonneg`). The family `f` need
not be orthonormal here, and an empty family (dimension four) gives an empty block.

## Main definitions

* `TauCeti.FourTensor.reactionIsotropicTerm`: the contribution of a pair of basis vectors to the
  isotropic expression of the reaction tensor.
* `TauCeti.FourTensor.isotropicComplementA`, …, `TauCeti.FourTensor.isotropicComplementF`: the
  Brendle–Schoen blocks `A`, …, `F`.
* `TauCeti.FourTensor.isotropicComplementMatrix`: the Brendle–Schoen block matrix `L`.

## Main statements

* `TauCeti.FourTensor.isotropicExpression_reactionTensor`: the isotropic expression of `Q(r)` as a
  double sum of `reactionIsotropicTerm` over any orthonormal basis.
* `TauCeti.FourTensor.trace_pairing_isotropicComplementMatrix`: the trace pairing
  `tr(Uᵀ L U L) = 4 (tr(AB) + tr(EF) - tr(C²) - tr(D²))`.
* `TauCeti.FourTensor.IsAlgebraicCurvature.sum_reactionIsotropicTerm_nonneg`: the complement block
  is nonnegative when `L` is positive semidefinite.

## References

* S. Brendle and R. Schoen, *Manifolds with 1/4-pinched curvature are space forms*,
  J. Amer. Math. Soc. 22 (2009), 287–307, Section 2.
-/

public section

open Matrix

noncomputable section

namespace TauCeti.FourTensor

section Term

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The contribution of the pair `(x, y)` to the isotropic expression of the reaction tensor at the
four-frame `e`: the `(x, y)`-summand of the contractions defining `Q(r)₀₂₀₂ + Q(r)₀₃₀₃ + Q(r)₁₂₁₂
+ Q(r)₁₃₁₃ - 2 Q(r)₀₁₂₃`, where
`Q(r)_ijkl = ∑_pq r_ijpq r_klpq + 2 ∑_pq r_ipkq r_jplq - 2 ∑_pq r_iplq r_jpkq`. -/
def reactionIsotropicTerm (r : FourTensor V) (e : Fin 4 → V) (x y : V) : ℝ :=
  (r ![e 0, e 2, x, y] * r ![e 0, e 2, x, y] + 2 * (r ![e 0, x, e 0, y] * r ![e 2, x, e 2, y]) -
      2 * (r ![e 0, x, e 2, y] * r ![e 2, x, e 0, y])) +
    (r ![e 0, e 3, x, y] * r ![e 0, e 3, x, y] + 2 * (r ![e 0, x, e 0, y] * r ![e 3, x, e 3, y]) -
      2 * (r ![e 0, x, e 3, y] * r ![e 3, x, e 0, y])) +
    (r ![e 1, e 2, x, y] * r ![e 1, e 2, x, y] + 2 * (r ![e 1, x, e 1, y] * r ![e 2, x, e 2, y]) -
      2 * (r ![e 1, x, e 2, y] * r ![e 2, x, e 1, y])) +
    (r ![e 1, e 3, x, y] * r ![e 1, e 3, x, y] + 2 * (r ![e 1, x, e 1, y] * r ![e 3, x, e 3, y]) -
      2 * (r ![e 1, x, e 3, y] * r ![e 3, x, e 1, y])) -
    2 * (r ![e 0, e 1, x, y] * r ![e 2, e 3, x, y] +
      2 * (r ![e 0, x, e 2, y] * r ![e 1, x, e 3, y]) -
      2 * (r ![e 0, x, e 3, y] * r ![e 1, x, e 2, y]))

/-- Defining formula for `reactionIsotropicTerm`. -/
theorem reactionIsotropicTerm_def (r : FourTensor V) (e : Fin 4 → V) (x y : V) :
    reactionIsotropicTerm r e x y =
      (r ![e 0, e 2, x, y] * r ![e 0, e 2, x, y] +
          2 * (r ![e 0, x, e 0, y] * r ![e 2, x, e 2, y]) -
          2 * (r ![e 0, x, e 2, y] * r ![e 2, x, e 0, y])) +
        (r ![e 0, e 3, x, y] * r ![e 0, e 3, x, y] +
          2 * (r ![e 0, x, e 0, y] * r ![e 3, x, e 3, y]) -
          2 * (r ![e 0, x, e 3, y] * r ![e 3, x, e 0, y])) +
        (r ![e 1, e 2, x, y] * r ![e 1, e 2, x, y] +
          2 * (r ![e 1, x, e 1, y] * r ![e 2, x, e 2, y]) -
          2 * (r ![e 1, x, e 2, y] * r ![e 2, x, e 1, y])) +
        (r ![e 1, e 3, x, y] * r ![e 1, e 3, x, y] +
          2 * (r ![e 1, x, e 1, y] * r ![e 3, x, e 3, y]) -
          2 * (r ![e 1, x, e 3, y] * r ![e 3, x, e 1, y])) -
        2 * (r ![e 0, e 1, x, y] * r ![e 2, e 3, x, y] +
          2 * (r ![e 0, x, e 2, y] * r ![e 1, x, e 3, y]) -
          2 * (r ![e 0, x, e 3, y] * r ![e 1, x, e 2, y])) :=
  (rfl)

section Blocks

variable {κ : Type*} (r : FourTensor V) (e : Fin 4 → V) (f : κ → V)

/-- The Brendle–Schoen block `A_pq = r(e₀, f_p, e₀, f_q) + r(e₁, f_p, e₁, f_q)`. -/
def isotropicComplementA : Matrix κ κ ℝ :=
  of fun p q ↦ r ![e 0, f p, e 0, f q] + r ![e 1, f p, e 1, f q]

@[simp]
theorem isotropicComplementA_apply (p q : κ) :
    isotropicComplementA r e f p q = r ![e 0, f p, e 0, f q] + r ![e 1, f p, e 1, f q] :=
  (rfl)

/-- The Brendle–Schoen block `B_pq = r(e₂, f_p, e₂, f_q) + r(e₃, f_p, e₃, f_q)`. -/
def isotropicComplementB : Matrix κ κ ℝ :=
  of fun p q ↦ r ![e 2, f p, e 2, f q] + r ![e 3, f p, e 3, f q]

@[simp]
theorem isotropicComplementB_apply (p q : κ) :
    isotropicComplementB r e f p q = r ![e 2, f p, e 2, f q] + r ![e 3, f p, e 3, f q] :=
  (rfl)

/-- The Brendle–Schoen block `C_pq = r(e₂, f_p, e₀, f_q) + r(e₃, f_p, e₁, f_q)`. -/
def isotropicComplementC : Matrix κ κ ℝ :=
  of fun p q ↦ r ![e 2, f p, e 0, f q] + r ![e 3, f p, e 1, f q]

@[simp]
theorem isotropicComplementC_apply (p q : κ) :
    isotropicComplementC r e f p q = r ![e 2, f p, e 0, f q] + r ![e 3, f p, e 1, f q] :=
  (rfl)

/-- The Brendle–Schoen block `D_pq = r(e₃, f_p, e₀, f_q) - r(e₂, f_p, e₁, f_q)`. -/
def isotropicComplementD : Matrix κ κ ℝ :=
  of fun p q ↦ r ![e 3, f p, e 0, f q] - r ![e 2, f p, e 1, f q]

@[simp]
theorem isotropicComplementD_apply (p q : κ) :
    isotropicComplementD r e f p q = r ![e 3, f p, e 0, f q] - r ![e 2, f p, e 1, f q] :=
  (rfl)

/-- The Brendle–Schoen block `E_pq = r(e₀, e₁, f_p, f_q)`. -/
def isotropicComplementE : Matrix κ κ ℝ :=
  of fun p q ↦ r ![e 0, e 1, f p, f q]

@[simp]
theorem isotropicComplementE_apply (p q : κ) :
    isotropicComplementE r e f p q = r ![e 0, e 1, f p, f q] :=
  (rfl)

/-- The Brendle–Schoen block `F_pq = r(e₂, e₃, f_p, f_q)`. -/
def isotropicComplementF : Matrix κ κ ℝ :=
  of fun p q ↦ r ![e 2, e 3, f p, f q]

@[simp]
theorem isotropicComplementF_apply (p q : κ) :
    isotropicComplementF r e f p q = r ![e 2, e 3, f p, f q] :=
  (rfl)

/-- The Brendle–Schoen block matrix of `r` at the four-frame `e` and the family `f`:
`[[B, -F, -C, -D], [F, B, D, -C], [-Cᵀ, Dᵀ, A, -E], [-Dᵀ, -Cᵀ, E, A]]`, with the blocks
`A = isotropicComplementA r e f`, …, `F = isotropicComplementF r e f`. -/
def isotropicComplementMatrix : Matrix ((κ ⊕ κ) ⊕ (κ ⊕ κ)) ((κ ⊕ κ) ⊕ (κ ⊕ κ)) ℝ :=
  fromBlocks
    (fromBlocks (isotropicComplementB r e f) (-isotropicComplementF r e f)
      (isotropicComplementF r e f) (isotropicComplementB r e f))
    (fromBlocks (-isotropicComplementC r e f) (-isotropicComplementD r e f)
      (isotropicComplementD r e f) (-isotropicComplementC r e f))
    (fromBlocks (-(isotropicComplementC r e f)ᵀ) (isotropicComplementD r e f)ᵀ
      (-(isotropicComplementD r e f)ᵀ) (-(isotropicComplementC r e f)ᵀ))
    (fromBlocks (isotropicComplementA r e f) (-isotropicComplementE r e f)
      (isotropicComplementE r e f) (isotropicComplementA r e f))

/-- Defining formula for `isotropicComplementMatrix` as a block matrix. -/
theorem isotropicComplementMatrix_def :
    isotropicComplementMatrix r e f =
      fromBlocks
        (fromBlocks (isotropicComplementB r e f) (-isotropicComplementF r e f)
          (isotropicComplementF r e f) (isotropicComplementB r e f))
        (fromBlocks (-isotropicComplementC r e f) (-isotropicComplementD r e f)
          (isotropicComplementD r e f) (-isotropicComplementC r e f))
        (fromBlocks (-(isotropicComplementC r e f)ᵀ) (isotropicComplementD r e f)ᵀ
          (-(isotropicComplementD r e f)ᵀ) (-(isotropicComplementC r e f)ᵀ))
        (fromBlocks (isotropicComplementA r e f) (-isotropicComplementE r e f)
          (isotropicComplementE r e f) (isotropicComplementA r e f)) :=
  (rfl)

/-- For a bivector-symmetric `r` the blocks `A` and `B` are symmetric and `E` and `F` are
antisymmetric, so the Brendle–Schoen block matrix is symmetric. -/
theorem IsBivectorSymmetric.isHermitian_isotropicComplementMatrix {r : FourTensor V}
    (hr : IsBivectorSymmetric r) : (isotropicComplementMatrix r e f).IsHermitian := by
  ext ((p | p) | (p | p)) ((q | q) | (q | q)) <;>
    simp [isotropicComplementMatrix_def, hr.swap_pairs _ (f q) _ (f p),
      hr.antisymm_last _ _ (f q) (f p)]

/-- **The trace pairing of the Brendle–Schoen block matrix.** With the signed block permutation
`U = [[0, 0, 1, 0], [0, 0, 0, -1], [-1, 0, 0, 0], [0, 1, 0, 0]]` and
`L = isotropicComplementMatrix r e f`, `tr(Uᵀ L U L) = 4 (tr(AB) + tr(EF) - tr(C²) - tr(D²))`. -/
theorem trace_pairing_isotropicComplementMatrix [Fintype κ] [DecidableEq κ] :
    letI U : Matrix ((κ ⊕ κ) ⊕ (κ ⊕ κ)) ((κ ⊕ κ) ⊕ (κ ⊕ κ)) ℝ :=
      fromBlocks 0 (fromBlocks 1 0 0 (-1)) (fromBlocks (-1) 0 0 1) 0
    (Uᵀ * isotropicComplementMatrix r e f * U * isotropicComplementMatrix r e f).trace =
      4 * ((isotropicComplementA r e f * isotropicComplementB r e f).trace +
        (isotropicComplementE r e f * isotropicComplementF r e f).trace -
        (isotropicComplementC r e f * isotropicComplementC r e f).trace -
        (isotropicComplementD r e f * isotropicComplementD r e f).trace) := by
  simp only [isotropicComplementMatrix_def, fromBlocks_transpose, fromBlocks_multiply,
    trace_fromBlocks, transpose_zero, transpose_one, transpose_neg, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg,
    add_zero, zero_add, neg_zero, trace_neg, trace_add, trace_transpose_mul]
  rw [trace_mul_comm (isotropicComplementB r e f), trace_mul_comm (isotropicComplementF r e f)]
  ring

end Blocks

/-- The quantity whose antisymmetrisation in `(x, y)` is the remainder of the complement-block
identity `IsAlgebraicCurvature.reactionIsotropicTerm_eq`; it cancels from the double sum. -/
private def reactionIsotropicSkew (r : FourTensor V) (e : Fin 4 → V) (x y : V) : ℝ :=
  2 * (r ![e 2, x, e 0, y] * r ![e 3, x, e 1, y] - r ![e 3, x, e 0, y] * r ![e 2, x, e 1, y])

/-- Pointwise form of the complement-block identity: up to the term
`reactionIsotropicSkew r e x y - reactionIsotropicSkew r e y x`, antisymmetric under exchanging
`x` and `y`, `reactionIsotropicTerm r e x y` is twice the `(x, y)`-summand of
`tr(AB) + tr(EF) - tr(C²) - tr(D²)` plus two squares. -/
private theorem IsAlgebraicCurvature.reactionIsotropicTerm_eq {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (e : Fin 4 → V) (x y : V) :
    reactionIsotropicTerm r e x y =
      2 * ((r ![e 0, x, e 0, y] + r ![e 1, x, e 1, y]) *
            (r ![e 2, y, e 2, x] + r ![e 3, y, e 3, x]) +
          r ![e 0, e 1, x, y] * r ![e 2, e 3, y, x] -
          (r ![e 2, x, e 0, y] + r ![e 3, x, e 1, y]) *
            (r ![e 2, y, e 0, x] + r ![e 3, y, e 1, x]) -
          (r ![e 3, x, e 0, y] - r ![e 2, x, e 1, y]) *
            (r ![e 3, y, e 0, x] - r ![e 2, y, e 1, x])) +
        ((r ![e 0, e 2, x, y] - r ![e 1, e 3, x, y]) ^ 2 +
          (r ![e 0, e 3, x, y] + r ![e 1, e 2, x, y]) ^ 2) +
        (reactionIsotropicSkew r e x y - reactionIsotropicSkew r e y x) := by
  -- The first Bianchi identity in the form `r(a, c, x, y) = r(a, x, c, y) - r(c, x, a, y)`.
  have hb (a c : V) : r ![a, c, x, y] = r ![a, x, c, y] - r ![c, x, a, y] := by
    linear_combination hr.cyclic_eq_zero a c x y - hr.antisymm_first x a c y
  rw [reactionIsotropicTerm_def, reactionIsotropicSkew, reactionIsotropicSkew,
    hr.swap_pairs (e 2) y (e 2) x, hr.swap_pairs (e 3) y (e 3) x,
    hr.swap_pairs (e 2) y (e 0) x, hr.swap_pairs (e 3) y (e 1) x, hr.swap_pairs (e 3) y (e 0) x,
    hr.swap_pairs (e 2) y (e 1) x, hr.antisymm_last (e 2) (e 3) y x, hb (e 0) (e 2), hb (e 0) (e 3),
    hb (e 1) (e 2), hb (e 1) (e 3)]
  ring

variable {κ : Type*} [Fintype κ]

/-- **The complement block of the isotropic expression of the reaction is nonnegative** when the
Brendle–Schoen block matrix `L = isotropicComplementMatrix r e f` is positive semidefinite. The
block is `2 (tr(AB) + tr(EF) - tr(C²) - tr(D²))` plus a sum of squares, and the trace expression is
`tr(Uᵀ L U L) / 4` (`trace_pairing_isotropicComplementMatrix`). -/
theorem IsAlgebraicCurvature.sum_reactionIsotropicTerm_nonneg {r : FourTensor V}
    (hr : IsAlgebraicCurvature r) (e : Fin 4 → V) (f : κ → V)
    (hL : (isotropicComplementMatrix r e f).PosSemidef) :
    0 ≤ ∑ p, ∑ q, reactionIsotropicTerm r e (f p) (f q) := by
  classical
  have htrace := hL.trace_transpose_mul_mul_mul_nonneg hL
    (fromBlocks 0 (fromBlocks 1 0 0 (-1)) (fromBlocks (-1) 0 0 1) 0)
  rw [trace_pairing_isotropicComplementMatrix] at htrace
  -- Summing the pointwise identity, the antisymmetric remainder cancels: exchanging the order
  -- of summation turns its double sum into its own negative.
  have hskew : ∑ p, ∑ q, (reactionIsotropicSkew r e (f p) (f q) -
      reactionIsotropicSkew r e (f q) (f p)) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [Finset.sum_comm, sub_self]
  have hsum : ∑ p, ∑ q, reactionIsotropicTerm r e (f p) (f q) =
      2 * ((isotropicComplementA r e f * isotropicComplementB r e f).trace +
          (isotropicComplementE r e f * isotropicComplementF r e f).trace -
          (isotropicComplementC r e f * isotropicComplementC r e f).trace -
          (isotropicComplementD r e f * isotropicComplementD r e f).trace) +
        ∑ p, ∑ q, ((r ![e 0, e 2, f p, f q] - r ![e 1, e 3, f p, f q]) ^ 2 +
          (r ![e 0, e 3, f p, f q] + r ![e 1, e 2, f p, f q]) ^ 2) := by
    simp only [hr.reactionIsotropicTerm_eq, Finset.sum_add_distrib,
      hskew, add_zero]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, trace, diag_apply, Matrix.mul_apply,
      isotropicComplementA_apply, isotropicComplementB_apply, isotropicComplementC_apply,
      isotropicComplementD_apply, isotropicComplementE_apply, isotropicComplementF_apply,
      Finset.sum_add_distrib]
  rw [hsum]
  exact add_nonneg (mul_nonneg zero_le_two (by linarith)) <| Finset.sum_nonneg fun p _ ↦
    Finset.sum_nonneg fun q _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

end Term

section Reaction

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The isotropic expression of the reaction tensor** at a four-frame `e` is the double sum of
`reactionIsotropicTerm r e` over the vectors of any orthonormal basis `b`. -/
theorem isotropicExpression_reactionTensor {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ V)
    (r : FourTensor V) (e : Fin 4 → V) :
    isotropicExpression (reactionTensor r) e = ∑ p, ∑ q, reactionIsotropicTerm r e (b p) (b q) := by
  simp only [isotropicExpression_apply, reactionTensor_apply_orthonormalBasis b,
    reactionIsotropicTerm_def, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]

end Reaction

end TauCeti.FourTensor
