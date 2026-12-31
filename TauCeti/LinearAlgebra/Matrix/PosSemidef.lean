/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.Block.DiagonalPart
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.BilinearForm.PosSemidef
import TauCeti.LinearAlgebra.Matrix.ConjTranspose
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.NegSemidef
import TauCeti.LinearAlgebra.Matrix.Symmetric

/-!
# Positive-semidefinite matrix algebra

This file supplements Mathlib's `Matrix.PosSemidef` API for matrices indexed by arbitrary types.
It provides constant matrices, finite Schur products, Schur powers,
products of weights over unions and symmetric differences of finite sets, the quadratic-form
characterization, and conversion of quadratic forms to nonnegative reals.
It also gives block matrix-vector constraints over commutative star-ordered rings with a
proper star: a null vector of a diagonal block is a null vector of the block above or below it.
In particular, a zero lower-right diagonal block forces both off-diagonal blocks to vanish.
Over the same rings, `0 ≤ A ≤ B` forces every null vector of `B` to be a null vector of `A`.
Over an ordered ring with trivial star, the sum of all entries of a positive-semidefinite matrix
is at most its size times its trace.
Over any partially ordered star ring in which addition is monotone (`AddLeftMono`), a block
diagonal matrix `fromBlocks A 0 0 D` is positive semidefinite exactly when both of its diagonal
blocks are; hence, in the Loewner order, two block matrices with the same off-diagonal blocks
compare exactly when their diagonal blocks do. Neither statement needs finite index types.
Over the same rings, the parallelogram bound `(A - B)ᴴ G (A - B) ≤ 2 (Aᴴ G A + Bᴴ G B)` holds in
the Loewner order for every positive-semidefinite `G`.

The results apply in particular to positive-definite kernels, represented directly as matrices,
but do not depend on Tau Ceti's positive-definite-function theory.

The positive-weights inequality bounds the dot-product square of the weighted vector sum
by the sum of the weighted quadratic forms. Its real case is used in Friedrichs’
stability theorem (P. D. Lax,
*Hyperbolic Partial Differential Equations*, 2006, Theorem 8.1, p. 85), with the weights
`(2n)⁻¹ ± (μ/2) A`, which are positive semidefinite for symmetric `A` with
`n μ |⟪A ξ, ξ⟫| ≤ |ξ|²`.

For the McKay matrix `M` of a finite subgroup of `SU(2)`, the vector of irreducible
dimensions satisfies `M *ᵥ δ = 2 • δ`. The resulting positive semidefiniteness of `2 • 1 - M`
is used in the affine Dynkin classification. When moreover the off-diagonal entries of `M` form a
connected graph, the quadratic form of `2 • 1 - M` vanishes only on the multiples of `δ`, so it is
positive definite on the vectors vanishing at some index. Deleting one index thus leaves a
positive-definite principal submatrix; for the McKay matrix, deleting the trivial representation
in this way is how the McKay graph with its affine node removed is shown to be of finite type.

## References

* R. Steinberg, *Finite subgroups of SU₂, Dynkin diagrams and affine Coxeter elements*,
  Pacific J. Math. 118 (1985), §1.
* J. McKay, *Graphs, singularities, and finite groups* (1980).

## Main declarations

* `TauCeti.star_sum_mulVec_dotProduct_self_le`: the positive-weights inequality.
* `Matrix.IsSymm.posSemidef_smul_one_add` and `Matrix.IsSymm.posSemidef_smul_one_sub`:
  `c ± A` is positive semidefinite when the quadratic form of the real symmetric matrix `A` is
  bounded by `c |ξ|²` from the appropriate side.
* `Matrix.IsSymm.dotProduct_smul_one_sub_mulVec_nonneg_of_pos_eigenvector` and
  `Matrix.IsSymm.posSemidef_smul_one_sub_of_pos_eigenvector`: an eigenvalue with a strictly
  positive eigenvector gives a positive semidefinite shift for a symmetric matrix with
  nonnegative off-diagonal entries.
* `Matrix.IsSymm.dotProduct_smul_one_sub_mulVec_pos_of_pos_eigenvector` and
  `Matrix.IsSymm.posDef_submatrix_smul_one_sub_of_pos_eigenvector`: if moreover the off-diagonal
  entries form a connected graph, the shift is positive definite on the vectors vanishing at some
  index, and its principal submatrix away from any one index is positive definite.
* `Matrix.posSemidef_vecMulVec_self`: the outer product `vecMulVec a a` over a ring with trivial
  star.
* `TauCeti.posSemidef_const_one` and `TauCeti.posSemidef_const_of_nonneg`: constant matrices.
* `TauCeti.posSemidef_iff_finite_sum`: the quadratic-form characterization.
* `Matrix.posSemidef_iff_forall_posSemidef_submatrix`: an arbitrary-index matrix is positive
  semidefinite exactly when all its submatrices at tuples of indices are.
* `Matrix.PosSemidef.sum_entries_nonneg`: the sum of all entries of a finite positive-semidefinite
  matrix is nonnegative.
* `TauCeti.posSemidef_schur_finset_prod` and `Matrix.PosSemidef.hadamard_pow`: finite Schur
  products and Schur powers.
* `Matrix.PosSemidef.sum_sum_mul_nonneg`: the entrywise pairing `∑ i, ∑ j, A i j * B i j` of two
  positive-semidefinite matrices is nonnegative.
* `TauCeti.posSemidef_prod_union`: the matrix `(i, j) ↦ ∏_{a ∈ L i ∪ L j} w a` for weights in
  `[0, 1]`.
* `TauCeti.posSemidef_prod_symmDiff`: the matrix `(i, j) ↦ ∏_{a ∈ L i ∆ L j} w a` for weights in
  `[-1, 1]`.
* `Matrix.PosSemidef.toBlocks₁₁`, `Matrix.PosSemidef.toBlocks₂₂` and
  `Matrix.PosSemidef.overlapping_blocks`: positivity of principal blocks.
* `Matrix.PosSemidef.fromBlocks_zero_zero`: positivity of the block-diagonal matrix
  `fromBlocks A 0 0 D`.
* `Matrix.PosSemidef.toBlocks₁₂_mulVec_eq_zero` and
  `Matrix.PosSemidef.toBlocks₂₁_mulVec_eq_zero`: block null-vector constraints.
* `Matrix.PosSemidef.add_apply_eq_zero_of_two_rows`: two columns that cancel on their two
  principal rows cancel on every row.
* `Matrix.PosSemidef.toBlocks₁₂_eq_zero_of_toBlocks₂₂_eq_zero` and
  `Matrix.PosSemidef.toBlocks₂₁_eq_zero_of_toBlocks₂₂_eq_zero`: zero off-diagonal blocks
  when the lower-right diagonal block is zero.
* `Matrix.PosSemidef.dotProduct_mulVec_le_of_sub`: a positive-semidefinite difference
  orders the two quadratic forms.
* `Matrix.PosSemidef.dotProduct_mulVec_pos_iff`: the form `star x ⬝ᵥ A *ᵥ x` is positive exactly
  where `A *ᵥ x ≠ 0`.
* `Matrix.PosSemidef.neg_two_mul_dotProduct_mulVec_le`: Young's inequality
  `-2 s t xᵀ A y ≤ s² xᵀ A x + t² yᵀ A y`.
* `Matrix.PosSemidef.mulVec_eq_zero_of_posSemidef_sub`: null vectors of `B` are null vectors of
  `A` when `A` and `B - A` are positive semidefinite.
* `Matrix.PosSemidef.sum_sum_le_card_mul_trace`: `∑ i, ∑ j, A i j ≤ card n * trace A`.
* `Matrix.PosSemidef.trace_pos`, `Matrix.PosSemidef.re_trace_pos`: a nonzero
  positive-semidefinite matrix over an `RCLike` field has positive trace.
* `Matrix.PosSemidef.mul_eq_zero_of_forall_diag_conjTranspose_mul_mul_eq_zero`: for
  positive-semidefinite `M` over a proper star-ordered commutative ring, vanishing diagonal
  entries of `Xᴴ * M * X` imply `M * X = 0`.
* `Matrix.PosSemidef.conjTranspose_mul_mul_eq_zero_iff`: for positive-semidefinite `M` over a
  proper star-ordered commutative ring, `Xᴴ * M * X = 0 ↔ M * X = 0`.
* `Matrix.PosSemidef.trace_mul_mul_conjTranspose_eq_zero_iff`: for positive-semidefinite `P`
  over a proper star-ordered commutative ring, `(X * P * Xᴴ).trace = 0 ↔ X * P = 0`.
* `Matrix.PosSemidef.kronecker_one`: tensoring a positive-semidefinite matrix with an identity
  matrix preserves positive semidefiniteness.
* `Matrix.PosSemidef.posDef_of_det_ne_zero`: over a linearly ordered commutative ring with
  trivial star, a positive semidefinite matrix with nonzero determinant is positive definite.
* `Matrix.PosSemidef.posDef_add_smul_one`: adding `t • 1` with `t > 0` to a positive-semidefinite
  matrix makes it positive definite.
* `Matrix.posSemidef_fromBlocks_zero₁₂_zero₂₁_iff`: positivity of a block diagonal matrix.
* `Matrix.PosSemidef.blockDiagonalPart`, `Matrix.PosDef.blockDiagonalPart`: positivity of the
  block diagonal part for a labelling of the indices.
* `Matrix.PosSemidef.posDef_blockDiagonalPart`: the block diagonal part of a positive-semidefinite
  matrix that kills no nonzero vector supported in a block is positive definite.
* `Matrix.fromBlocks_le_fromBlocks_iff`: the Loewner order between block matrices with equal
  off-diagonal blocks.
* `Matrix.PosSemidef.conjTranspose_sub_mul_mul_sub_le`: the parallelogram bound
  `(A - B)ᴴ G (A - B) ≤ 2 (Aᴴ G A + Bᴴ G B)` in the Loewner order.
* `Matrix.posSemidef_conjTranspose_mul_inv_mul`: `Aᴴ (A Aᴴ)⁻¹ A` is positive semidefinite.

## References

* C. Berg, J. P. R. Christensen, P. Ressel, *Harmonic Analysis on Semigroups* (GTM 100, 1984),
  Chapter 3.
* T. W. Anderson, *An Introduction to Multivariate Statistical Analysis*, 3rd ed., 2003,
  Chapter 2 (partitioned covariance matrices and conditional Gaussian distributions).
-/

public section

open Matrix
open scoped ComplexConjugate ComplexOrder

namespace TauCeti

universe u v w

variable {α : Type v}

/-- The constant matrix with value `1` is positive semidefinite. -/
theorem posSemidef_const_one {R : Type u}
    [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R] :
    Matrix.PosSemidef (fun _ _ : α => (1 : R)) := by
  refine (congrArg PosSemidef ?_).mp (posSemidef_vecMulVec_star_self fun _ : α => (1 : R))
  ext
  simp [vecMulVec_apply]

/-- A nonnegative constant gives a positive-semidefinite constant matrix. -/
theorem posSemidef_const_of_nonneg {R : Type u}
    [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    {c : R} (hc : 0 ≤ c) : Matrix.PosSemidef (fun _ _ : α => c) := by
  have heq : (Matrix.diagonal (fun _ : Unit => c)).submatrix (fun _ : α => ())
      (fun _ : α => ()) = fun _ _ : α => c := by ext; simp
  rw [← heq]
  exact (Matrix.PosSemidef.diagonal (fun _ => hc)).submatrix _

/-- The quadratic-form characterization of an arbitrary-index positive-semidefinite matrix:
conjugate symmetry and nonnegativity on every finite family, allowing repeated indices. -/
theorem posSemidef_iff_finite_sum {R : Type u} [Ring R] [PartialOrder R] [StarRing R]
    {K : α → α → R} :
    Matrix.PosSemidef K ↔
      (∀ a b, star (K a b) = K b a) ∧
        ∀ {ι : Type*} [Fintype ι] (v : ι → α) (x : ι → R),
          0 ≤ ∑ i, ∑ j, star (x i) * K (v i) (v j) * x j := by
  refine ⟨fun hK => ⟨fun a b => ?_, ?_⟩, fun ⟨hsymm, hpos⟩ => ?_⟩
  · exact hK.isHermitian.apply b a
  · intro ι _ v x
    simpa only [dotProduct, Matrix.mulVec, Matrix.submatrix, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, mul_assoc] using (hK.submatrix v).dotProduct_mulVec_nonneg x
  refine (Matrix.posSemidef_iff_submatrix_finset (M := Matrix.of K)).mpr fun s => ?_
  -- Realize the finset in the universe quantified over by `hpos`.
  let e : ULift (Fin (Fintype.card s)) ≃ s :=
    Equiv.ulift.trans (Fintype.equivFin s).symm
  refine (Matrix.posSemidef_submatrix_equiv e).mp ?_
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun y => ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.submatrix_apply,
      Matrix.submatrix_apply, Matrix.submatrix_apply, Matrix.of_apply, Matrix.of_apply]
    exact hsymm (e j : α) (e i : α)
  · refine (hpos (ι := ULift (Fin (Fintype.card s)))
      (fun i => (e i : α)) y).trans_eq ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply,
      Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    exact mul_assoc _ _ _

variable {𝕜 : Type u} [RCLike 𝕜]

/-- Finite pointwise Schur products of positive-semidefinite matrices are positive semidefinite. -/
theorem posSemidef_schur_finset_prod {ι : Type w} {s : Finset ι}
    {K : ι → α → α → 𝕜} (hK : ∀ i ∈ s, Matrix.PosSemidef (K i)) :
    Matrix.PosSemidef (fun a b => ∏ i ∈ s, K i a b) := by
  have heq : (∏ i ∈ s, K i) = fun a b => ∏ i ∈ s, K i a b := by ext; simp
  rw [← heq]
  exact Finset.prod_induction K Matrix.PosSemidef
    (fun _ _ hA hB => hA.hadamard hB) posSemidef_const_one hK

/-- For weights `w` in `[0, 1]` and finite sets `L i`, the matrix
`(i, j) ↦ ∏_{a ∈ L i ∪ L j} w a` is positive semidefinite. -/
theorem posSemidef_prod_union {ι : Type w} [DecidableEq α] (L : ι → Finset α)
    {w : α → ℝ} (hw₀ : ∀ a, 0 ≤ w a) (hw₁ : ∀ a, w a ≤ 1) :
    Matrix.PosSemidef (fun i j => ∏ a ∈ L i ∪ L j, w a) := by
  -- The indicator of `a ∉ L i`.
  let χ : α → ι → ℝ := fun a i => if a ∈ L i then 0 else 1
  have hfactor (a : α) :
      Matrix.PosSemidef (fun i j => w a + star (√(1 - w a) * χ a i) * (√(1 - w a) * χ a j)) := by
    have heq : (Matrix.of fun _ _ : ι => w a) +
        vecMulVec (star fun i => √(1 - w a) * χ a i) (fun i => √(1 - w a) * χ a i) =
        Matrix.of fun i j => w a + star (√(1 - w a) * χ a i) * (√(1 - w a) * χ a j) := by
      ext i j
      simp [vecMulVec_apply]
    exact (congrArg PosSemidef heq).mp ((posSemidef_const_of_nonneg (hw₀ a)).add
      (posSemidef_vecMulVec_star_self fun i => √(1 - w a) * χ a i))
  have hterm (i j : ι) (a : α) :
      (w a + star (√(1 - w a) * χ a i) * (√(1 - w a) * χ a j)) =
        if a ∈ L i ∪ L j then w a else 1 := by
    have hsq : √(1 - w a) * √(1 - w a) = 1 - w a := Real.mul_self_sqrt (sub_nonneg.2 (hw₁ a))
    by_cases hi : a ∈ L i <;> by_cases hj : a ∈ L j <;> simp [χ, hi, hj, hsq]
  refine (Matrix.posSemidef_iff_submatrix_finset
    (M := Matrix.of fun i j => ∏ a ∈ L i ∪ L j, w a)).mpr fun t => ?_
  let s : Finset α := t.biUnion L
  have hs (i : t) : L i ⊆ s := fun a ha => Finset.mem_biUnion.mpr ⟨i, i.property, ha⟩
  have heq : ((Matrix.of fun i j => ∏ a ∈ L i ∪ L j, w a).submatrix (↑) (↑) : Matrix t t ℝ) =
      (fun i j : t => ∏ a ∈ s,
        (w a + star (√(1 - w a) * χ a i) * (√(1 - w a) * χ a j))) := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    simp_rw [hterm]
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr (Finset.union_subset (hs i) (hs j))]
  rw [heq]
  exact posSemidef_schur_finset_prod fun a _ => (hfactor a).submatrix Subtype.val

/-- For real weights `w` in `[-1, 1]` and finite sets `L i`, the matrix
`(i, j) ↦ ∏_{a ∈ L i ∆ L j} w a` is positive semidefinite. For constant weight `w ≡ r` this is
the kernel `r ^ #(L i ∆ L j)` of the symmetric-difference metric. -/
theorem posSemidef_prod_symmDiff {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq α] (L : ι → Finset α)
    {w : α → ℝ} (hw : ∀ a, |w a| ≤ 1) :
    Matrix.PosSemidef (fun i j => ((∏ a ∈ symmDiff (L i) (L j), w a : ℝ) : 𝕜)) := by
  -- The sign of `i` at `a`, recording whether `a ∈ L i`.
  let σ : α → ι → ℝ := fun a i => if a ∈ L i then 1 else -1
  -- The factor at `a` is `1` when `a` lies in both or neither of `L i`, `L j`, and `w a` otherwise.
  have hfactor (a : α) : Matrix.PosSemidef (fun i j =>
      (((1 + w a) / 2 : ℝ) : 𝕜) + star ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜) *
        ((√((1 - w a) / 2) * σ a j : ℝ) : 𝕜)) := by
    have hc : (0 : 𝕜) ≤ ((1 + w a) / 2 : ℝ) :=
      RCLike.ofReal_nonneg.2 (by linarith [(abs_le.1 (hw a)).1])
    have heq : (Matrix.of fun _ _ : ι => (((1 + w a) / 2 : ℝ) : 𝕜)) +
        vecMulVec (star fun i => ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜))
          (fun i => ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜)) =
        Matrix.of fun i j => (((1 + w a) / 2 : ℝ) : 𝕜) +
          star ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜) *
            ((√((1 - w a) / 2) * σ a j : ℝ) : 𝕜) := by
      ext i j
      simp [vecMulVec_apply]
    exact (congrArg PosSemidef heq).mp ((posSemidef_const_of_nonneg hc).add
      (posSemidef_vecMulVec_star_self fun i => ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜)))
  have hterm (i j : ι) (a : α) :
      (((1 + w a) / 2 : ℝ) : 𝕜) + star ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜) *
        ((√((1 - w a) / 2) * σ a j : ℝ) : 𝕜) =
        ((if a ∈ symmDiff (L i) (L j) then w a else 1 : ℝ) : 𝕜) := by
    have hsq : √((1 - w a) / 2) * √((1 - w a) / 2) = (1 - w a) / 2 :=
      Real.mul_self_sqrt (by linarith [(abs_le.1 (hw a)).2])
    rw [RCLike.star_def, RCLike.conj_ofReal, ← RCLike.ofReal_mul, ← RCLike.ofReal_add]
    congr 1
    generalize √((1 - w a) / 2) = s at hsq
    by_cases hi : a ∈ L i <;> by_cases hj : a ∈ L j <;>
      simp only [σ, hi, hj, Finset.mem_symmDiff, ↓reduceIte] <;> grind
  refine (Matrix.posSemidef_iff_submatrix_finset
    (M := Matrix.of fun i j => ((∏ a ∈ symmDiff (L i) (L j), w a : ℝ) : 𝕜))).mpr fun t => ?_
  let s : Finset α := t.biUnion L
  have hs (i : t) : L i ⊆ s := fun a ha => Finset.mem_biUnion.mpr ⟨i, i.property, ha⟩
  have heq : ((Matrix.of fun i j => ((∏ a ∈ symmDiff (L i) (L j), w a : ℝ) : 𝕜)).submatrix
      (↑) (↑) : Matrix t t 𝕜) =
      (fun i j : t => ∏ a ∈ s, ((((1 + w a) / 2 : ℝ) : 𝕜) +
        star ((√((1 - w a) / 2) * σ a i : ℝ) : 𝕜) * ((√((1 - w a) / 2) * σ a j : ℝ) : 𝕜))) := by
    ext i j
    simp_rw [Matrix.submatrix_apply, Matrix.of_apply, hterm, ← RCLike.ofReal_prod]
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr
      ((symmDiff_le_sup (a := L i) (b := L j)).trans (Finset.union_subset (hs i) (hs j)))]
  rw [heq]
  exact posSemidef_schur_finset_prod fun a _ => (hfactor a).submatrix Subtype.val

end TauCeti

/-- **Positive semidefiniteness through tuple submatrices.** A matrix indexed by an arbitrary
type is positive semidefinite exactly when its submatrices at all tuples of indices are, repeated
indices allowed. -/
theorem Matrix.posSemidef_iff_forall_posSemidef_submatrix {S R : Type*} [Ring R] [PartialOrder R]
    [StarRing R] {K : Matrix S S R} :
    PosSemidef K ↔ ∀ (n : ℕ) (x : Fin n → S), (K.submatrix x x).PosSemidef :=
  (posSemidef_iff_submatrix_of_forall_finset (M := K) (fun p : Σ n, Fin n → S ↦ p.2)
    fun s ↦ ⟨⟨_, Subtype.val ∘ s.equivFin.symm⟩, fun y hy ↦ ⟨s.equivFin ⟨y, hy⟩, by simp⟩⟩).trans
      ⟨fun h n x ↦ h ⟨n, x⟩, fun h p ↦ h p.1 p.2⟩

/-- Over a ring with trivial star, such as `ℝ`, the outer product `vecMulVec a a` is positive
semidefinite. This is `Matrix.posSemidef_vecMulVec_self_star` without the `star`. -/
theorem Matrix.posSemidef_vecMulVec_self {n R : Type*} [Ring R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [TrivialStar R] (a : n → R) : (vecMulVec a a).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star a

/-- Schur powers of a positive-semidefinite matrix are positive semidefinite. -/
theorem Matrix.PosSemidef.hadamard_pow {α 𝕜 : Type*} [RCLike 𝕜] {K : α → α → 𝕜}
    (hK : Matrix.PosSemidef K) (n : ℕ) :
    Matrix.PosSemidef (fun a b => K a b ^ n) := by
  induction n with
  | zero =>
      simpa using TauCeti.posSemidef_const_one (R := 𝕜) (α := α)
  | succ n ih =>
      have heq : (Matrix.of fun a b => K a b ^ n) ⊙ Matrix.of K = (fun a b => K a b ^ (n + 1)) := by
        ext
        rw [Matrix.hadamard_apply, Matrix.of_apply, Matrix.of_apply, pow_succ]
      exact heq ▸ ih.hadamard hK

/-- The entrywise pairing `∑ i, ∑ j, A i j * B i j` of two positive-semidefinite matrices is
nonnegative. It is the sum of the entries of the Schur product `A ⊙ B`, which is positive
semidefinite; for real symmetric matrices it is the trace of `A * B`. -/
theorem Matrix.PosSemidef.sum_sum_mul_nonneg {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ∑ i, ∑ j, A i j * B i j := by
  simpa [dotProduct, mulVec, Finset.mul_sum] using
    (hA.hadamard hB).dotProduct_mulVec_nonneg fun _ => 1

namespace Matrix.PosSemidef

/-- The sum of all entries of a finite positive-semidefinite matrix `M` is nonnegative,
by evaluating its quadratic form at the all-ones vector. -/
theorem sum_entries_nonneg {n R : Type*} [Fintype n] [Ring R] [PartialOrder R] [StarRing R]
    {M : Matrix n n R} (hM : M.PosSemidef) : 0 ≤ ∑ i, ∑ j, M i j := by
  simpa only [dotProduct, mulVec, Pi.star_apply, star_one, mul_one, one_mul] using
    hM.dotProduct_mulVec_nonneg (fun _ ↦ 1)

section PrincipalBlocks

variable {R m n p : Type*} [Ring R] [PartialOrder R] [StarRing R]

/-- The upper-left principal block of a positive-semidefinite matrix is positive semidefinite. -/
theorem toBlocks₁₁ {M : Matrix (m ⊕ n) (m ⊕ n) R} (h : M.PosSemidef) :
    M.toBlocks₁₁.PosSemidef := by
  simpa only [toBlocks₁₁_eq_submatrix] using h.submatrix Sum.inl

/-- The lower-right principal block of a positive-semidefinite matrix is positive semidefinite. -/
theorem toBlocks₂₂ {M : Matrix (m ⊕ n) (m ⊕ n) R} (h : M.PosSemidef) :
    M.toBlocks₂₂.PosSemidef := by
  simpa only [toBlocks₂₂_eq_submatrix] using h.submatrix Sum.inr

/-- Restricting a positive-semidefinite three-block matrix to the first and second blocks,
or to the first and third blocks, gives two positive-semidefinite matrices. -/
theorem overlapping_blocks
    {A : Matrix m m R} {B : Matrix m n R} {C : Matrix m p R}
    {D : Matrix n n R} {E : Matrix n p R} {F : Matrix p p R}
    (h : (fromBlocks A (fromCols B C) (fromCols B C)ᴴ
      (fromBlocks D E Eᴴ F)).PosSemidef) :
    (fromBlocks A B Bᴴ D).PosSemidef ∧ (fromBlocks A C Cᴴ F).PosSemidef := by
  constructor
  · convert h.submatrix (Sum.map id Sum.inl) using 1
    ext i j
    cases i <;> cases j <;> simp [submatrix_apply, conjTranspose_apply]
  · convert h.submatrix (Sum.map id Sum.inr) using 1
    ext i j
    cases i <;> cases j <;> simp [submatrix_apply, conjTranspose_apply]

/-- The block-diagonal matrix `fromBlocks A 0 0 D` of two positive-semidefinite matrices is
positive semidefinite. -/
theorem fromBlocks_zero_zero [AddLeftMono R] {A : Matrix m m R}
    {D : Matrix n n R} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (fromBlocks A 0 0 D).PosSemidef := by
  -- Every finite principal submatrix sits inside the block diagonal matrix of two finite
  -- principal submatrices of `A` and `D`, where the quadratic form splits into two parts.
  refine (posSemidef_iff_submatrix_of_forall_finset
    (fun p : Finset m × Finset n ↦ Sum.map ((↑) : p.1 → m) ((↑) : p.2 → n))
    (fun t ↦ ⟨(t.toLeft, t.toRight), by rintro (_ | _) h <;> simp_all⟩)).2 fun p ↦ ?_
  rw [fromBlocks_submatrix_sumMap, submatrix_zero, submatrix_zero]
  have hA' := posSemidef_iff_dotProduct_mulVec.1 (hA.submatrix ((↑) : p.1 → m))
  have hD' := posSemidef_iff_dotProduct_mulVec.1 (hD.submatrix ((↑) : p.2 → n))
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · simp [IsHermitian, fromBlocks_conjTranspose, hA'.1.eq, hD'.1.eq]
  · simpa [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type] using
      add_nonneg (hA'.2 (x ∘ Sum.inl)) (hD'.2 (x ∘ Sum.inr))

end PrincipalBlocks

variable {α 𝕜 : Type*} [RCLike 𝕜]

/-- Half the real quadratic form of a positive-semidefinite matrix is unchanged by conversion
to a nonnegative real and back. -/
theorem coe_toNNReal_re_dotProduct_div_two [Fintype α] {A : Matrix α α 𝕜}
    (hA : A.PosSemidef) (x : α → 𝕜) :
    ((RCLike.re (star x ⬝ᵥ A *ᵥ x) / 2).toNNReal : ℝ) =
      RCLike.re (star x ⬝ᵥ A *ᵥ x) / 2 :=
  Real.coe_toNNReal _ (div_nonneg (hA.re_dotProduct_nonneg x) (by norm_num))

/-- Half a positive-semidefinite quadratic form vanishes as a nonnegative real exactly when
its real part vanishes. -/
theorem toNNReal_re_dotProduct_div_two_eq_zero_iff [Fintype α] {A : Matrix α α 𝕜}
    (hA : A.PosSemidef) (x : α → 𝕜) :
    (RCLike.re (star x ⬝ᵥ A *ᵥ x) / 2).toNNReal = 0 ↔
      RCLike.re (star x ⬝ᵥ A *ᵥ x) = 0 := by
  rw [← NNReal.coe_eq_zero, hA.coe_toNNReal_re_dotProduct_div_two]
  simp

/-- A nonzero positive-semidefinite matrix has positive trace. -/
theorem trace_pos [Fintype α] {A : Matrix α α 𝕜} (hA : A.PosSemidef) (h : A ≠ 0) :
    0 < A.trace :=
  hA.trace_nonneg.lt_of_ne (Ne.symm (mt hA.trace_eq_zero_iff.1 h))

/-- A nonzero positive-semidefinite matrix has positive real trace. -/
theorem re_trace_pos [Fintype α] {A : Matrix α α 𝕜} (hA : A.PosSemidef) (h : A ≠ 0) :
    0 < RCLike.re A.trace :=
  (RCLike.pos_iff.1 (hA.trace_pos h)).1

variable {R ι κ : Type*} [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [IsProperStar R] {S : Matrix (ι ⊕ κ) (ι ⊕ κ) R}

/-- A null vector of the lower-right block of a positive-semidefinite matrix is also
a null vector of its upper-right block, when the upper index type is finite. -/
private theorem toBlocks₁₂_mulVec_eq_zero_of_finite [Finite ι] [Fintype κ] (hS : S.PosSemidef)
    {x : κ → R} (hx : S.toBlocks₂₂ *ᵥ x = 0) : S.toBlocks₁₂ *ᵥ x = 0 := by
  let := Fintype.ofFinite ι
  -- Extend the null vector by zero in the other block. Its quadratic form vanishes.
  have hq : star (Sum.elim 0 x) ⬝ᵥ S *ᵥ Sum.elim 0 x = 0 := by
    rw [← fromBlocks_toBlocks S, fromBlocks_mulVec, dotProduct_block]
    simp [Function.star_sumElim, hx]
  have hz := hS.dotProduct_mulVec_zero_iff.mp hq
  rw [← fromBlocks_toBlocks S, fromBlocks_mulVec] at hz
  simpa using congrArg (fun v => v ∘ Sum.inl) hz

/-- A null vector of the lower-right block of a positive-semidefinite matrix is also
a null vector of its upper-right block. -/
theorem toBlocks₁₂_mulVec_eq_zero [Fintype κ] (hS : S.PosSemidef)
    {x : κ → R} (hx : S.toBlocks₂₂ *ᵥ x = 0) : S.toBlocks₁₂ *ᵥ x = 0 := by
  ext i
  -- Restrict to the single row `i` of the upper block.
  have h := (hS.submatrix (Sum.map (fun _ : Unit => i) id)).toBlocks₁₂_mulVec_eq_zero_of_finite
    (x := x) hx
  simpa [mulVec, dotProduct, toBlocks₁₂] using congrFun h ()

/-- A zero lower-right block of a positive-semidefinite matrix forces the upper-right
block to vanish. -/
theorem toBlocks₁₂_eq_zero_of_toBlocks₂₂_eq_zero
    (hS : S.PosSemidef) (h22 : S.toBlocks₂₂ = 0) : S.toBlocks₁₂ = 0 := by
  ext i k
  -- Restrict to the single row `i` and the single column `k`.
  have h22' : (S.submatrix (Sum.map (fun _ : Unit => i) fun _ : Unit => k)
      (Sum.map (fun _ : Unit => i) fun _ : Unit => k)).toBlocks₂₂ = 0 := by
    ext _ _
    exact congrFun₂ h22 k k
  have h := (hS.submatrix (Sum.map (fun _ : Unit => i) fun _ : Unit => k)).toBlocks₁₂_mulVec_eq_zero
    (x := fun _ => 1) (by rw [h22', zero_mulVec])
  simpa [mulVec, dotProduct, toBlocks₁₂] using congrFun h ()

/-- A zero lower-right block of a positive-semidefinite matrix also forces the lower-left
block to vanish, by Hermitian symmetry. -/
theorem toBlocks₂₁_eq_zero_of_toBlocks₂₂_eq_zero
    (hS : S.PosSemidef) (h22 : S.toBlocks₂₂ = 0) : S.toBlocks₂₁ = 0 := by
  have hB : S.toBlocks₁₂ᴴ = S.toBlocks₂₁ := by
    ext i j
    exact hS.isHermitian.apply _ _
  rw [← hB, hS.toBlocks₁₂_eq_zero_of_toBlocks₂₂_eq_zero h22, conjTranspose_zero]

/-- A null vector of the upper-left block of a positive-semidefinite matrix is also
a null vector of its lower-left block. -/
theorem toBlocks₂₁_mulVec_eq_zero [Fintype ι] (hS : S.PosSemidef)
    {x : ι → R} (hx : S.toBlocks₁₁ *ᵥ x = 0) : S.toBlocks₂₁ *ᵥ x = 0 := by
  have h := (hS.submatrix Sum.swap).toBlocks₁₂_mulVec_eq_zero (x := x)
  rw [← fromBlocks_toBlocks S, fromBlocks_submatrix_sum_swap_sum_swap,
    toBlocks_fromBlocks₂₂, toBlocks_fromBlocks₁₂] at h
  exact h hx

/-- If two columns of a positive-semidefinite matrix sum to zero on the two rows indexed by
those columns, they sum to zero on every row. The index type need not be finite. -/
theorem add_apply_eq_zero_of_two_rows {J : Type*} {A : Matrix J J R}
    (hA : A.PosSemidef) (i j k : J)
    (hi : A i i + A i j = 0) (hj : A j i + A j j = 0) : A k i + A k j = 0 := by
  let f : Fin 2 ⊕ Unit → J := Sum.elim ![i, j] fun _ ↦ k
  let B := A.submatrix f f
  have hB : B.PosSemidef := hA.submatrix f
  have htop : B.toBlocks₁₁ *ᵥ (fun _ ↦ 1) = 0 := by
    apply funext
    rw [Fin.forall_fin_two]
    constructor
    · simpa [B, f, Matrix.mulVec, dotProduct, Matrix.toBlocks₁₁, Fin.sum_univ_two] using hi
    · simpa [B, f, Matrix.mulVec, dotProduct, Matrix.toBlocks₁₁, Fin.sum_univ_two] using hj
  have h := congrFun (hB.toBlocks₂₁_mulVec_eq_zero htop) ()
  simpa [B, f, Matrix.mulVec, dotProduct, Matrix.toBlocks₂₁, Fin.sum_univ_two] using h

/-- If `B - A` is positive semidefinite, the quadratic form of `A` is bounded above
by that of `B` at every vector. Neither matrix needs to be positive semidefinite. -/
theorem dotProduct_mulVec_le_of_sub {n R : Type*} [Fintype n] [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] {A B : Matrix n n R} (h : (B - A).PosSemidef) (x : n → R) :
    star x ⬝ᵥ A *ᵥ x ≤ star x ⬝ᵥ B *ᵥ x := by
  simpa only [sub_mulVec, dotProduct_sub, sub_nonneg] using h.dotProduct_mulVec_nonneg x

/-- The form of a positive-semidefinite matrix `A` is positive exactly at the vectors that `A` does
not annihilate. -/
theorem dotProduct_mulVec_pos_iff [Fintype ι] {A : Matrix ι ι R} (hA : A.PosSemidef) {x : ι → R} :
    0 < star x ⬝ᵥ A *ᵥ x ↔ A *ᵥ x ≠ 0 := by
  rw [(hA.dotProduct_mulVec_nonneg x).lt_iff_ne', ne_eq, hA.dotProduct_mulVec_zero_iff]

/-- **Young's inequality** for the bilinear form of a positive semidefinite matrix over an ordered
commutative ring with trivial star. -/
theorem neg_two_mul_dotProduct_mulVec_le {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R]
    [IsOrderedRing R] [StarRing R] [TrivialStar R] {A : Matrix n n R} (hA : A.PosSemidef)
    (x y : n → R) (s t : R) :
    -(2 * s * t * (x ⬝ᵥ A *ᵥ y)) ≤ s ^ 2 * (x ⬝ᵥ A *ᵥ x) + t ^ 2 * (y ⬝ᵥ A *ᵥ y) := by
  have h := hA.dotProduct_mulVec_nonneg (s • x + t • y)
  rw [star_trivial, hA.isHermitian.isSymm.add_dotProduct_mulVec_add] at h
  simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h
  linear_combination h

/-- If `A` and `B - A` are positive semidefinite, that is `0 ≤ A ≤ B` in the Loewner order, then
every null vector of `B` is a null vector of `A`. -/
theorem mulVec_eq_zero_of_posSemidef_sub [Fintype ι] {A B : Matrix ι ι R} (hA : A.PosSemidef)
    (hBA : (B - A).PosSemidef) {x : ι → R} (hx : B *ᵥ x = 0) : A *ᵥ x = 0 := by
  have h := hBA.dotProduct_mulVec_le_of_sub x
  rw [hx, dotProduct_zero] at h
  exact hA.dotProduct_mulVec_zero_iff.1 (le_antisymm h (hA.dotProduct_mulVec_nonneg x))

/-- A null vector of a positive semidefinite matrix annihilates it by left multiplication. -/
theorem star_vecMul_eq_zero_of_dotProduct_mulVec_eq_zero [Fintype ι] {A : Matrix ι ι R}
    (hA : A.PosSemidef) {z : ι → R} (hz : star z ⬝ᵥ (A *ᵥ z) = 0) : star z ᵥ* A = 0 := by
  have hzero : A *ᵥ z = 0 := hA.dotProduct_mulVec_zero_iff.mp hz
  simpa only [hA.isHermitian.eq, star_star, hzero, star_zero] using
    vecMul_conjTranspose A (star z)

/-- Infinitesimal congruence contributes zero to the quadratic form at a null vector of
a positive semidefinite matrix. -/
theorem dotProduct_mul_add_mul_conjTranspose_mulVec_eq_zero [Fintype ι] {A : Matrix ι ι R}
    (hA : A.PosSemidef) (z : ι → R) (hz : star z ⬝ᵥ (A *ᵥ z) = 0) (L : Matrix ι ι R) :
    star z ⬝ᵥ ((L * A + A * Lᴴ) *ᵥ z) = 0 := by
  have hzero : A *ᵥ z = 0 := hA.dotProduct_mulVec_zero_iff.mp hz
  have hleft := hA.star_vecMul_eq_zero_of_dotProduct_mulVec_eq_zero hz
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, hzero, mulVec_zero, dotProduct_zero,
    zero_add, ← mulVec_mulVec, dotProduct_mulVec, hleft, zero_dotProduct]

/-- Over a linearly ordered commutative ring with trivial star, a positive semidefinite matrix
with nonzero determinant is positive definite. -/
theorem posDef_of_det_ne_zero {n R : Type*} [Fintype n] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] [DecidableEq n]
    {A : Matrix n n R} (hA : A.PosSemidef) (hdet : A.det ≠ 0) : A.PosDef := by
  have hs := isSymm_toBilin'_iff_isSymm.mpr hA.isHermitian.isSymm
  have hq (x : n → R) : 0 ≤ A.toBilin' x x := by
    simpa only [toBilin'_apply', star_trivial] using hA.dotProduct_mulVec_nonneg x
  have hnd := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' A hdet
  refine PosDef.of_dotProduct_mulVec_pos hA.isHermitian fun x hx ↦ ?_
  simpa only [toBilin'_apply', star_trivial] using
    (A.toBilin'.nondegenerate_iff' hq (LinearMap.BilinForm.isSymm_iff.mp hs)).mp hnd x hx

/-- Adding a positive multiple of the identity to a positive-semidefinite matrix gives a
positive-definite matrix. -/
theorem posDef_add_smul_one {R n : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [IsStrictOrderedRing R] [IsProperStar R] [DecidableEq n] {A : Matrix n n R}
    (hA : A.PosSemidef) {t : R} (ht : 0 < t) : (A + t • 1).PosDef :=
  PosDef.posSemidef_add hA (PosDef.one.smul ht)

end Matrix.PosSemidef

namespace Matrix.PosSemidef

/-- For a positive-semidefinite matrix `M` over a proper star-ordered commutative ring, if every
diagonal entry of `Xᴴ * M * X` vanishes, then `M * X = 0`. -/
theorem mul_eq_zero_of_forall_diag_conjTranspose_mul_mul_eq_zero {R m n : Type*}
    [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R] [IsProperStar R] [Fintype n]
    {M : Matrix n n R} (hM : M.PosSemidef) {X : Matrix n m R}
    (h : ∀ j, (Xᴴ * M * X) j j = 0) : M * X = 0 := by
  ext i j
  have hcol : M *ᵥ X.col j = 0 := hM.dotProduct_mulVec_zero_iff.mp <| by
    simpa only [← Matrix.conjTranspose_mul_mul_apply] using h j
  simpa only [← col_mul_eq_mulVec_col, col_apply, Matrix.zero_apply, Pi.zero_apply] using
    congrFun hcol i

/-- For a positive-semidefinite matrix `M` over a proper star-ordered commutative ring,
`Xᴴ * M * X = 0` if and only if `M * X = 0`. -/
theorem conjTranspose_mul_mul_eq_zero_iff {R m n : Type*} [CommRing R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [IsProperStar R] [Fintype n]
    {M : Matrix n n R} (hM : M.PosSemidef) (X : Matrix n m R) :
    Xᴴ * M * X = 0 ↔ M * X = 0 :=
  ⟨fun h ↦ hM.mul_eq_zero_of_forall_diag_conjTranspose_mul_mul_eq_zero fun j ↦ by
      rw [h, Matrix.zero_apply],
    fun h ↦ by rw [Matrix.mul_assoc, h, Matrix.mul_zero]⟩

/-- For a positive-semidefinite matrix `P` over a proper star-ordered commutative ring,
`(X * P * Xᴴ).trace = 0` if and only if `X * P = 0`. -/
theorem trace_mul_mul_conjTranspose_eq_zero_iff {R m n : Type*} [CommRing R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [IsProperStar R] [Fintype m] [Fintype n]
    {P : Matrix n n R} (hP : P.PosSemidef) (X : Matrix m n R) :
    (X * P * Xᴴ).trace = 0 ↔ X * P = 0 := by
  refine ⟨fun htr ↦ ?_, fun h ↦ by simp [h]⟩
  have hsum : ∑ i, star (Xᴴ.col i) ⬝ᵥ (P *ᵥ Xᴴ.col i) = 0 := by
    simpa only [trace, diag_apply, ← Matrix.conjTranspose_mul_mul_apply,
      conjTranspose_conjTranspose] using htr
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    hP.dotProduct_mulVec_nonneg (Xᴴ.col i)).mp hsum
  have hPX : P * Xᴴ = 0 :=
    hP.mul_eq_zero_of_forall_diag_conjTranspose_mul_mul_eq_zero fun i ↦ by
      rw [Matrix.conjTranspose_mul_mul_apply]
      exact hall i (Finset.mem_univ i)
  simpa only [conjTranspose_conjTranspose] using
    (hP.isHermitian.mul_eq_zero_iff_conjTranspose_mul_eq_zero Xᴴ).mp hPX

end Matrix.PosSemidef

namespace Matrix.PosSemidef

/-- Over an ordered ring with trivial star, the sum of all entries of a positive-semidefinite
matrix is at most its size times its trace: `∑ i, ∑ j, A i j ≤ card n * trace A`. Equivalently,
the quadratic form of `A` at the all-ones vector is at most `card n * trace A`. -/
theorem sum_sum_le_card_mul_trace {n R : Type*} [Fintype n] [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] [StarRing R] [TrivialStar R] {A : Matrix n n R}
    (hA : A.PosSemidef) : ∑ i, ∑ j, A i j ≤ Fintype.card n * A.trace := by
  classical
  -- Apply the bound for the bilinear form of `A` to the sum of the standard basis vectors.
  have hB : (Matrix.toBilin' A).IsNonneg := ⟨fun x ↦ by
    simpa [Matrix.toBilin'_apply'] using hA.dotProduct_mulVec_nonneg x⟩
  have h := hB.apply_sum_sum_le_card_mul_sum Finset.univ fun i ↦ Pi.single i 1
  simp only [Matrix.toBilin'_single, Finset.univ_sum_single, Finset.card_univ] at h
  simpa [Matrix.toBilin'_apply, Matrix.trace] using h

end Matrix.PosSemidef
namespace Matrix

section BlockDiagonal

variable {ι κ R : Type*} [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R]

/-- A block diagonal matrix `fromBlocks A 0 0 D` is positive semidefinite if and only if both
diagonal blocks `A` and `D` are. -/
@[simp]
theorem posSemidef_fromBlocks_zero₁₂_zero₂₁_iff {A : Matrix ι ι R} {D : Matrix κ κ R} :
    (fromBlocks A 0 0 D).PosSemidef ↔ A.PosSemidef ∧ D.PosSemidef := by
  -- The diagonal blocks are the submatrices along `Sum.inl` and `Sum.inr`, by definition.
  exact ⟨fun h ↦ ⟨h.submatrix Sum.inl, h.submatrix Sum.inr⟩,
    fun ⟨hA, hD⟩ ↦ hA.fromBlocks_zero_zero hD⟩

open scoped MatrixOrder in
/-- In the Loewner order, two block matrices with the same off-diagonal blocks `B` and `C`
compare exactly when their diagonal blocks do:
`fromBlocks A B C D ≤ fromBlocks A' B C D' ↔ A ≤ A' ∧ D ≤ D'`. -/
@[simp]
theorem fromBlocks_le_fromBlocks_iff {𝕜 : Type*} [RCLike 𝕜] {A A' : Matrix ι ι 𝕜}
    {B : Matrix ι κ 𝕜} {C : Matrix κ ι 𝕜} {D D' : Matrix κ κ 𝕜} :
    fromBlocks A B C D ≤ fromBlocks A' B C D' ↔ A ≤ A' ∧ D ≤ D' := by
  have h : fromBlocks A' B C D' - fromBlocks A B C D = fromBlocks (A' - A) 0 0 (D' - D) := by
    simp [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  rw [le_iff, le_iff, le_iff, h, posSemidef_fromBlocks_zero₁₂_zero₂₁_iff]

end BlockDiagonal

section Parallelogram

variable {R m n : Type*} [Ring R] [PartialOrder R] [StarRing R] [AddLeftMono R] [Fintype m]

open scoped MatrixOrder in
/-- **Parallelogram bound for Gram matrices.** For a positive-semidefinite `G` and matrices `A`,
`B` of the same shape, `(A - B)ᴴ G (A - B) ≤ 2 (Aᴴ G A + Bᴴ G B)` in the Loewner order. -/
theorem PosSemidef.conjTranspose_sub_mul_mul_sub_le {G : Matrix m m R} (hG : G.PosSemidef)
    (A B : Matrix m n R) :
    (A - B)ᴴ * G * (A - B) ≤ (2 : R) • (Aᴴ * G * A + Bᴴ * G * B) := by
  rw [le_iff]
  convert hG.conjTranspose_mul_mul_same (A + B) using 1
  simp only [two_smul, conjTranspose_sub, conjTranspose_add, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.add_mul, Matrix.mul_add]
  abel

end Parallelogram

/-- The matrix `Aᴴ (A Aᴴ)⁻¹ A`, the orthogonal projection onto the column space of `Aᴴ` when `A Aᴴ`
is invertible, is positive semidefinite. No hypothesis on `A` is needed: when `A Aᴴ` is singular
its inverse is `0`. -/
theorem posSemidef_conjTranspose_mul_inv_mul {R m n : Type*} [CommRing R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n R) :
    (Aᴴ * (A * Aᴴ)⁻¹ * A).PosSemidef :=
  (posSemidef_self_mul_conjTranspose A).inv.conjTranspose_mul_mul_same A

end Matrix

namespace TauCeti

/-- The Hermitian square of a finite sum with positive semidefinite matrix weights
summing to the identity is at most the sum of the weighted quadratic forms. -/
theorem star_sum_mulVec_dotProduct_self_le {I d R : Type*} [Fintype d] [DecidableEq d]
    [Ring R] [PartialOrder R] [AddLeftMono R] [StarRing R]
    (s : Finset I) (W : I → Matrix d d R) (hW : ∀ i ∈ s, (W i).PosSemidef)
    (hsum : ∑ i ∈ s, W i = 1) (v : I → d → R) :
    star (∑ i ∈ s, W i *ᵥ v i) ⬝ᵥ (∑ i ∈ s, W i *ᵥ v i) ≤
      ∑ i ∈ s, star (v i) ⬝ᵥ (W i *ᵥ v i) := by
  let m := ∑ i ∈ s, W i *ᵥ v i
  have hmean : ∑ i ∈ s, star m ⬝ᵥ (W i *ᵥ v i) = star m ⬝ᵥ m :=
    (dotProduct_sum _ _ _).symm
  have hmean' : ∑ i ∈ s, star (v i) ⬝ᵥ (W i *ᵥ m) = star m ⬝ᵥ m := by
    calc
      _ = star (∑ i ∈ s, star m ⬝ᵥ (W i *ᵥ v i)) := by
        rw [star_sum]
        exact Finset.sum_congr rfl fun i hi ↦
          ((hW i hi).isHermitian.star_dotProduct_mulVec_comm m (v i)).symm
      _ = _ := by
        rw [hmean]
        simpa only [one_mulVec] using
          (isHermitian_one (n := d) (α := R)).star_dotProduct_mulVec_comm m m
  have hmass : ∑ i ∈ s, star m ⬝ᵥ (W i *ᵥ m) = star m ⬝ᵥ m := by
    rw [← dotProduct_sum, ← sum_mulVec, hsum, one_mulVec]
  have hnonneg : 0 ≤ ∑ i ∈ s, star (v i - m) ⬝ᵥ (W i *ᵥ (v i - m)) :=
    Finset.sum_nonneg fun i hi ↦ (hW i hi).dotProduct_mulVec_nonneg (v i - m)
  rw [show (∑ i ∈ s, star (v i - m) ⬝ᵥ (W i *ᵥ (v i - m))) =
      (∑ i ∈ s, star (v i) ⬝ᵥ (W i *ᵥ v i)) - star m ⬝ᵥ m by
    simp only [star_sub, mulVec_sub, sub_dotProduct, dotProduct_sub, Finset.sum_sub_distrib,
      hmean, hmean', hmass, sub_self, sub_zero]] at hnonneg
  exact sub_nonneg.mp hnonneg

end TauCeti

namespace Matrix.IsSymm

/-- If the quadratic form of a real symmetric matrix `A` is bounded below by `-c |ξ|²`, then
`c + A` is positive semidefinite. -/
theorem posSemidef_smul_one_add {d : Type*} [Fintype d] [DecidableEq d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) {c : ℝ} (h : ∀ ξ : d → ℝ, -(ξ ⬝ᵥ (A *ᵥ ξ)) ≤ c * (ξ ⬝ᵥ ξ)) :
    (c • (1 : Matrix d d ℝ) + A).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr ((isSymm_one.smul _).add hA)) fun ξ ↦ ?_
  simp only [star_trivial, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
    smul_eq_mul]
  linarith [h ξ]

/-- If the quadratic form of a real symmetric matrix `A` is bounded above by `c |ξ|²`, then
`c - A` is positive semidefinite. -/
theorem posSemidef_smul_one_sub {d : Type*} [Fintype d] [DecidableEq d] {A : Matrix d d ℝ}
    (hA : A.IsSymm) {c : ℝ} (h : ∀ ξ : d → ℝ, ξ ⬝ᵥ (A *ᵥ ξ) ≤ c * (ξ ⬝ᵥ ξ)) :
    (c • (1 : Matrix d d ℝ) - A).PosSemidef := by
  simpa only [← sub_eq_add_neg] using
    hA.neg.posSemidef_smul_one_add fun ξ ↦ by
      simpa only [neg_mulVec, dotProduct_neg, neg_neg] using h ξ

/-- An eigenvector `δ` of a symmetric matrix `M` with eigenvalue `a` is killed by `M - a • 1` on
both sides. -/
private theorem sub_smul_one_mulVec_eq_zero_and_vecMul_eq_zero {ι K : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing K] {M : Matrix ι ι K} (hM : M.IsSymm) {a : K} {δ : ι → K}
    (heig : M *ᵥ δ = a • δ) : (M - a • 1) *ᵥ δ = 0 ∧ δ ᵥ* (M - a • 1) = 0 := by
  have hright : (M - a • 1) *ᵥ δ = 0 := by
    rw [sub_mulVec, smul_mulVec, one_mulVec, heig, sub_self]
  exact ⟨hright, by rw [← mulVec_transpose, (hM.sub (isSymm_one.smul a)).eq, hright]⟩

/-- If `M` is symmetric with nonnegative off-diagonal entries and has a strictly positive
eigenvector `δ` with eigenvalue `a`, the quadratic form of `a • 1 - M` is nonnegative. -/
theorem dotProduct_smul_one_sub_mulVec_nonneg_of_pos_eigenvector {ι K : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : Matrix ι ι K} (hM : M.IsSymm) (hn : ∀ i j, i ≠ j → 0 ≤ M i j)
    {a : K} {δ : ι → K} (hδ : ∀ i, 0 < δ i) (heig : M *ᵥ δ = a • δ) (x : ι → K) :
    0 ≤ x ⬝ᵥ ((a • (1 : Matrix ι ι K) - M) *ᵥ x) := by
  obtain ⟨hright, hleft⟩ := sub_smul_one_mulVec_eq_zero_and_vecMul_eq_zero hM heig
  have hoff (i j : ι) (hij : i ≠ j) : 0 ≤ (M - a • 1) i j := by
    simpa only [Matrix.sub_apply, Matrix.smul_apply, one_apply_ne hij, smul_zero, sub_zero]
      using hn i j hij
  have hnonpos : x ⬝ᵥ ((M - a • 1) *ᵥ x) ≤ 0 :=
    dotProduct_mulVec_nonpos_of_mulVec_eq_zero hoff hδ hright hleft x
  rwa [← neg_sub, neg_mulVec, dotProduct_neg, neg_nonneg]

/-- For a symmetric matrix `M` with nonnegative off-diagonal entries and a strictly positive
eigenvector `δ` with eigenvalue `a`, the shift `a • 1 - M` is positive semidefinite.
The McKay application is the case `a = 2` in Steinberg (1985), §1. -/
theorem posSemidef_smul_one_sub_of_pos_eigenvector {ι K : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    [StarRing K] [TrivialStar K] {M : Matrix ι ι K} (hM : M.IsSymm)
    (hn : ∀ i j, i ≠ j → 0 ≤ M i j) {a : K} {δ : ι → K}
    (hδ : ∀ i, 0 < δ i) (heig : M *ᵥ δ = a • δ) :
    (a • (1 : Matrix ι ι K) - M).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr ((isSymm_one.smul a).sub hM)) fun x ↦ ?_
  simpa only [star_trivial] using
    hM.dotProduct_smul_one_sub_mulVec_nonneg_of_pos_eigenvector hn hδ heig x

/-- If `M` is symmetric with nonnegative off-diagonal entries forming a connected graph, and has
a strictly positive eigenvector `δ` with eigenvalue `a`, the quadratic form of `a • 1 - M` is
strictly positive at every nonzero vector vanishing at some index. Indeed it vanishes only on the
multiples of `δ`, none of which other than `0` has a zero entry. -/
theorem dotProduct_smul_one_sub_mulVec_pos_of_pos_eigenvector {ι K : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    {M : Matrix ι ι K} (hM : M.IsSymm) (hn : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < M i j) i j)
    {a : K} {δ : ι → K} (hδ : ∀ i, 0 < δ i) (heig : M *ᵥ δ = a • δ)
    {x : ι → K} (hx : x ≠ 0) {i₀ : ι} (hi₀ : x i₀ = 0) :
    0 < x ⬝ᵥ ((a • (1 : Matrix ι ι K) - M) *ᵥ x) := by
  obtain ⟨hright, hleft⟩ := sub_smul_one_mulVec_eq_zero_and_vecMul_eq_zero hM heig
  -- The off-diagonal entries of `M - a • 1` are those of `M`, so it has the same graph.
  have hoff (i j : ι) (hij : i ≠ j) : (M - a • 1) i j = M i j := by
    simp [one_apply_ne hij]
  have hneg := dotProduct_mulVec_neg_of_mulVec_eq_zero
    (fun i j hij ↦ (hoff i j hij).symm ▸ hn i j hij)
    (fun i j ↦ Relation.ReflTransGen.mono
      (fun i j (hij : i ≠ j ∧ 0 < M i j) ↦ ⟨hij.1, (hoff i j hij.1).symm ▸ hij.2⟩) _ _ (hconn i j))
    hδ hright hleft hx hi₀
  rwa [← neg_sub, neg_mulVec, dotProduct_neg, neg_lt_zero] at hneg

/-- **Deleting an index makes the shift positive definite.** If `M` is symmetric with nonnegative
off-diagonal entries forming a connected graph, and has a strictly positive eigenvector `δ` with
eigenvalue `a`, then the principal submatrix of `a • 1 - M` on the indices other than any given
`i₀` is positive definite. For the McKay matrix, with `a = 2` and `i₀` the trivial
representation, this is the positive definiteness of the McKay form with its affine node deleted
(Steinberg (1985), §1). -/
theorem posDef_submatrix_smul_one_sub_of_pos_eigenvector {ι K : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    [StarRing K] [TrivialStar K] {M : Matrix ι ι K} (hM : M.IsSymm)
    (hn : ∀ i j, i ≠ j → 0 ≤ M i j)
    (hconn : ∀ i j, Relation.ReflTransGen (fun i j ↦ i ≠ j ∧ 0 < M i j) i j)
    {a : K} {δ : ι → K} (hδ : ∀ i, 0 < δ i) (heig : M *ᵥ δ = a • δ) (i₀ : ι) :
    ((a • (1 : Matrix ι ι K) - M).submatrix (Subtype.val : {i // i ≠ i₀} → ι)
      Subtype.val).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    ((isHermitian_iff_isSymm.mpr ((isSymm_one.smul a).sub hM)).submatrix _) fun y hy ↦ ?_
  -- Evaluate the form at the extension of `y` by zero, which vanishes at `i₀`.
  have hext : (Subtype.val : {i // i ≠ i₀} → ι).extend y 0 ≠ 0 := fun h ↦ hy (funext fun i ↦ by
    simpa [Subtype.val_injective.extend_apply] using congrFun h i)
  have hpos := hM.dotProduct_smul_one_sub_mulVec_pos_of_pos_eigenvector hn hconn hδ heig hext
    (i₀ := i₀) (Function.extend_val_apply' (p := (· ≠ i₀)) (not_not.mpr rfl))
  rw [extend_zero_dotProduct Subtype.val_injective, mulVec_extend_zero Subtype.val_injective]
    at hpos
  -- Restricting `N *ᵥ y` to the rows in `{i // i ≠ i₀}` multiplies `y` by those rows of `N`.
  have hrows : ((a • (1 : Matrix ι ι K) - M).submatrix id Subtype.val *ᵥ y) ∘
      (Subtype.val : {i // i ≠ i₀} → ι) =
      (a • (1 : Matrix ι ι K) - M).submatrix Subtype.val Subtype.val *ᵥ y := rfl
  rw [hrows] at hpos
  simpa only [star_trivial] using hpos

end Matrix.IsSymm

/-! ### Block diagonal parts -/

namespace Matrix

variable {n α R : Type*} [DecidableEq α] [Ring R] [PartialOrder R] [StarRing R]

omit [PartialOrder R] in
/-- The quadratic form of the block diagonal part is the sum over the blocks `a` of the quadratic
form at the restriction of the vector to `a`. -/
private theorem star_dotProduct_blockDiagonalPart_mulVec [Fintype n] (A : Matrix n n R)
    (b : n → α) (x : n → R) :
    star x ⬝ᵥ A.blockDiagonalPart b *ᵥ x = ∑ a ∈ Finset.univ.image b,
      star (fun i ↦ if b i = a then x i else 0) ⬝ᵥ A *ᵥ fun i ↦ if b i = a then x i else 0 := by
  simp only [dotProduct, mulVec, Finset.mul_sum, blockDiagonalPart_apply, Pi.star_apply]
  rw [Finset.sum_comm (s := Finset.univ.image b)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single (b i) (fun a _ ha ↦ by simp [ha.symm])
    fun h ↦ absurd (Finset.mem_image_of_mem b (Finset.mem_univ i)) h]
  by_cases h : b i = b j <;> simp [h, eq_comm]

/-- The block diagonal part of a positive semidefinite matrix is positive semidefinite, for every
labelling `b` of the indices. -/
theorem PosSemidef.blockDiagonalPart [AddLeftMono R] {A : Matrix n n R} (hA : A.PosSemidef)
    (b : n → α) : (A.blockDiagonalPart b).PosSemidef := by
  refine posSemidef_iff_submatrix_finset.2 fun s ↦ ?_
  have h : (A.blockDiagonalPart b).submatrix ((↑) : s → n) (↑) =
      (A.submatrix ((↑) : s → n) (↑)).blockDiagonalPart (b ∘ (↑)) := by
    ext i j
    simp
  rw [h]
  have hs := hA.submatrix ((↑) : s → n)
  refine .of_dotProduct_mulVec_nonneg (hs.isHermitian.blockDiagonalPart _) fun x ↦ ?_
  rw [star_dotProduct_blockDiagonalPart_mulVec]
  exact Finset.sum_nonneg fun a _ ↦ hs.dotProduct_mulVec_nonneg _

open scoped Kronecker in
/-- Tensoring a positive-semidefinite matrix on the right with an identity matrix preserves
positive semidefiniteness. -/
theorem PosSemidef.kronecker_one {m k R : Type*} [DecidableEq k] [Ring R] [PartialOrder R]
    [StarRing R] [AddLeftMono R] {X : Matrix m m R} (hX : X.PosSemidef) :
    (X ⊗ₖ (1 : Matrix k k R)).PosSemidef := by
  have h : X ⊗ₖ (1 : Matrix k k R) =
      (X.submatrix Prod.fst Prod.fst).blockDiagonalPart Prod.snd := by
    ext ⟨i, r⟩ ⟨j, s⟩
    simp [Matrix.one_apply, blockDiagonalPart_apply]
  rw [h]
  exact (hX.submatrix Prod.fst).blockDiagonalPart Prod.snd

/-- The block diagonal part of a positive definite matrix is positive definite, for every labelling
`b` of the indices. -/
theorem PosDef.blockDiagonalPart [Finite n] [IsOrderedCancelAddMonoid R] {A : Matrix n n R}
    (hA : A.PosDef) (b : n → α) : (A.blockDiagonalPart b).PosDef := by
  have := Fintype.ofFinite n
  refine .of_dotProduct_mulVec_pos (hA.isHermitian.blockDiagonalPart b) fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  rw [star_dotProduct_blockDiagonalPart_mulVec]
  -- The block of an index `i` with `x i ≠ 0` contributes a positive term.
  refine Finset.sum_pos' (fun a _ ↦ hA.posSemidef.dotProduct_mulVec_nonneg _)
    ⟨b i, Finset.mem_image_of_mem b (Finset.mem_univ i), hA.dotProduct_mulVec_pos ?_⟩
  exact Function.ne_iff.2 ⟨i, by simpa using hi⟩

/-- The block diagonal part of a positive semidefinite matrix `A` for a labelling `b` of the indices
is positive definite if `A` kills no nonzero vector supported in a block. -/
theorem PosSemidef.posDef_blockDiagonalPart {R : Type*} [CommRing R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [IsProperStar R] [Fintype n] {A : Matrix n n R} (hA : A.PosSemidef)
    {b : n → α}
    (h : ∀ a : α, ∀ x : n → R, x ≠ 0 → (∀ i, b i ≠ a → x i = 0) → A *ᵥ x ≠ 0) :
    (A.blockDiagonalPart b).PosDef := by
  have hA' := hA.blockDiagonalPart b
  refine .of_dotProduct_mulVec_pos hA'.isHermitian fun x hx ↦
    (hA'.dotProduct_mulVec_nonneg x).lt_of_ne' fun h0 ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  rw [star_dotProduct_blockDiagonalPart_mulVec,
    Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hA.dotProduct_mulVec_nonneg _] at h0
  -- The restriction of `x` to the block of an index `i` with `x i ≠ 0` is a null vector of `A`.
  exact h (b i) _ (Function.ne_iff.2 ⟨i, by simpa using hi⟩) (fun j hj ↦ ite_eq_right hj)
    (hA.dotProduct_mulVec_zero_iff.1 (h0 _ (Finset.mem_image_of_mem b (Finset.mem_univ i))))

end Matrix
