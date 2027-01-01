/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Topology.Algebra.IsOpenUnits
public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.UniformSpace.Matrix
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.Data.Matrix.Mul
import TauCeti.Topology.Instances.Matrix

/-!
# Topologies from matrix norms, and limits of products

This file exposes the topology underlying Mathlib's `L∞` operator norm on finite matrices. Since
matrix norms are scoped, consumers can select this topology locally without reconstructing the
instance projection chain. The norm is bounded by a nonnegative uniform bound on the row sums
of entry norms (`Matrix.linfty_opNorm_le_of_sum_norm_le`), and it bounds each such row sum
(`Matrix.sum_norm_le_linfty_opNorm`).

Mathlib's `ContinuousStar` instance for matrices is stated for the entrywise topology. The `L∞`
operator topology agrees with it definitionally (`Matrix.linftyOpTopologicalSpace_eq`), but it is
not syntactically the same instance, so continuity of the conjugate transpose is transported along
that equality to the topology selected here.

The operator uniformity also agrees with the complete product uniformity when the entries are
complete. Its completeness instance is activated by `Matrix.Norms.Operator`, alongside the norm.
Hence the invertible matrices over a complete normed ring, not necessarily commutative, are open
and carry the subspace topology for the entrywise topology.
Similarly, the entrywise sup norm makes finite matrices over a proper space a proper space; this
instance is activated by `Matrix.Norms.Elementwise`, alongside the norm. So is completeness of
finite matrices with complete entries for the uniformity of that norm.

Over a seminormed ring, a family of matrices whose entries are bounded along a filter, multiplied
on either side by a family tending to `0`, tends to `0`. This is entrywise the corresponding
fact for the ring of entries, so it needs no matrix norm. A square matrix `G` with
`‖G *ᵥ v‖ ≤ q ‖v‖` for every vector `v` in the maximum norm, with `q < 1`, has powers tending
to `0`.

Over a normed field, square matrices `g` tending to the identity along a filter have inverses with
bounded entries, and if `g - 1 = O(a)` entrywise, then so is `g⁻¹ - 1 = -g⁻¹ (g - 1)`.

For the `L∞` operator norm itself, the norm of a matrix is unchanged by a norm-preserving
entrywise map such as the entrywise absolute value, and the norm of a real matrix is the largest
absolute row sum, the maximum norm of `|A| *ᵥ 1`.

## Main declarations

* `Matrix.linftyOpTopologicalSpace`: the topology induced by the `L∞` operator norm.
* `Matrix.linftyOpTopologicalSpace_eq`: that topology is the entrywise topology on matrices.
* `Matrix.linftyOpContinuousStar`: conjugate transposition is continuous for that topology.
* `Matrix.linftyOpCompleteSpace`: completeness for the operator uniformity, scoped with the norm.
* `Matrix.elementwiseCompleteSpace`: completeness for the uniformity of the entrywise sup norm,
  scoped with the norm.
* `Matrix.instIsOpenUnitsOfCompleteSpace`: square matrices over a complete normed ring have open
  units, for the entrywise topology.
* `Matrix.isUnit_continuousMap_iff_forall_isUnit`: a square matrix of continuous functions with
  values in a seminormed ring is invertible exactly when it is so at every point.
* `Matrix.ofContinuousLinearEquiv`: `Matrix.of` as a continuous linear equivalence from entry
  functions to matrices with the topology of the `L∞` operator norm.
* `Matrix.analyticAt_apply_apply`: each entry of a matrix is an analytic function of the matrix, for
  the `L∞` operator norm.
* `AnalyticAt.comp_matrix_of`: pulling back a function on matrices along `Matrix.of` preserves
  analyticity, for the `L∞` operator norm.
* `Matrix.norm_mul_apply_le_of_le`: entrywise bounds on a matrix product.
* `Matrix.norm_mul_le_card_mul_norm`, `Matrix.norm_mul_le_two_mul_norm`: entrywise norm bounds on
  products, with a factor given by the inner dimension.
* `Matrix.norm_map_le_mul_norm`: if `0 ≤ c` and `‖f x‖ ≤ c * ‖x‖` for all `x`, then
  `‖A.map f‖ ≤ c * ‖A‖` in the entrywise norm.
* `Matrix.norm_adjugate_fin_two`, `Matrix.norm_inv_fin_two_of_det_eq_one`: adjugation and
  determinant-one inversion preserve the entrywise norm in dimension two. For this height on
  integral matrices, see Bakker and Tsimerman, *p-torsion monodromy representations of elliptic
  curves over geometric function fields*, §3.3, p. 721.
* `Matrix.norm_mulVec_apply_le`: `‖(A *ᵥ v) i‖ ≤ (∑ j, ‖A i j‖) * ‖v‖` in the maximum norm.
* `Matrix.norm_diagonal_apply_le`: each entry of `diagonal d` in row `i` has norm at most
  `‖d i‖`.
* `Matrix.linfty_opNorm_map_eq`: the `L∞` operator norm is invariant under norm-preserving
  entrywise maps.
* `Matrix.linfty_opNorm_eq_norm_map_abs_mulVec_one`: the `L∞` operator norm of a real matrix is
  the largest absolute row sum, `‖A‖ = ‖|A| *ᵥ 1‖`.
* `Matrix.isBoundedBilinearMap_mulVec`: `(A, v) ↦ A *ᵥ v` is a bounded bilinear map for the
  `L∞` operator norm.
* `Matrix.lipschitzWith_linfty_opNNNorm_mulVec_add` and
  `Matrix.linfty_opNNNorm_le_iff_lipschitzWith_mulVec_add`: the `L∞` operator norm `‖A‖` is a
  Lipschitz constant of the affine map `x ↦ A x + b` in the maximum norm, and over a nontrivially
  normed field that is a normed `ℝ`-algebra, such as `ℝ` or `ℂ`, it is the least one.
* `Matrix.linfty_opNorm_le_card_mul_of_norm_apply_le`: entries of norm at most `c ≥ 0` give `L∞`
  operator norm at most `card n * c`.
* `Matrix.isBoundedUnder_le_mul_tendsto_zero`, `Matrix.tendsto_zero_mul_isBoundedUnder_le`: an
  entrywise bounded family times a family tending to `0`, in either order, tends to `0`.
* `Matrix.isTopologicallyNilpotent_of_norm_mulVec_le`: a square matrix contracting the maximum
  norm on vectors has powers tending to `0`.
* `Matrix.isBigO_inv_apply_of_tendsto_one`, `Matrix.isBigO_inv_mul_sub_one_apply_of_tendsto_one`,
  `Matrix.isBigO_inv_sub_one_apply_of_tendsto_one`: entrywise control of the inverses of matrices
  tending to the identity, with entries in a normed commutative ring with summable geometric
  series, such as a normed field or a commutative Banach algebra.
-/

public section

namespace Matrix

/-- Bounds on the entries of row `i` of `A` and column `j` of `B` bound entry
`(i, j)` of their product. -/
theorem norm_mul_apply_le_of_le {R m n p : Type*} [NonUnitalSeminormedRing R] [Fintype n]
    (A : Matrix m n R) (B : Matrix n p R) (i : m) (j : p) {a b : ℝ}
    (hA : ∀ k, ‖A i k‖ ≤ a) (hB : ∀ k, ‖B k j‖ ≤ b) :
    ‖(A * B) i j‖ ≤ Fintype.card n * (a * b) := by
  rw [Matrix.mul_apply]
  calc
    _ ≤ ∑ k, ‖A i k * B k j‖ := norm_sum_le _ _
    _ ≤ ∑ _k : n, a * b := Finset.sum_le_sum fun k _ ↦
      (norm_mul_le _ _).trans (mul_le_mul (hA k) (hB k) (norm_nonneg _)
        ((norm_nonneg _).trans (hA k)))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

section
open scoped Matrix.Norms.Elementwise

/-- The entrywise norm of a product is bounded by the cardinality of its inner dimension
times the product of the entrywise norms. -/
theorem norm_mul_le_card_mul_norm {R m k n : Type*} [NonUnitalSeminormedRing R]
    [Fintype m] [Fintype k] [Fintype n] (A : Matrix m k R) (B : Matrix k n R) :
    ‖A * B‖ ≤ (Fintype.card k : ℝ) * ‖A‖ * ‖B‖ := by
  refine (Matrix.norm_le_iff (by positivity)).2 fun i j ↦ ?_
  simpa only [mul_assoc] using
    norm_mul_apply_le_of_le A B i j (fun _ ↦ norm_apply_le_norm A) (fun _ ↦ norm_apply_le_norm B)

/-- The entrywise norm of a product with inner dimension two is bounded by twice the product
of the entrywise norms. -/
theorem norm_mul_le_two_mul_norm {R m n : Type*} [NonUnitalSeminormedRing R]
    [Fintype m] [Fintype n] (A : Matrix m (Fin 2) R) (B : Matrix (Fin 2) n R) :
    ‖A * B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  simpa using norm_mul_le_card_mul_norm A B

/-- A map that multiplies norms by at most `c ≥ 0` does so for the entrywise norm of matrices. -/
theorem norm_map_le_mul_norm {α β m n : Type*} [SeminormedAddCommGroup α]
    [SeminormedAddCommGroup β] [Fintype m] [Fintype n] (A : Matrix m n α) (f : α → β) {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ a, ‖f a‖ ≤ c * ‖a‖) : ‖A.map f‖ ≤ c * ‖A‖ := by
  refine (norm_le_iff (by positivity)).2 fun i j ↦ (hf (A i j)).trans ?_
  gcongr
  exact norm_apply_le_norm A

/-- The adjugate of a two-by-two matrix has the same entrywise norm as the original matrix. -/
theorem norm_adjugate_fin_two {R : Type*} [SeminormedCommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) : ‖A.adjugate‖ = ‖A‖ := by
  simp only [norm_eq_sup_sup_nnNorm, Finset.univ_fin2, Finset.sup_insert, Finset.sup_singleton,
    adjugate_fin_two, of_apply, cons_val_zero, cons_val_one, nnNorm_neg]
  ac_rfl

/-- A two-by-two matrix with determinant one and its inverse have the same entrywise norm. -/
theorem norm_inv_fin_two_of_det_eq_one {R : Type*} [SeminormedCommRing R]
    {A : Matrix (Fin 2) (Fin 2) R} (hA : A.det = 1) : ‖A⁻¹‖ = ‖A‖ := by
  have hinv : A⁻¹ = A.adjugate := by
    rw [Matrix.inv_def, hA, Ring.inverse_one, one_smul]
  rw [hinv, norm_adjugate_fin_two]

end

/-- Entry `i` of a matrix–vector product is bounded by the sum of the norms of the entries of row
`i` times the maximum norm of the vector. -/
theorem norm_mulVec_apply_le {R m n : Type*} [NonUnitalSeminormedRing R] [Fintype n]
    (A : Matrix m n R) (v : n → R) (i : m) : ‖(A *ᵥ v) i‖ ≤ (∑ j, ‖A i j‖) * ‖v‖ := by
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (norm_nonneg _)))

/-- Each entry of `diagonal d` in row `i` has norm at most `‖d i‖`. -/
theorem norm_diagonal_apply_le {R n : Type*} [SeminormedAddGroup R] [DecidableEq n]
    (d : n → R) (i j : n) : ‖diagonal d i j‖ ≤ ‖d i‖ := by
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

section OperatorNormBounds

open scoped Norms.Operator

/-- A nonnegative uniform bound on the row sums of entry norms bounds the `L∞` operator norm. -/
theorem linfty_opNorm_le_of_sum_norm_le {α m n : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] {A : Matrix m n α} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, ∑ j, ‖A i j‖ ≤ c) : ‖A‖ ≤ c := by
  rw [linfty_opNorm_def, ← Real.coe_toNNReal c hc, NNReal.coe_le_coe]
  refine Finset.sup_le fun i _ ↦ ?_
  rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal c hc]
  simpa only [coe_nnNorm] using h i

/-- The `L∞` operator norm bounds the sum of the norms of the entries of each row. -/
theorem sum_norm_le_linfty_opNorm {α m n : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] (A : Matrix m n α) (i : m) : ∑ j, ‖A i j‖ ≤ ‖A‖ := by
  have h := Finset.le_sup (f := fun i ↦ ∑ j, ‖A i j‖₊) (Finset.mem_univ i)
  rw [← linfty_opNNNorm_def, ← NNReal.coe_le_coe, NNReal.coe_sum] at h
  simpa only [coe_nnNorm] using h

/-- The `L∞` operator norm is unchanged by an entrywise map that preserves norms. -/
theorem linfty_opNNNorm_map_eq {α β m n : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] [SeminormedAddCommGroup β] (A : Matrix m n α) (f : α → β)
    (hf : ∀ a, ‖f a‖₊ = ‖a‖₊) : ‖A.map f‖₊ = ‖A‖₊ := by
  simp only [linfty_opNNNorm_def, map_apply, hf]

/-- The `L∞` operator norm is unchanged by an entrywise map that preserves norms, such as the
entrywise absolute value of a real matrix. -/
theorem linfty_opNorm_map_eq {α β m n : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] [SeminormedAddCommGroup β] (A : Matrix m n α) (f : α → β)
    (hf : ∀ a, ‖f a‖ = ‖a‖) : ‖A.map f‖ = ‖A‖ :=
  congr($(linfty_opNNNorm_map_eq A f fun a ↦ NNReal.eq <| hf a))

/-- The `L∞` operator norm of a real matrix is the maximum norm of the vector of absolute row
sums, `‖A‖ = ‖|A| *ᵥ 1‖`. -/
theorem linfty_opNorm_eq_norm_map_abs_mulVec_one {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) : ‖A‖ = ‖A.map abs *ᵥ 1‖ := by
  rw [linfty_opNorm_def, Pi.norm_def]
  congr 2
  funext i
  ext
  simp [mulVec, dotProduct, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg (A i j))]

/-- A matrix whose entries have norm at most `c` has `L∞` operator norm at most `card n * c`. -/
theorem linfty_opNorm_le_card_mul_of_norm_apply_le {α m n : Type*} [Fintype m] [Fintype n]
    [SeminormedAddCommGroup α] {A : Matrix m n α} {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j, ‖A i j‖ ≤ c) : ‖A‖ ≤ Fintype.card n * c := by
  refine linfty_opNorm_le_of_sum_norm_le (mul_nonneg (Nat.cast_nonneg _) hc) fun i ↦ ?_
  calc
    ∑ j, ‖A i j‖ ≤ ∑ _j : n, c := Finset.sum_le_sum fun j _ ↦ hA i j
    _ = Fintype.card n * c := by simp

/-- A matrix bounded entrywise by `c |A| |B|` has `∞`-norm at most `c ‖A‖ ‖B‖`. The constant
need not be nonnegative when the matrix has no entries. -/
theorem linfty_opNorm_le_of_abs_le_mul_map_abs {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {M : Matrix m p ℝ} {A : Matrix m n ℝ} {B : Matrix n p ℝ} {c : ℝ}
    (hc : Nonempty m → Nonempty p → 0 ≤ c)
    (h : ∀ i j, |M i j| ≤ c * (A.map abs * B.map abs) i j) : ‖M‖ ≤ c * ‖A‖ * ‖B‖ := by
  rcases isEmpty_or_nonempty m with hm | hm
  · rw [Subsingleton.elim M 0, Subsingleton.elim A 0, norm_zero, norm_zero, mul_zero, zero_mul]
  rcases isEmpty_or_nonempty p with hp | hp
  · rw [Subsingleton.elim M 0, Subsingleton.elim B 0, norm_zero, norm_zero, mul_zero]
  have hc := hc hm hp
  have hprod := Matrix.mul_apply_nonneg (A := A.map abs) (B := B.map abs)
    (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
  refine linfty_opNorm_le_of_sum_norm_le (by positivity) fun i ↦ ?_
  calc ∑ j, ‖M i j‖ ≤ ∑ j, c * ‖(A.map abs * B.map abs) i j‖ :=
        Finset.sum_le_sum fun j _ ↦ by
          rw [Real.norm_eq_abs, Real.norm_of_nonneg (hprod i j)]
          exact h i j
    _ = c * ∑ j, ‖(A.map abs * B.map abs) i j‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ c * ‖A.map abs * B.map abs‖ :=
        mul_le_mul_of_nonneg_left (sum_norm_le_linfty_opNorm _ i) hc
    _ ≤ c * (‖A.map abs‖ * ‖B.map abs‖) :=
        mul_le_mul_of_nonneg_left (linfty_opNorm_mul _ _) hc
    _ = c * ‖A‖ * ‖B‖ := by
        rw [linfty_opNorm_map_eq A _ norm_abs_eq_norm,
          linfty_opNorm_map_eq B _ norm_abs_eq_norm,
          mul_assoc]

end OperatorNormBounds

/-- The topology underlying the `L∞` operator norm on finite matrices. -/
protected noncomputable abbrev linftyOpTopologicalSpace
    (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] : TopologicalSpace (Matrix m n α) :=
  (Matrix.linftyOpSeminormedAddCommGroup (m := m) (n := n) (α := α)).toPseudoMetricSpace
    |>.toUniformSpace |>.toTopologicalSpace

/-- The topology of the `L∞` operator norm is the entrywise topology on matrices.

This holds by `rfl` by design of Mathlib's `PiLp.pseudoMetricSpaceToPi`, which underlies
`Matrix.linftyOpSeminormedAddCommGroup`: it pulls back the `L^p` distance along `WithLp.toLp`
and then replaces the uniformity by the product uniformity, so the induced topology is the
product topology, which is Mathlib's topology on matrices. -/
theorem linftyOpTopologicalSpace_eq (m n : Type*) [Fintype m] [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] :
    Matrix.linftyOpTopologicalSpace m n α = (inferInstance : TopologicalSpace (Matrix m n α)) :=
  rfl

/-- Finite matrices over a complete normed additive group are complete for the
operator uniformity. -/
protected theorem linftyOpCompleteSpace {R p q : Type*} [NormedAddCommGroup R]
    [CompleteSpace R] [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q R)
      (Matrix.linftyOpNormedAddCommGroup (m := p) (n := q) (α := R)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → R))

namespace Norms.Operator
attribute [scoped instance] Matrix.linftyOpCompleteSpace
end Norms.Operator

/-- Finite matrices over a complete seminormed additive group are complete for the uniformity of
the entrywise sup norm. That uniformity is definitionally the product uniformity on `p → q → R`,
but it is not syntactically Mathlib's uniformity on matrices, so instance search does not find
Mathlib's completeness instance for the latter. -/
protected theorem elementwiseCompleteSpace {R p q : Type*} [SeminormedAddCommGroup R]
    [CompleteSpace R] [Fintype p] [Fintype q] :
    @CompleteSpace (Matrix p q R)
      (Matrix.seminormedAddCommGroup (m := p) (n := q) (α := R)).toUniformSpace :=
  inferInstanceAs (CompleteSpace (p → q → R))

namespace Norms.Elementwise
attribute [scoped instance] Matrix.elementwiseCompleteSpace
end Norms.Elementwise

/-- Over a complete normed ring, not necessarily commutative, the invertible matrices are open in
the space of all matrices, and `GL n A` has the subspace topology, for the entrywise topology. -/
instance instIsOpenUnitsOfCompleteSpace {n : Type*} [Fintype n] [DecidableEq n] {A : Type*}
    [NormedRing A] [CompleteSpace A] : IsOpenUnits (Matrix n n A) := by
  -- The operator-norm topology is the entrywise one by `rfl` (`linftyOpTopologicalSpace_eq`), so
  -- the statement for the units of a complete normed ring applies as is.
  open scoped Matrix.Norms.Operator in exact ⟨Units.isOpenEmbedding_val⟩

/-- **Invertibility of matrices of continuous functions is pointwise**: a square matrix over the
ring `C(X, A)` of continuous functions with values in a seminormed ring `A` is invertible exactly
when its value at every point of `X` is an invertible matrix over `A`. -/
theorem isUnit_continuousMap_iff_forall_isUnit {X n A : Type*} [TopologicalSpace X] [Fintype n]
    [DecidableEq n] [SeminormedRing A] {M : Matrix n n C(X, A)} :
    IsUnit M ↔ ∀ x, IsUnit (M.map (FunLike.evalRingHom _ x)) := by
  refine ⟨fun h x ↦ ?_, fun h ↦ ?_⟩
  · simpa only [RingHom.mapMatrix_apply] using
      h.map (FunLike.evalRingHom (β := fun _ ↦ A) C(X, A) x).mapMatrix
  -- The inverse matrices depend continuously on the point.
  have hM := M.continuous_map_evalRingHom
  have hinv : Continuous fun x ↦ (↑(h x).unit⁻¹ : Matrix n n A) := by
    -- The operator-norm topology is the entrywise one by `rfl` (`linftyOpTopologicalSpace_eq`).
    have hval : Topology.IsEmbedding (Units.val : GL n A → Matrix n n A) :=
      open scoped Matrix.Norms.Operator in NormedRing.isEmbedding_unitsVal
    exact Units.continuous_coe_inv.comp (hval.isInducing.continuous_iff.2 hM)
  let N : Matrix n n C(X, A) := of fun i j ↦ ⟨fun x ↦ (↑(h x).unit⁻¹ : Matrix n n A) i j,
    hinv.matrix_elem i j⟩
  have hN (x : X) : N.map (FunLike.evalRingHom _ x) = ↑(h x).unit⁻¹ := by ext; simp [N]
  refine ⟨⟨M, N, ext_map_evalRingHom fun x ↦ ?_, ext_map_evalRingHom fun x ↦ ?_⟩, rfl⟩ <;>
    rw [Matrix.map_mul, hN, Matrix.map_one _ (map_zero _) (map_one _)]
  exacts [(h x).mul_val_inv, (h x).val_inv_mul]

section

attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Conjugate transposition is continuous for the topology of the `L∞` operator norm. -/
protected theorem linftyOpContinuousStar (n : Type*) [Fintype n]
    (α : Type*) [SeminormedAddCommGroup α] [Star α] [ContinuousStar α] :
    ContinuousStar (Matrix n n α) :=
  linftyOpTopologicalSpace_eq n n α ▸ inferInstance

end

section

attribute [local instance] Matrix.linftyOpTopologicalSpace

variable (R : Type*) {m n α : Type*} [Fintype m] [Fintype n] [Semiring R]
  [SeminormedAddCommGroup α] [Module R α]

/-- `Matrix.of` as a continuous linear equivalence from entry functions to matrices with the
topology of the `L∞` operator norm. That topology is the entrywise topology
(`Matrix.linftyOpTopologicalSpace_eq`), so both directions are continuous as the identity. -/
def ofContinuousLinearEquiv : (m → n → α) ≃L[R] Matrix m n α :=
  { ofLinearEquiv R with
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

@[simp]
theorem coe_ofContinuousLinearEquiv :
    ⇑(ofContinuousLinearEquiv R : (m → n → α) ≃L[R] Matrix m n α) = of :=
  (rfl)

@[simp]
theorem coe_ofContinuousLinearEquiv_symm :
    ⇑(ofContinuousLinearEquiv R : (m → n → α) ≃L[R] Matrix m n α).symm = of.symm :=
  (rfl)

end

open scoped Norms.Operator in
/-- Each entry `N ↦ N i j` of a matrix is an analytic function of the matrix, for the `L∞` operator
norm. -/
theorem analyticAt_apply_apply {𝕜 F m n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Fintype m] [Fintype n] (i : m) (j : n)
    (M : Matrix m n F) : AnalyticAt 𝕜 (fun N : Matrix m n F ↦ N i j) M :=
  (((ContinuousLinearMap.proj (R := 𝕜) j).comp (ContinuousLinearMap.proj i)).comp
    (ofContinuousLinearEquiv 𝕜).symm.toContinuousLinearMap).analyticAt M

open scoped Norms.Operator in
/-- Pulling back a function on matrices along `Matrix.of` preserves analyticity, for the `L∞`
operator norm on matrices. -/
theorem _root_.AnalyticAt.comp_matrix_of {𝕜 F G m n : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [Fintype m] [Fintype n] {f : Matrix m n F → G} {M : Matrix m n F}
    (hf : AnalyticAt 𝕜 f M) :
    AnalyticAt 𝕜 (fun z : m → n → F ↦ f (of z)) (fun i j ↦ M i j) := by
  have hof : ∀ z : m → n → F, (ofContinuousLinearEquiv 𝕜).toContinuousLinearMap z = of z :=
    fun z ↦ congrFun (coe_ofContinuousLinearEquiv 𝕜) z
  have hM : of (fun i j ↦ M i j) = M := by ext i j; simp
  exact (hf.comp_of_eq ((ofContinuousLinearEquiv 𝕜).toContinuousLinearMap.analyticAt _)
    ((hof _).trans hM)).congr (.of_forall fun z ↦ congrArg f (hof z))

section

open Filter Topology

variable {ι l m n R : Type*} [Fintype m] [NonUnitalSeminormedRing R] {f : Filter ι}

/-- A family of matrices with entries bounded along `f`, times a family tending to `0`, tends
to `0`. -/
theorem isBoundedUnder_le_mul_tendsto_zero {F : ι → Matrix l m R} {H : ι → Matrix m n R}
    (hF : ∀ i k, IsBoundedUnder (· ≤ ·) f fun x ↦ ‖F x i k‖) (hH : Tendsto H f (𝓝 0)) :
    Tendsto (fun x ↦ F x * H x) f (𝓝 0) := by
  rw [tendsto_iff_tendsto_apply] at hH ⊢
  intro i j
  simpa only [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_const_zero] using
    tendsto_finsetSum _ fun k _ ↦ Filter.isBoundedUnder_le_mul_tendsto_zero (hF i k) (hH k j)

/-- A family of matrices tending to `0`, times a family with entries bounded along `f`, tends
to `0`. -/
theorem tendsto_zero_mul_isBoundedUnder_le {H : ι → Matrix l m R} {F : ι → Matrix m n R}
    (hH : Tendsto H f (𝓝 0)) (hF : ∀ k j, IsBoundedUnder (· ≤ ·) f fun x ↦ ‖F x k j‖) :
    Tendsto (fun x ↦ H x * F x) f (𝓝 0) := by
  rw [tendsto_iff_tendsto_apply] at hH ⊢
  intro i j
  simpa only [Matrix.mul_apply, Matrix.zero_apply, Finset.sum_const_zero] using
    tendsto_finsetSum _ fun k _ ↦ (hH i k).zero_mul_isBoundedUnder_le (hF k j)

end

section MulVec

open scoped Matrix.Norms.Operator

/-- Multiplying a matrix by a vector is a bounded bilinear map, for the `L∞` operator norm on
matrices and the maximum norm on vectors. -/
theorem isBoundedBilinearMap_mulVec {𝕜 α m n : Type*} [CommSemiring 𝕜] [SeminormedRing α]
    [Algebra 𝕜 α] [Fintype m] [Fintype n] :
    IsBoundedBilinearMap 𝕜 fun p : Matrix m n α × (n → α) ↦ p.1 *ᵥ p.2 where
  add_left := add_mulVec
  smul_left := smul_mulVec
  add_right := mulVec_add
  smul_right c A v := mulVec_smul A c v
  bound := ⟨1, one_pos, fun A v ↦ by simpa using linfty_opNorm_mulVec A v⟩

/-- The affine map `x ↦ A x + b` is `‖A‖`-Lipschitz for the maximum norm on vectors, where `‖A‖`
is the `L∞` operator norm, the largest row sum of entry norms. -/
theorem lipschitzWith_linfty_opNNNorm_mulVec_add {α m n : Type*} [NonUnitalSeminormedRing α]
    [Fintype m] [Fintype n] (A : Matrix m n α) (b : m → α) :
    LipschitzWith ‖A‖₊ fun x : n → α ↦ A *ᵥ x + b :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, mulVec_sub] using linfty_opNorm_mulVec A (x - y)

/-- **The `L∞` operator norm is the least Lipschitz constant of an affine map.** Over a
nontrivially normed field that is a normed `ℝ`-algebra, such as `ℝ` or `ℂ`, for a constant
`K ≥ 0`, the affine map `x ↦ A x + b` is `K`-Lipschitz for the maximum norm on vectors if and only
if `‖A‖ ≤ K`. The `ℝ`-algebra structure is needed: over `ℚ_[p]` the row `[1, 1]` has norm `2`, but
`x ↦ x 0 + x 1` is `1`-Lipschitz by the ultrametric inequality. -/
theorem linfty_opNNNorm_le_iff_lipschitzWith_mulVec_add {α m n : Type*}
    [NontriviallyNormedField α] [NormedAlgebra ℝ α] [Fintype m] [Fintype n] (A : Matrix m n α)
    (b : m → α) {K : NNReal} :
    ‖A‖₊ ≤ K ↔ LipschitzWith K fun x : n → α ↦ A *ᵥ x + b := by
  have h : (fun x : n → α ↦ A *ᵥ x + b) =
      (· + b) ∘ ContinuousLinearMap.mk A.mulVecLin
        (continuous_const.matrix_mulVec continuous_id) := by
    ext x : 1
    simp [← ContinuousLinearMap.coe_coe]
  rw [h, (isometry_add_right b).lipschitzWith_iff,
    ← ContinuousLinearMap.opNorm_le_iff_lipschitzWith, linfty_opNNNorm_eq_opNNNorm]
  exact NNReal.coe_le_coe.symm

end MulVec

section Contraction

open Filter Topology

variable {n R : Type*} [Fintype n] [DecidableEq n] [SeminormedRing R]

/-- A square matrix that contracts the maximum norm on vectors, `‖G *ᵥ v‖ ≤ q * ‖v‖` for every
`v` with `q < 1`, is topologically nilpotent: its powers tend to `0`. -/
theorem isTopologicallyNilpotent_of_norm_mulVec_le {G : Matrix n n R} {q : ℝ} (hq : q < 1)
    (h : ∀ v, ‖G *ᵥ v‖ ≤ q * ‖v‖) : IsTopologicallyNilpotent G := by
  -- Replace `q` by the nonnegative bound `r = max q 0`, so that the bound can be iterated.
  set r := max q 0
  have hrv (v : n → R) : ‖G *ᵥ v‖ ≤ r * ‖v‖ :=
    (h v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg v))
  have hpow (k : ℕ) (v : n → R) : ‖(G ^ k) *ᵥ v‖ ≤ r ^ k * ‖v‖ := by
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec, pow_succ', mul_assoc]
      exact (hrv _).trans (mul_le_mul_of_nonneg_left (ih v) (le_max_right _ _))
  refine tendsto_iff_forall_tendsto_mulVec.2 fun v ↦ ?_
  rw [zero_mulVec]
  refine squeeze_zero_norm (fun k ↦ hpow k v) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_right q 0)
    (max_lt hq one_pos)).mul_const ‖v‖

end Contraction

section Inverse

open Asymptotics Filter Topology

variable {α n R : Type*} [Fintype n] [DecidableEq n] [NormedCommRing R] [HasSummableGeomSeries R]
  {L : Filter α} {g : α → Matrix n n R}

/-- Square matrices tending to the identity along a filter have inverses with entries bounded
along it. -/
theorem isBigO_inv_apply_of_tendsto_one (hg : Tendsto g L (𝓝 1)) (k l : n) :
    (fun x ↦ (g x)⁻¹ k l) =O[L] fun _ ↦ (1 : ℝ) := by
  have hc : ContinuousAt Ring.inverse (1 : Matrix n n R).det := by
    simpa using NormedRing.inverse_continuousAt (1 : Rˣ)
  have hinv : Tendsto (fun x ↦ (g x)⁻¹) L (𝓝 1) := by
    simpa [Function.comp_def] using (continuousAt_matrix_inv _ hc).tendsto.comp hg
  exact (((continuous_apply_apply k l).tendsto _).comp hinv).isBigO_one ℝ

/-- If square matrices `g` tend to the identity along a filter and `h - g = O(a)` entrywise, then
`g⁻¹ h - 1 = g⁻¹ (h - g) = O(a)` entrywise. -/
theorem isBigO_inv_mul_sub_one_apply_of_tendsto_one {F : Type*} [SeminormedAddCommGroup F]
    {a : α → F} {h : α → Matrix n n R} (hg : Tendsto g L (𝓝 1))
    (hhg : ∀ i j, (fun x ↦ (h x - g x) i j) =O[L] a) (k l : n) :
    (fun x ↦ ((g x)⁻¹ * h x - 1) k l) =O[L] a := by
  have hsum : (fun x ↦ ∑ m, (g x)⁻¹ k m * (h x - g x) m l) =O[L] a :=
    IsBigO.fun_sum fun m _ ↦ ((isBigO_inv_apply_of_tendsto_one hg k m).mul
      (hhg m l).norm_right).trans_le fun x ↦ by simp
  refine hsum.congr' ?_ .rfl
  have hdet : Tendsto (fun x ↦ (g x).det) L (𝓝 1) := by
    simpa [Function.comp_def] using ((continuous_id.matrix_det).tendsto 1).comp hg
  filter_upwards [hdet.eventually (Units.isOpen.mem_nhds isUnit_one)] with x hx
  rw [← Matrix.mul_apply, Matrix.mul_sub, Matrix.nonsing_inv_mul _ hx]

/-- If square matrices `g` tend to the identity along a filter and `g - 1 = O(a)` entrywise, then
`g⁻¹ - 1 = -g⁻¹ (g - 1) = O(a)` entrywise. -/
theorem isBigO_inv_sub_one_apply_of_tendsto_one {F : Type*} [SeminormedAddCommGroup F]
    {a : α → F} (hg : Tendsto g L (𝓝 1)) (hga : ∀ i j, (fun x ↦ (g x - 1) i j) =O[L] a) (k l : n) :
    (fun x ↦ ((g x)⁻¹ - 1) k l) =O[L] a := by
  simpa using isBigO_inv_mul_sub_one_apply_of_tendsto_one (h := fun _ ↦ 1) hg
    (fun i j ↦ by simpa [← neg_sub (g _)] using (hga i j).neg_left) k l

end Inverse

end Matrix
