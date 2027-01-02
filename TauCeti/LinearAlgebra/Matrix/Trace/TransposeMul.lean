/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Invertible
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Projection
import Mathlib.Tactic.Ring
import TauCeti.Algebra.BigOperators.Finset.SumComm

/-!
# The trace pairing `tr (Aᵀ * B)` of matrices

The trace pairing `A : B = tr (Aᵀ * B)` is the entrywise (Frobenius) contraction
`∑ i, ∑ j, A i j * B i j` of two matrices of the same shape. This file collects its
coordinate-free properties over rings without a star structure, spelled with Mathlib's
`Matrix.trace`, transpose and multiplication. Over a type with a star operation, the coordinate
formula also gives the one for the conjugate-linear pairing `tr (Aᴴ * B)`.

Bilinearity is Mathlib's `Matrix.trace_add`, `Matrix.trace_smul`, `Matrix.add_mul` and
`Matrix.transpose_add`; compatibility with transposition, `tr (Aᵀ * B) = tr (A * Bᵀ)`, is
Mathlib's `Matrix.trace_transpose_mul` applied to `A` and `Bᵀ`.

## Main results

* `Matrix.trace_transpose_mul_eq_sum`: the trace pairing is the sum of entrywise products.
* `Matrix.trace_conjTranspose_mul_eq_sum`: `tr (Aᴴ * B)` is the sum of the products
  `star (A i j) * B i j`.
* `Matrix.trace_transpose_mul_comm`: the trace pairing is symmetric.
* `Matrix.sum_mul_transpose_eq_neg_of_skew`: transposition negates the pairing with a skew matrix.
* `Matrix.sum_mul_antisymmetrize_eq_of_skew`: the pairing with a skew matrix depends only on the
  skew part of the other matrix.
* `Matrix.sum_mul_antisymmetrize_mul_antisymmetrize_eq_of_skew`: the pairing with an array skew in
  each pair depends only on the skew parts of both test matrices.
* `Matrix.IsSymm.trace_transpose_mul_eq_zero`: symmetric and skew-symmetric matrices are
  orthogonal for the trace pairing.
* `Matrix.trace_transpose_mul_self_nonneg`, `Matrix.trace_transpose_mul_self_eq_zero_iff`: over a
  strictly ordered ring the trace pairing is positive definite.
* `Matrix.mul_self_le_trace_transpose_mul_self`: the trace pairing of a matrix with itself bounds
  the square of each entry.
* `Matrix.trace_transpose_mul_of_transpose_mul_eq_one`: the congruence `A ↦ O A Oᵀ` by a matrix
  with orthonormal columns, in particular by an orthogonal matrix, preserves the trace pairing.
* `Matrix.trace_transpose_mul_mul_right_of_mul_transpose_eq_one`: right multiplication by a matrix
  with orthonormal rows preserves the trace pairing.
* `Matrix.sum_sum_sq_sub_mul`: the sum of the squared entries of `B - A Q`, for a matrix `Q` with
  orthonormal rows, in terms of `tr (Bᵀ * A * Q)`.
* `Matrix.exists_trace_transpose_mul_orthogonal_projection_commute`: over an ordered field, a
  subspace of matrices has a projection that is orthogonal for the trace pairing and commutes
  with each map that has an adjoint and preserves the subspace together with its adjoint.
-/

public section

namespace Matrix

variable {l m n R : Type*} [Fintype m] [Fintype n]

/-- The trace pairing `tr (Aᵀ * B)` is the sum `∑ i, ∑ j, A i j * B i j` of entrywise products. -/
theorem trace_transpose_mul_eq_sum [AddCommMonoid R] [Mul R] (A B : Matrix m n R) :
    (Aᵀ * B).trace = ∑ i, ∑ j, A i j * B i j := by
  simp only [trace, diag, Matrix.mul_apply, transpose_apply]
  exact Finset.sum_comm

/-- The conjugate-transpose trace pairing `tr (Aᴴ * B)` is the sum
`∑ i, ∑ j, star (A i j) * B i j`. -/
theorem trace_conjTranspose_mul_eq_sum [AddCommMonoid R] [Mul R] [Star R] (A B : Matrix m n R) :
    (Aᴴ * B).trace = ∑ i, ∑ j, star (A i j) * B i j := by
  simp only [conjTranspose, transpose_map, trace_transpose_mul_eq_sum, map_apply]

/-- The trace pairing is symmetric: `tr (Aᵀ * B) = tr (Bᵀ * A)`. -/
theorem trace_transpose_mul_comm [AddCommMonoid R] [CommMagma R] (A B : Matrix m n R) :
    (Aᵀ * B).trace = (Bᵀ * A).trace := by
  rw [← trace_transpose, transpose_mul, transpose_transpose]

/-- Transposing the second matrix negates its contraction against a skew matrix. -/
theorem sum_mul_transpose_eq_neg_of_skew [NonUnitalNonAssocRing R]
    (A U : Matrix n n R) (hA : Aᵀ = -A) :
    (∑ i, ∑ j, A i j * Uᵀ i j) = -(∑ i, ∑ j, A i j * U i j) := by
  rw [← trace_transpose_mul_eq_sum, ← trace_transpose_mul_eq_sum, trace_transpose_mul A U,
    hA, Matrix.neg_mul, trace_neg, neg_neg]

/-- Contracting a skew matrix against a test matrix is unchanged by antisymmetrizing the test. -/
theorem sum_mul_antisymmetrize_eq_of_skew [Ring R] [Invertible (2 : R)]
    (A U : Matrix n n R) (hA : Aᵀ = -A) :
    (∑ i, ∑ j, A i j * ((U - Uᵀ) i j * ⅟(2 : R))) = ∑ i, ∑ j, A i j * U i j := by
  calc
    _ = (∑ i, ∑ j, (A i j * U i j - A i j * Uᵀ i j)) * ⅟(2 : R) := by
      simp only [Matrix.sub_apply, ← mul_assoc, mul_sub, Finset.sum_mul]
    _ = _ := by
      simp only [Finset.sum_sub_distrib, sum_mul_transpose_eq_neg_of_skew A U hA,
        sub_neg_eq_add, ← mul_two]
      rw [mul_assoc, mul_invOf_self, mul_one]

/-- Contracting an array skew in both index pairs with two test matrices is unchanged by
antisymmetrizing each test matrix. The two index types may be different. -/
theorem sum_mul_antisymmetrize_mul_antisymmetrize_eq_of_skew [Ring R] [Invertible (2 : R)]
    (A : m → m → n → n → R) (U : Matrix m m R) (V : Matrix n n R)
    (hfirst : ∀ i j k l, A i j k l = -A j i k l)
    (hlast : ∀ i j k l, A i j k l = -A i j l k) :
    (∑ i, ∑ j, ∑ k, ∑ l,
      A i j k l * ((U - Uᵀ) i j * ⅟(2 : R)) * ((V - Vᵀ) k l * ⅟(2 : R))) =
      ∑ i, ∑ j, ∑ k, ∑ l, A i j k l * U i j * V k l := by
  have hright (i j : m) :
      (∑ k, ∑ l, A i j k l * ((U - Uᵀ) i j * ⅟(2 : R)) *
        ((V - Vᵀ) k l * ⅟(2 : R))) =
      ∑ k, ∑ l, A i j k l * ((U - Uᵀ) i j * ⅟(2 : R)) * V k l := by
    let B := Matrix.of fun k l ↦ A i j k l * ((U - Uᵀ) i j * ⅟(2 : R))
    have hB : Bᵀ = -B := Matrix.ext fun k l ↦ by
      rw [transpose_apply, Matrix.neg_apply]
      simp only [B, of_apply]
      rw [hlast i j l k, neg_mul]
    exact B.sum_mul_antisymmetrize_eq_of_skew V hB
  have hleft (k l : n) :
      (∑ i, ∑ j, A i j k l * ((U - Uᵀ) i j * ⅟(2 : R)) * V k l) =
      ∑ i, ∑ j, A i j k l * U i j * V k l := by
    simpa only [Finset.sum_mul, of_apply] using congrArg (fun z : R ↦ z * V k l)
      ((Matrix.of fun i j ↦ A i j k l).sum_mul_antisymmetrize_eq_of_skew U
        (Matrix.ext fun i j ↦ hfirst j i k l))
  simp_rw [hright]
  rw [Finset.sum_comm_pairs]
  simp_rw [hleft]
  exact Finset.sum_comm_pairs.symm

/-- A symmetric and a skew-symmetric matrix are orthogonal for the trace pairing. -/
theorem IsSymm.trace_transpose_mul_eq_zero [CommRing R] [NoZeroDivisors R] [CharZero R]
    {A B : Matrix n n R} (hA : A.IsSymm) (hB : Bᵀ = -B) : (Aᵀ * B).trace = 0 := by
  have h : (Aᵀ * B).trace = -(Aᵀ * B).trace := by
    conv_lhs => rw [trace_transpose_mul_comm, hB, Matrix.neg_mul, trace_neg, trace_mul_comm]
    rw [hA.eq]
  rwa [eq_neg_iff_add_eq_zero, add_self_eq_zero] at h

/-- Over an ordered ring the trace pairing of a matrix with itself is nonnegative. -/
theorem trace_transpose_mul_self_nonneg [Ring R] [LinearOrder R] [IsOrderedRing R]
    (A : Matrix m n R) : 0 ≤ (Aᵀ * A).trace := by
  rw [trace_transpose_mul_eq_sum]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => mul_self_nonneg (A i j)

/-- Over an ordered ring the square of each entry of `A` is at most the trace pairing
`tr (Aᵀ * A)`, the sum of the squares of all entries. -/
theorem mul_self_le_trace_transpose_mul_self [Ring R] [LinearOrder R] [IsOrderedRing R]
    (A : Matrix m n R) (i : m) (j : n) : A i j * A i j ≤ (Aᵀ * A).trace := by
  rw [trace_transpose_mul_eq_sum]
  calc A i j * A i j ≤ ∑ j', A i j' * A i j' :=
        Finset.single_le_sum (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', A i' j' * A i' j' :=
        Finset.single_le_sum (f := fun i' ↦ ∑ j', A i' j' * A i' j')
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ i)

/-- Over a strictly ordered ring the trace pairing of a matrix with itself vanishes only at
zero. -/
@[simp]
theorem trace_transpose_mul_self_eq_zero_iff [Ring R] [LinearOrder R] [IsStrictOrderedRing R]
    {A : Matrix m n R} : (Aᵀ * A).trace = 0 ↔ A = 0 := by
  rw [← vec_dotProduct_vec, dotProduct_self_eq_zero, vec_eq_zero_iff]

/-- Scaling a matrix scales the sum of its squared entries by the square of the scalar. -/
theorem sum_sum_smul_sq [CommSemiring R] (A : Matrix m n R) (r : R) :
    ∑ i, ∑ j, (r • A) i j ^ 2 = r ^ 2 * ∑ i, ∑ j, A i j ^ 2 := by
  simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]

/-- The sum of the squared entries of a nonzero matrix is positive. -/
theorem sum_sum_sq_pos [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R]
    (A : Matrix m n R) (hA : A ≠ 0) : 0 < ∑ i, ∑ j, A i j ^ 2 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hA (Matrix.ext h)
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
      ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero hij⟩⟩

/-- Applying the congruence `A ↦ O A Oᵀ` to both arguments, for a matrix `O` with
orthonormal columns, `Oᵀ * O = 1`, preserves the trace pairing. This applies to every
orthogonal matrix, reflections included, through `Matrix.mem_orthogonalGroup_iff'`. -/
theorem trace_transpose_mul_of_transpose_mul_eq_one [Fintype l] [DecidableEq n] [CommSemiring R]
    {O : Matrix l n R} (hO : Oᵀ * O = 1) (A B : Matrix n n R) :
    ((O * A * Oᵀ)ᵀ * (O * B * Oᵀ)).trace = (Aᵀ * B).trace := by
  have h : (O * A * Oᵀ)ᵀ * (O * B * Oᵀ) = O * (Aᵀ * B) * Oᵀ := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Oᵀ O, hO, Matrix.one_mul]
  rw [h, trace_mul_cycle, ← Matrix.mul_assoc, hO, Matrix.one_mul]

/-- Right multiplication of both arguments by a matrix `O` with orthonormal rows, `O * Oᵀ = 1`, in
particular by an orthogonal matrix, preserves the trace pairing. -/
theorem trace_transpose_mul_mul_right_of_mul_transpose_eq_one [Fintype l] [DecidableEq n]
    [CommSemiring R] {O : Matrix n l R} (hO : O * Oᵀ = 1) (A B : Matrix m n R) :
    ((A * O)ᵀ * (B * O)).trace = (Aᵀ * B).trace := by
  rw [transpose_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, hO,
    Matrix.mul_one]

/-- Right multiplication by a matrix with orthonormal rows preserves the sum of the
squared entries. -/
theorem sum_sum_sq_mul_of_mul_transpose_eq_one [Fintype l] [DecidableEq n] [CommSemiring R]
    (A : Matrix m n R) {O : Matrix n l R} (hO : O * Oᵀ = 1) :
    ∑ i, ∑ j, (A * O) i j ^ 2 = ∑ i, ∑ j, A i j ^ 2 := by
  simp_rw [sq, ← trace_transpose_mul_eq_sum]
  exact trace_transpose_mul_mul_right_of_mul_transpose_eq_one hO A A

/-- **The Procrustes identity.** For a matrix `Q` with orthonormal rows, `Q * Qᵀ = 1`, in particular
for an orthogonal matrix, the sum of the squared entries of `B - A Q` is the sum for `B` plus the
sum for `A` minus twice the trace of `Bᵀ A Q`. -/
theorem sum_sum_sq_sub_mul {k : Type*} [Fintype k] [DecidableEq m] [CommRing R] (A : Matrix k m R)
    (B : Matrix k n R) {Q : Matrix m n R} (hQ : Q * Qᵀ = 1) :
    ∑ i, ∑ j, (B - A * Q) i j ^ 2 =
      ∑ i, ∑ j, B i j ^ 2 + ∑ i, ∑ j, A i j ^ 2 - 2 * (Bᵀ * A * Q).trace := by
  have h : ((A * Q)ᵀ * B).trace = (Bᵀ * A * Q).trace := by
    rw [trace_transpose_mul_comm, Matrix.mul_assoc]
  simp_rw [sq, ← trace_transpose_mul_eq_sum]
  rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, trace_sub, trace_sub,
    trace_sub, trace_transpose_mul_mul_right_of_mul_transpose_eq_one hQ, h,
    Matrix.mul_assoc]
  ring

/-- **Equivariant orthogonal projection for the trace pairing.** Let `S` be a subspace of the
`m × n` matrices over an ordered field. There is a projection `P` onto `S` that is orthogonal for
the trace pairing `tr (Xᵀ * Y)`. It commutes with each map `T` that preserves `S`, if `T` has an
adjoint `U` for the trace pairing that also preserves `S`. The map `T` need not be given as
linear: the adjoint identity makes it additive. -/
theorem exists_trace_transpose_mul_orthogonal_projection_commute {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] (S : Submodule K (Matrix m n K)) :
    ∃ P : Matrix m n K →ₗ[K] Matrix m n K, (∀ X, P X ∈ S) ∧ (∀ X ∈ S, P X = X) ∧
      (∀ X, ∀ Y ∈ S, trace ((X - P X)ᵀ * Y) = 0) ∧
      ∀ (T U : Matrix m n K → Matrix m n K),
        (∀ X Y, trace (Xᵀ * T Y) = trace ((U X)ᵀ * Y)) →
        (∀ X ∈ S, T X ∈ S) → (∀ X ∈ S, U X ∈ S) → ∀ X, P (T X) = T (P X) := by
  let B : LinearMap.BilinForm K (Matrix m n K) :=
    LinearMap.mk₂ K (fun X Y => trace (Xᵀ * Y))
      (by intros; simp [Matrix.add_mul]) (by intros; simp)
      (by intros; simp [Matrix.mul_add]) (by intros; simp)
  have hB (X Y : Matrix m n K) : B X Y = trace (Xᵀ * Y) := rfl
  have pos (X : S) (h : B X X = 0) : X = 0 :=
    Subtype.ext (trace_transpose_mul_self_eq_zero_iff.mp ((hB _ _).symm.trans h))
  have hr : B.IsRefl := fun X Y h ↦ by rwa [hB, trace_transpose_mul_comm, ← hB]
  have hc : IsCompl S (B.orthogonal S) :=
    LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate hr
      ⟨fun X h => pos X (h X), fun X h => pos X (h X)⟩
  refine ⟨S.projection _ hc, Submodule.projection_apply_mem hc,
    fun _ => Submodule.projection_apply_of_mem_left hc, fun X Y hY => ?_,
    fun T U adj ht hu X => ?_⟩
  · -- The component `X - P X` lies in the orthogonal complement of `S`.
    rw [trace_transpose_mul_comm, ← hB]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp (Submodule.sub_projection_mem hc X) Y hY
  -- The trace pairing is nondegenerate, so the adjoint identity makes `T` preserve subtraction.
  have sub (X Y : Matrix m n K) : T (X - Y) = T X - T Y := by
    have h (Z : Matrix m n K) : trace (Zᵀ * (T (X - Y) - (T X - T Y))) = 0 := by
      simp only [Matrix.mul_sub, trace_sub, adj, sub_self]
    exact sub_eq_zero.mp (trace_transpose_mul_self_eq_zero_iff.mp (h _))
  -- The adjoint `U` preserves `S`, so `T` maps the component of `X` orthogonal to `S` into the
  -- orthogonal complement.
  have h : T (X - S.projection _ hc X) ∈ B.orthogonal S := by
    refine LinearMap.BilinForm.mem_orthogonal_iff.mpr fun Y hy ↦ ?_
    rw [hB, adj, ← hB]
    exact LinearMap.BilinForm.mem_orthogonal_iff.mp
      (Submodule.sub_projection_mem hc X) _ (hu Y hy)
  rw [sub] at h
  have hz := Submodule.projection_apply_of_mem_right hc h
  rw [map_sub, Submodule.projection_apply_of_mem_left hc
    (ht _ (Submodule.projection_apply_mem hc X))] at hz
  exact sub_eq_zero.mp hz

end Matrix
