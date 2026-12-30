/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
import TauCeti.LinearAlgebra.Basis.BaseChange.Algebra
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Expansion
import TauCeti.LinearAlgebra.Basis.NonnegRepr.Map
import TauCeti.LinearAlgebra.Matrix.Module
import TauCeti.LinearAlgebra.Matrix.MulVec.Basic
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Finite multiplicatively closed sets of basis vectors

A nonempty finite subset of a group which is closed under multiplication contains the unit. This
file proves the analogue for a ring with a basis `b` which contains the unit, `b e = 1`, and has
nonnegative structure constants. Say that `b k` occurs in `x` if the coordinate of `x` at `b k` is
nonzero. Let `J` be a nonempty finite set of indices such that every basis vector which occurs in a
product `b i * b j` with `i, j ∈ J` has its index in `J`, and suppose that for each `i ∈ J` the unit
occurs in some product `b i * b j`, where `j` need not be in `J`. Then `e ∈ J`. The basis itself may
be infinite.

For the integral group ring of a group this is the statement about groups. For the Grothendieck
ring of a semisimple tensor category it says that finitely many simple objects whose tensor products
decompose into the same simple objects include the tensor unit.

The proof compares two vectors for the matrix of left multiplication by `∑ i ∈ J, b i` on the span
of the `b i` with `i ∈ J`. It has a nonnegative eigenvector for its spectral radius `t`, by the
Perron–Frobenius theorem. If `e ∉ J`, then multiplying this eigenvector on the right by a suitable
`b j` and projecting to the span gives a positive vector `x` which the matrix maps to a vector
strictly smaller than `t x` in every coordinate, which contradicts the Collatz–Wielandt formula.

## Main results

* `Module.Basis.mem_of_finite_of_mul_mem_of_injective`: the statement for a basis over a commutative
  semiring `R` with an injective homomorphism `φ : R →+* ℝ` for which the images of the structure
  constants are nonnegative.
* `Module.Basis.mem_of_finite_of_mul_mem`: the statement for a basis over `ℤ`.
-/

public section

open scoped TensorProduct Matrix

namespace Module.Basis

variable {ι : Type*}

section Real

variable {A : Type*} [Ring A] [Algebra ℝ A] (b : Basis ι ℝ A) {J : Set ι} [Fintype J]

variable (J) in
/-- The sum of the basis vectors with index in `J`. -/
private noncomputable def indexSum : A :=
  ∑ i : J, b i

variable (J) in
/-- The matrix of left multiplication by `∑ i ∈ J, b i` on the span of the `b i` with `i ∈ J`. -/
private noncomputable def indexSumMatrix : Matrix J J ℝ :=
  .of fun k i ↦ b.repr (b.indexSum J * b i) k

private theorem indexSumMatrix_apply (k i : J) :
    b.indexSumMatrix J k i = b.repr (b.indexSum J * b i) k := rfl

/-- If the products of the `b i` with `i ∈ J` are combinations of the `b k` with `k ∈ J`, then so
is the product of `∑ i ∈ J, b i` with any such combination. -/
private theorem indexSum_mul_sum_smul
    (hmul : ∀ i ∈ J, ∀ j ∈ J, ∀ k, b.repr (b i * b j) k ≠ 0 → k ∈ J) (w : J → ℝ) :
    b.indexSum J * ∑ i : J, w i • b i = ∑ k : J, (b.indexSumMatrix J *ᵥ w) k • b k := by
  have h (i : J) : b.indexSum J * b i = ∑ k : J, b.indexSumMatrix J k i • b k := by
    simp only [indexSumMatrix_apply, ← b.coord_apply]
    refine (b.sum_coord_smul_of_support_subset (T := J.toFinset) fun k hk ↦ ?_).symm.trans
      (Finset.sum_set_coe (f := fun k ↦ b.coord k (b.indexSum J * b i) • b k) J).symm
    -- A basis vector occurring in the product occurs in some `b j * b i` with `j ∈ J`.
    rw [Finsupp.mem_support_iff, indexSum, Finset.sum_mul, ← b.coord_apply, map_sum] at hk
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [b.coord_apply] at hj
    exact Set.mem_toFinset.2 (hmul j j.property i i.property k hj)
  -- Expand by the row `w` and then by the columns of the matrix.
  have h' := Matrix.sum_mul_apply_smul (.replicateRow Unit w) (b.indexSumMatrix J)ᵀ
    (fun k : J ↦ b k) ()
  rw [← Matrix.replicateRow_vecMul, Matrix.vecMul_transpose] at h'
  simp only [Matrix.replicateRow_apply, Matrix.transpose_apply] at h'
  simp only [Finset.mul_sum, mul_smul_comm, h]
  exact h'.symm

private theorem indexSum_eq : b.indexSum J = ∑ i : J, (1 : ℝ) • b i := by
  simp [indexSum]

private theorem repr_indexSum_nonneg (k : ι) : 0 ≤ b.repr (b.indexSum J) k := by
  rw [indexSum_eq]
  exact b.repr_sum_smul_nonneg (w := fun _ : J ↦ 1) (fun _ _ ↦ zero_le_one)
    (fun i _ ↦ b.repr_self_nonneg i) k

private theorem indexSumMatrix_nonneg (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k) (k i : J) :
    0 ≤ b.indexSumMatrix J k i := by
  rw [indexSumMatrix_apply]
  exact b.repr_mul_nonneg hb b.repr_indexSum_nonneg (b.repr_self_nonneg i) k

/-- For the spectral radius `t` of its matrix on the span of the `b i` with `i ∈ J`, left
multiplication by `∑ i ∈ J, b i` has an eigenvector with nonnegative coordinates in which the basis
vector `b e` occurs. It is the product of an eigenvector in this span with some `b j`. -/
private theorem exists_indexSum_mul_eq_smul [Nonempty J] {e : ι}
    (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k)
    (hmul : ∀ i ∈ J, ∀ j ∈ J, ∀ k, b.repr (b i * b j) k ≠ 0 → k ∈ J)
    (hinv : ∀ i ∈ J, ∃ j, b.repr (b i * b j) e ≠ 0) :
    ∃ (t : ℝ) (z : A), (∀ x : J → ℝ, (∀ i, 0 < x i) →
        ∃ i, t * x i ≤ (b.indexSumMatrix J *ᵥ x) i) ∧
      b.indexSum J * z = t • z ∧ (∀ k, 0 ≤ b.repr z k) ∧ 0 < b.repr z e := by
  classical
  have hL := b.indexSumMatrix_nonneg (J := J) hb
  obtain ⟨t, -, hρ, v, hv, hv₀, hLv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hL
  obtain ⟨i₀, hi₀⟩ : ∃ i, v i ≠ 0 := by simpa using Function.ne_iff.1 hv₀
  obtain ⟨j, hj⟩ := hinv i₀ i₀.property
  have hv' : ∀ k, 0 ≤ b.repr (∑ i : J, v i • b i) k :=
    b.repr_sum_smul_nonneg (fun i _ ↦ hv i) fun i _ ↦ b.repr_self_nonneg i
  have hz : ∀ k, 0 ≤ b.repr ((∑ i : J, v i • b i) * b j) k :=
    b.repr_mul_nonneg hb hv' (b.repr_self_nonneg j)
  refine ⟨t, (∑ i : J, v i • b i) * b j,
    (Matrix.ofReal_le_spectralRadius_iff_forall_pos_exists_le_mulVec hL).1 hρ.ge, ?_, hz,
    (hz e).lt_of_ne' (b.repr_mul_ne_zero hb hv' (b.repr_self_nonneg j) (i := i₀) ?_ (by simp) hj)⟩
  · rw [← mul_assoc, b.indexSum_mul_sum_smul hmul, hLv, ← smul_mul_assoc, Finset.smul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul]
  · rwa [b.repr_sum_smul_apply_of_injOn Subtype.val_injective.injOn v (Finset.mem_univ i₀)]

omit [Fintype J] in
/-- The case `R = ℝ` of `Module.Basis.mem_of_finite_of_mul_mem_of_injective`. -/
private theorem mem_of_finite_of_mul_mem_real {e : ι} (he : b e = 1)
    (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k) (hJ : J.Finite) (hJ₀ : J.Nonempty)
    (hmul : ∀ i ∈ J, ∀ j ∈ J, ∀ k, b.repr (b i * b j) k ≠ 0 → k ∈ J)
    (hinv : ∀ i ∈ J, ∃ j, b.repr (b i * b j) e ≠ 0) : e ∈ J := by
  classical
  by_contra heJ
  have := hJ.fintype
  have := hJ₀.to_subtype
  obtain ⟨t, z, ht, hsz, hz₀, hze⟩ := b.exists_indexSum_mul_eq_smul hb hmul hinv
  -- Split off from `z` its part `x` in the span of the `b i` with `i ∈ J`, and its unit part. The
  -- rest `y` has nonnegative coordinates.
  obtain ⟨x, hx⟩ : ∃ x : J → ℝ, ∀ k, x k = b.repr z k := ⟨_, fun _ ↦ rfl⟩
  let y : A := z - ∑ i : J, x i • b i - b.repr z e • 1
  have hy (k : ι) : 0 ≤ b.repr y k := by
    have h := b.repr_sub_sum_smul_nonneg hz₀ (insert e J.toFinset) k
    rw [Finset.sum_insert (by simpa using heJ), he, add_comm, ← sub_sub,
      ← Finset.sum_set_coe (f := fun i ↦ b.repr z i • b i)] at h
    simpa only [y, hx] using h
  -- In the coordinates in `J`, the unit part of `z` contributes `b.repr z e` to `t • z`.
  have key (k : J) : (b.indexSumMatrix J *ᵥ x) k + b.repr z e ≤ t * x k := by
    have h : t • z = ∑ k : J, (b.indexSumMatrix J *ᵥ x) k • b k + b.indexSum J * y +
        b.repr z e • b.indexSum J := by
      rw [← hsz, ← b.indexSum_mul_sum_smul hmul]
      simp only [y, mul_sub, mul_smul_comm, mul_one]
      abel
    have h' := congrArg (fun w ↦ b.repr w k) h
    have hs : b.repr (b.indexSum J) k = 1 := by
      rw [indexSum_eq]
      exact b.repr_sum_smul_apply_of_injOn Subtype.val_injective.injOn (fun _ ↦ 1)
        (Finset.mem_univ k)
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul] at h'
    rw [b.repr_sum_smul_apply_of_injOn Subtype.val_injective.injOn _ (Finset.mem_univ k), hs,
      mul_one] at h'
    rw [hx]
    linarith [b.repr_mul_nonneg hb (b.repr_indexSum_nonneg (J := J)) hy k]
  have hx₀ (k : J) : 0 < x k := by
    have h₁ := key k
    have h₂ : 0 ≤ (b.indexSumMatrix J *ᵥ x) k :=
      Matrix.mulVec_nonneg (b.indexSumMatrix_nonneg hb) (fun i ↦ (hz₀ i).trans_eq (hx i).symm) k
    refine ((hz₀ k).trans_eq (hx k).symm).lt_of_ne fun h ↦ ?_
    rw [← h, mul_zero] at h₁
    linarith
  obtain ⟨k, hk⟩ := ht x hx₀
  linarith [key k]

end Real

section Semiring

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (b : Basis ι R A) {e : ι}
  {J : Set ι}

/-- **A finite multiplicatively closed set of basis vectors contains the unit.** Let `b` be a basis
of a semiring over a commutative semiring `R`, with `b e = 1`, and let `φ : R →+* ℝ` be an injective
homomorphism for which the images of the structure constants are nonnegative. Let `J` be a nonempty
finite set of indices. Suppose that every basis vector occurring in a product `b i * b j` with
`i, j ∈ J` has its index in `J`, and that for each `i ∈ J` the unit occurs in `b i * b j` for some
`j`. Then `e ∈ J`. -/
theorem mem_of_finite_of_mul_mem_of_injective {φ : R →+* ℝ} (hφ : Function.Injective φ)
    (he : b e = 1) (hb : ∀ i j k, 0 ≤ φ (b.repr (b i * b j) k)) (hJ : J.Finite) (hJ₀ : J.Nonempty)
    (hmul : ∀ i ∈ J, ∀ j ∈ J, ∀ k, b.repr (b i * b j) k ≠ 0 → k ∈ J)
    (hinv : ∀ i ∈ J, ∃ j, b.repr (b i * b j) e ≠ 0) : e ∈ J := by
  let := φ.toAlgebra
  let : Ring (ℝ ⊗[R] A) := Algebra.semiringToRing ℝ
  -- The structure constants over `ℝ` are the images under `φ` of those over `R`; here
  -- `algebraMap R ℝ` unfolds to `φ`.
  have h (i j k : ι) : (b.baseChange ℝ).repr (b.baseChange ℝ i * b.baseChange ℝ j) k =
      φ (b.repr (b i * b j) k) := b.baseChange_repr_mul ℝ i j k
  refine (b.baseChange ℝ).mem_of_finite_of_mul_mem_real ?_ (fun i j k ↦ ?_) hJ hJ₀
    (fun i hi j hj k hk ↦ hmul i hi j hj k fun h₀ ↦ hk ?_) fun i hi ↦ ?_
  · rw [baseChange_apply, he, Algebra.TensorProduct.one_def]
  · rw [h]
    exact hb i j k
  · rw [h, h₀, map_zero]
  · obtain ⟨j, hj⟩ := hinv i hi
    exact ⟨j, by rwa [h, map_ne_zero_iff φ hφ]⟩

end Semiring

/-- **A finite multiplicatively closed set of basis vectors contains the unit, over `ℤ`.** Let `b`
be a basis over `ℤ` of a ring, with `b e = 1` and nonnegative structure constants, and let `J` be a
nonempty finite set of indices. Suppose that every basis vector occurring in a product `b i * b j`
with `i, j ∈ J` has its index in `J`, and that for each `i ∈ J` the unit occurs in `b i * b j` for
some `j`. Then `e ∈ J`. -/
theorem mem_of_finite_of_mul_mem {A : Type*} [Ring A] (b : Basis ι ℤ A) {e : ι} (he : b e = 1)
    (hb : ∀ i j k, 0 ≤ b.repr (b i * b j) k) {J : Set ι} (hJ : J.Finite) (hJ₀ : J.Nonempty)
    (hmul : ∀ i ∈ J, ∀ j ∈ J, ∀ k, b.repr (b i * b j) k ≠ 0 → k ∈ J)
    (hinv : ∀ i ∈ J, ∃ j, b.repr (b i * b j) e ≠ 0) : e ∈ J :=
  b.mem_of_finite_of_mul_mem_of_injective (φ := Int.castRingHom ℝ)
    (RingHom.injective_int _) he (fun i j k ↦ by simpa using hb i j k) hJ hJ₀ hmul hinv

end Module.Basis
