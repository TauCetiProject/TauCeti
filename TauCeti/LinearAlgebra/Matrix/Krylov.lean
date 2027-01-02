/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.PowerBasis
import TauCeti.Algebra.Polynomial.Degree.OneSubXMul
import TauCeti.Algebra.Polynomial.DivX
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Krylov spaces of a matrix

For a square matrix `A` and a vector `r`, the Krylov space
`Matrix.krylov A r k = span {r, A r, …, A ^ (k - 1) r}` is the space in which the `k`-th iterate
of a Krylov method (conjugate gradients, minimal residuals, Lanczos) is sought. Its elements are
the vectors `p(A) r` for polynomials `p` of degree less than `k` (`Matrix.mem_krylov_iff`), which
is how polynomial bounds on the spectrum turn into error bounds for these methods.

The Krylov spaces increase with `k` and stop growing as soon as they fail to grow once: if
`K_(m+1)(A, r) = K_m(A, r)`, then `K_k(A, r) = K_m(A, r)` for every `k ≥ m`, and this space is
invariant under `A` (`Matrix.krylov_eq_of_krylov_succ_eq`,
`Matrix.mulVec_mem_krylov_of_krylov_succ_eq`). Over a field, writing `g` for the
*grade* of `r`, the dimension of `K_n(A, r)` where `n` is the size of `A`, it follows that
`K_k(A, r)` has dimension `min k g` (`Matrix.finrank_krylov`): the vectors `A ^ i r` with `i < k`
are linearly independent exactly when `k ≤ g`. For invertible `A` the solution `A⁻¹ r` of
`A x = r` lies in `K_g(A, r)` (`Matrix.inv_mulVec_mem_krylov`), the reason why a Krylov method
that is exact on its search space terminates after at most `g` steps.

## Main definitions

* `Matrix.krylov A r k`: the Krylov space `K_k(A, r)`.
* `Matrix.krylovMatrix A x`: the matrix with columns `x, A x, …, A ^ (n - 1) x`.
* `Matrix.aevalMulVecLin R A r`: the linear map `p ↦ p(A) r` on the polynomials over `R`.

## Main results

* `Matrix.span_range_col_krylovMatrix`: the columns of the Krylov matrix span the Krylov space.
* `Matrix.mul_krylovMatrix`: if `P A = B P`, then `P K(A, x) = K(B, P x)`.
* `Matrix.finrank_krylov_eq_iff_isUnit_krylovMatrix`: over a field, `K_n(A, x)` has dimension
  `n` exactly when the Krylov matrix is invertible.

* `Matrix.mem_krylov_iff`: `K_k(A, r)` consists of the vectors `p(A) r` with `deg p < k`.
* `Matrix.inv_mulVec_add_aeval_mulVec_sub_mem_krylov`: for invertible `A` and `p(0) = 1`,
  `deg p ≤ k`, the vector with error `p(A) (x₀ - A⁻¹ b)` lies in `x₀ + K_k(A, b - A x₀)`.
* `Matrix.exists_sub_mulVec_eq_aeval_mulVec`: the residual `b - A x` of a point `x` of
  `x₀ + K_k(A, b - A x₀)` is `p(A) (b - A x₀)` with `deg p ≤ k` and `p(0) = 1`.
* `Matrix.exists_sub_inv_mulVec_eq_aeval_mulVec`: for invertible `A`, the error `x - A⁻¹ b` of a
  point `x` of `x₀ + K_k(A, b - A x₀)` is `p(A) (x₀ - A⁻¹ b)` with `deg p ≤ k` and `p(0) = 1`.
* `Matrix.map_mulVecLin_krylov`: if `T A = B T`, then `T` maps `K_k(A, r)` onto `K_k(B, T r)`.
* `Matrix.krylov_eq_of_krylov_succ_eq`: once two consecutive Krylov spaces agree, all later
  ones agree with them.
* `Matrix.finrank_krylov`: `dim K_k(A, r) = min k g`, where `g = dim K_n(A, r)` is the grade.
* `Matrix.linearIndependent_pow_mulVec_iff`: `r, A r, …, A ^ (k - 1) r` are linearly independent
  if and only if `k ≤ g`.
* `Matrix.eq_zero_of_aeval_mulVec_eq_zero`: for `k ≤ g`, no nonzero polynomial of degree less
  than `k` annihilates `r`.
* `Matrix.inv_mulVec_mem_krylov`: for invertible `A`, `A⁻¹ r ∈ K_k(A, r)` once `g ≤ k`.
* `Matrix.sub_mem_krylov_of_forall_sub_mem_span`: an iteration for `A x = b` that moves only along
  the residuals it has seen has its `k`-th iterate in `x₀ + K_k(A, b - A x₀)`.
* `Matrix.finrank_krylov_le_natDegree_minpoly`: `g` is at most the degree of the minimal
  polynomial of `A`.

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §6.2,
  Propositions 6.1 to 6.3. Saad defines the grade of `r` as the degree of the minimal polynomial
  of `r` with respect to `A`, which equals the dimension of `K_n(A, r)` used here.
-/

public section

open Module Polynomial Submodule

namespace Matrix

variable {ι R K : Type*} [Fintype ι] [DecidableEq ι]

section AevalMulVec

variable {S : Type*} [CommSemiring R] [Semiring S] [Algebra R S]

/-- A constant factor of a polynomial comes out of `p ↦ p(A) r` as a scalar. -/
theorem aeval_C_mul_mulVec (A : Matrix ι ι S) (r : ι → S) (c : R) (p : R[X]) :
    aeval A (C c * p) *ᵥ r = c • (aeval A p *ᵥ r) := by
  rw [← smul_eq_C_mul, map_smul, smul_mulVec]

variable (R) in
/-- The linear map `p ↦ p(A) r` from the polynomials over `R` to the vectors, for a square matrix
`A` and a vector `r` over an `R`-algebra. It maps `X ^ i` to the Krylov vector `A ^ i r`. -/
noncomputable def aevalMulVecLin (A : Matrix ι ι S) (r : ι → S) : R[X] →ₗ[R] ι → S where
  toFun p := aeval A p *ᵥ r
  map_add' p q := by rw [map_add, add_mulVec]
  map_smul' c p := by rw [map_smul, smul_mulVec, RingHom.id_apply]

/-- The defining formula of `Matrix.aevalMulVecLin`. -/
@[simp]
theorem aevalMulVecLin_apply (A : Matrix ι ι S) (r : ι → S) (p : R[X]) :
    aevalMulVecLin R A r p = aeval A p *ᵥ r :=
  (rfl)

end AevalMulVec

section CommRing

variable [CommRing R] (A : Matrix ι ι R) (r : ι → R)

/-- The Krylov space `K_k(A, r) = span {r, A r, …, A ^ (k - 1) r}` of a square matrix `A` at a
vector `r`. In particular `K_0(A, r) = 0`. -/
def krylov (k : ℕ) : Submodule R (ι → R) :=
  span R (Set.range fun i : Fin k ↦ (A ^ (i : ℕ)) *ᵥ r)

/-- Unfolding lemma for `Matrix.krylov`. -/
theorem krylov_def (k : ℕ) :
    krylov A r k = span R (Set.range fun i : Fin k ↦ (A ^ (i : ℕ)) *ᵥ r) := (rfl)

end CommRing

section KrylovMatrix

variable {n : ℕ}

/-- The Krylov matrix `[x, A x, …, A ^ (n - 1) x]` of a square matrix `A` of order `n` and a
vector `x`. -/
def krylovMatrix [Semiring R] (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i (j : Fin n) ↦ (A ^ (j : ℕ) *ᵥ x) i

/-- The defining formula of `Matrix.krylovMatrix`. -/
theorem krylovMatrix_def [Semiring R] (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    krylovMatrix A x = Matrix.of fun i (j : Fin n) ↦ (A ^ (j : ℕ) *ᵥ x) i :=
  (rfl)

/-- The entry `(i, j)` of the Krylov matrix is the `i`-th coordinate of `A ^ j x`. -/
@[simp]
theorem krylovMatrix_apply [Semiring R] (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R)
    (i j : Fin n) : krylovMatrix A x i j = (A ^ (j : ℕ) *ᵥ x) i :=
  (rfl)

/-- The `j`-th column of the Krylov matrix is `A ^ j x`. -/
@[simp]
theorem col_krylovMatrix [Semiring R] (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) (j : Fin n) :
    (krylovMatrix A x).col j = A ^ (j : ℕ) *ᵥ x :=
  funext fun i ↦ krylovMatrix_apply A x i j

/-- The columns of the Krylov matrix of order `n` span the Krylov space `K_n(A, x)`. -/
theorem span_range_col_krylovMatrix [CommRing R] (A : Matrix (Fin n) (Fin n) R) (x : Fin n → R) :
    Submodule.span R (Set.range (krylovMatrix A x).col) = krylov A x n := by
  rw [krylov_def, funext (col_krylovMatrix A x)]

/-- If `P` intertwines `A` and `B`, that is `P A = B P`, then it maps the Krylov matrix of `A` at
`x` to that of `B` at `P x`. -/
theorem mul_krylovMatrix [Semiring R] {A B P : Matrix (Fin n) (Fin n) R} (h : P * A = B * P)
    (x : Fin n → R) : P * krylovMatrix A x = krylovMatrix B (P *ᵥ x) := by
  ext i j
  have hpow : P * A ^ (j : ℕ) = B ^ (j : ℕ) * P := SemiconjBy.pow_right h j
  rw [← col_apply (P * krylovMatrix A x) j i, col_mul_eq_mulVec_col, col_krylovMatrix]
  rw [krylovMatrix_apply,
    mulVec_mulVec, hpow, mulVec_mulVec]

/-- Scaling the starting vector scales the Krylov matrix: `K(A, c x) = c K(A, x)`. -/
@[simp]
theorem krylovMatrix_smul {S : Type*} [Semiring R] [DistribSMul S R] [SMulCommClass S R R]
    (A : Matrix (Fin n) (Fin n) R) (c : S) (x : Fin n → R) :
    krylovMatrix A (c • x) = c • krylovMatrix A x := by
  ext i j
  simp [mulVec_smul]

end KrylovMatrix

section CommRing

variable [CommRing R] {A : Matrix ι ι R} {r : ι → R}

/-- `A ^ i r` lies in `K_k(A, r)` for `i < k`. -/
theorem pow_mulVec_mem_krylov {i k : ℕ} (hi : i < k) : (A ^ i) *ᵥ r ∈ krylov A r k :=
  subset_span ⟨⟨i, hi⟩, rfl⟩

/-- `r` lies in `K_k(A, r)` for `0 < k`. -/
theorem self_mem_krylov {k : ℕ} (hk : 0 < k) : r ∈ krylov A r k := by
  simpa using pow_mulVec_mem_krylov (A := A) (r := r) hk

/-- `K_k(A, r)` lies in a submodule exactly when `A ^ i r` does for every `i < k`. -/
theorem krylov_le_iff {k : ℕ} {p : Submodule R (ι → R)} :
    krylov A r k ≤ p ↔ ∀ i < k, (A ^ i) *ᵥ r ∈ p := by
  rw [krylov_def, span_le, Set.range_subset_iff]
  exact ⟨fun h i hi ↦ h ⟨i, hi⟩, fun h i ↦ h i i.isLt⟩

variable (A r)

/-- The Krylov space of index `0` is zero. -/
@[simp]
theorem krylov_zero : krylov A r 0 = ⊥ :=
  eq_bot_iff.2 <| krylov_le_iff.2 fun _ hi ↦ absurd hi (Nat.not_lt_zero _)

/-- Every Krylov space of the zero vector is zero. -/
@[simp]
theorem krylov_zero_vector (k : ℕ) : krylov A (0 : ι → R) k = ⊥ :=
  eq_bot_iff.2 <| krylov_le_iff.2 fun _ _ ↦ by simp

/-- `K_(k+1)(A, r)` is spanned by `K_k(A, r)` and `A ^ k r`. -/
theorem krylov_succ (k : ℕ) : krylov A r (k + 1) = krylov A r k ⊔ R ∙ (A ^ k) *ᵥ r := by
  refine le_antisymm (krylov_le_iff.2 fun i hi ↦ ?_) (sup_le (krylov_le_iff.2 fun i hi ↦
    pow_mulVec_mem_krylov (by omega)) ((span_singleton_le_iff_mem _ _).2
      (pow_mulVec_mem_krylov (Nat.lt_succ_self k))))
  rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with hi | rfl
  · exact mem_sup_left (pow_mulVec_mem_krylov hi)
  · exact mem_sup_right (mem_span_singleton_self _)

/-- `K_1(A, r)` is the line through `r`. -/
@[simp]
theorem krylov_one : krylov A r 1 = R ∙ r := by
  simp [krylov_succ]

/-- The Krylov spaces increase with the index. -/
theorem krylov_mono : Monotone (krylov A r) := fun _ _ hkl ↦
  krylov_le_iff.2 fun _ hi ↦ pow_mulVec_mem_krylov (hi.trans_le hkl)

variable {A r}

/-- The Krylov space `K_k(A, r)` consists of the vectors `p(A) r` for the polynomials `p` of
degree less than `k`. -/
theorem mem_krylov_iff {k : ℕ} {v : ι → R} :
    v ∈ krylov A r k ↔ ∃ p : R[X], p.degree < k ∧ aeval A p *ᵥ r = v := by
  have h : krylov A r k = (span R (Set.range fun i : Fin k ↦ A ^ (i : ℕ))).map
      (LinearMap.applyₗ r ∘ₗ (toLin' : Matrix ι ι R ≃ₗ[R] _).toLinearMap) := by
    rw [map_span, ← Set.range_comp, krylov_def]
    refine congrArg (fun f ↦ span R (Set.range f)) (funext fun i ↦ ?_)
    simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearMap.applyₗ_apply_apply, toLin'_apply', mulVecLin_apply]
  rw [h, mem_map]
  constructor
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨p, hp, rfl⟩ := PowerBasis.mem_span_pow'.1 hM
    exact ⟨p, hp, by simp⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨aeval A p, PowerBasis.mem_span_pow'.2 ⟨p, hp, rfl⟩, by simp⟩

/-- `p(A) r` lies in `K_k(A, r)` when `p` has degree less than `k`. -/
theorem aeval_mulVec_mem_krylov {k : ℕ} {p : R[X]} (hp : p.degree < k) :
    aeval A p *ᵥ r ∈ krylov A r k :=
  mem_krylov_iff.2 ⟨p, hp, rfl⟩

variable (A) in
/-- Let `A` be invertible and let `p` have degree at most `k` and `p(0) = 1`. The approximation to
the solution `A⁻¹ b` of `A x = b` with error `p(A) (x₀ - A⁻¹ b)` lies in the affine Krylov space
`x₀ + K_k(A, b - A x₀)`. -/
theorem inv_mulVec_add_aeval_mulVec_sub_mem_krylov (hA : IsUnit A) (b x₀ : ι → R) {k : ℕ}
    {p : R[X]} (hp : p.natDegree ≤ k) (hp0 : p.eval 0 = 1) :
    A⁻¹ *ᵥ b + aeval A p *ᵥ (x₀ - A⁻¹ *ᵥ b) - x₀ ∈ krylov A (b - A *ᵥ x₀) k := by
  have hmem : aeval A (-divX p) *ᵥ (b - A *ᵥ x₀) ∈ krylov A (b - A *ᵥ x₀) k :=
    aeval_mulVec_mem_krylov (by rw [degree_neg]; exact degree_divX_lt_of_natDegree_le hp)
  convert hmem using 1
  conv_lhs => rw [← one_sub_neg_divX_mul_X hp0]
  simp only [map_sub, map_mul, aeval_X, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec,
    mulVec_sub_nonsing_inv_mulVec hA _ b, mulVec_neg]
  abel

/-- **Polynomial form of the residual of a Krylov method.** The residual `b - A x` of a point `x` of
the affine Krylov space `x₀ + K_k(A, r₀)`, `r₀ = b - A x₀`, is `p(A) r₀` for a polynomial `p` of
degree at most `k` with `p(0) = 1`. -/
theorem exists_sub_mulVec_eq_aeval_mulVec {b x₀ x : ι → R} {k : ℕ}
    (hx : x - x₀ ∈ krylov A (b - A *ᵥ x₀) k) :
    ∃ p : R[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      b - A *ᵥ x = aeval A p *ᵥ (b - A *ᵥ x₀) := by
  obtain ⟨q, hq, hqx⟩ := mem_krylov_iff.1 hx
  refine ⟨1 - X * q, natDegree_one_sub_X_mul_le_iff.2 hq, by simp, ?_⟩
  rw [map_sub, map_one, map_mul, aeval_X, sub_mulVec, one_mulVec, ← mulVec_mulVec, hqx,
    mulVec_sub, sub_sub_sub_cancel_right]

/-- **Polynomial form of the error of a Krylov method.** For invertible `A`, the error of a point
`x` of the affine Krylov space `x₀ + K_k(A, b - A x₀)` is `p(A) e₀`, where `e₀ = x₀ - A⁻¹ b`, for a
polynomial `p` of degree at most `k` with `p(0) = 1`. -/
theorem exists_sub_inv_mulVec_eq_aeval_mulVec (hA : IsUnit A) {b x₀ x : ι → R} {k : ℕ}
    (hx : x - x₀ ∈ krylov A (b - A *ᵥ x₀) k) :
    ∃ p : R[X], p.natDegree ≤ k ∧ p.eval 0 = 1 ∧
      x - A⁻¹ *ᵥ b = aeval A p *ᵥ (x₀ - A⁻¹ *ᵥ b) := by
  obtain ⟨p, hp, hp0, hpx⟩ := exists_sub_mulVec_eq_aeval_mulVec hx
  refine ⟨p, hp, hp0, mulVec_injective_of_isUnit hA ?_⟩
  -- `A` maps the errors to the negatives of the residuals and commutes with `p(A)`.
  have hcomm : Commute A (aeval A p) := by simpa using (commute_X p).map (aeval A)
  rw [mulVec_mulVec, hcomm.eq, ← mulVec_mulVec, mulVec_sub_nonsing_inv_mulVec hA,
    mulVec_sub_nonsing_inv_mulVec hA, mulVec_neg, hpx]

/-- Multiplication by `A` maps `K_k(A, r)` into `K_(k+1)(A, r)`. -/
theorem mulVec_mem_krylov_succ {k : ℕ} {v : ι → R} (hv : v ∈ krylov A r k) :
    A *ᵥ v ∈ krylov A r (k + 1) := by
  have h : krylov A r k ≤ (krylov A r (k + 1)).comap A.mulVecLin :=
    krylov_le_iff.2 fun i hi ↦ by
      simpa [mulVec_mulVec, ← pow_succ'] using
        pow_mulVec_mem_krylov (A := A) (r := r) (Nat.succ_lt_succ hi)
  exact h hv

/-- The residual `b − A x` of a point `x` of `x₀ + K_k(A, b − A x₀)` lies in
`K_(k+1)(A, b − A x₀)`. -/
theorem sub_mulVec_mem_krylov_succ {b x₀ x : ι → R} {k : ℕ}
    (hx : x - x₀ ∈ krylov A (b - A *ᵥ x₀) k) :
    b - A *ᵥ x ∈ krylov A (b - A *ᵥ x₀) (k + 1) := by
  have h : b - A *ᵥ x = (b - A *ᵥ x₀) - A *ᵥ (x - x₀) := by rw [mulVec_sub]; abel
  rw [h]
  exact sub_mem (self_mem_krylov k.succ_pos) (mulVec_mem_krylov_succ hx)

/-- **Methods that move along residuals are Krylov methods.** If each `x k` lies in `x 0` plus the
span of the earlier residuals `b − A x i`, `i < k`, then `x k` lies in the affine Krylov space
`x 0 + K_k(A, b − A x 0)`. -/
theorem sub_mem_krylov_of_forall_sub_mem_span {b : ι → R} {x : ℕ → ι → R}
    (hx : ∀ k, x k - x 0 ∈ span R ((fun i ↦ b - A *ᵥ x i) '' Set.Iio k)) (k : ℕ) :
    x k - x 0 ∈ krylov A (b - A *ᵥ x 0) k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    refine span_le.2 ?_ (hx k)
    rintro _ ⟨i, hi, rfl⟩
    exact krylov_mono _ _ (Nat.succ_le_of_lt hi) (sub_mulVec_mem_krylov_succ (ih i hi))

/-- If `T` intertwines `A` and `B`, `T A = B T`, then it maps `K_k(A, r)` onto `K_k(B, T r)`. -/
theorem map_mulVecLin_krylov {κ : Type*} [Fintype κ] [DecidableEq κ] {B : Matrix κ κ R}
    {T : Matrix κ ι R} (h : T * A = B * T) (r : ι → R) (k : ℕ) :
    (krylov A r k).map T.mulVecLin = krylov B (T *ᵥ r) k := by
  have hpow (i : ℕ) : T * A ^ i = B ^ i * T := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, pow_succ,
        Matrix.mul_assoc]
  rw [krylov_def, krylov_def, map_span, ← Set.range_comp]
  refine congrArg (fun f ↦ span R (Set.range f)) (funext fun i ↦ ?_)
  simp only [Function.comp_apply, mulVecLin_apply, mulVec_mulVec, hpow]

/-- Two consecutive Krylov spaces agree exactly when the next power `A ^ m r` already lies in
`K_m(A, r)`. -/
theorem krylov_succ_eq_iff {m : ℕ} :
    krylov A r (m + 1) = krylov A r m ↔ (A ^ m) *ᵥ r ∈ krylov A r m := by
  rw [krylov_succ, sup_eq_left, span_singleton_le_iff_mem]

/-- If `K_(m+1)(A, r) = K_m(A, r)`, then `K_m(A, r)` is invariant under `A`. -/
theorem mulVec_mem_krylov_of_krylov_succ_eq {m : ℕ} (h : krylov A r (m + 1) = krylov A r m)
    {v : ι → R} (hv : v ∈ krylov A r m) : A *ᵥ v ∈ krylov A r m :=
  h ▸ mulVec_mem_krylov_succ hv

/-- If `K_(m+1)(A, r) = K_m(A, r)`, then `K_k(A, r) = K_m(A, r)` for every `k ≥ m`. -/
theorem krylov_eq_of_krylov_succ_eq {m : ℕ} (h : krylov A r (m + 1) = krylov A r m) {k : ℕ}
    (hk : m ≤ k) : krylov A r k = krylov A r m := by
  have hpow (i : ℕ) : (A ^ i) *ᵥ r ∈ krylov A r m := by
    induction i with
    | zero => simpa [← h] using self_mem_krylov (A := A) (r := r) (Nat.succ_pos m)
    | succ i ih =>
      rw [pow_succ', ← mulVec_mulVec]
      exact mulVec_mem_krylov_of_krylov_succ_eq h ih
  exact le_antisymm (krylov_le_iff.2 fun i _ ↦ hpow i) (krylov_mono A r hk)

end CommRing

section Field

variable [Field K] (A : Matrix ι ι K) (r : ι → K)

/-- `K_k(A, r)`, spanned by `k` vectors, has dimension at most `k`. -/
theorem finrank_krylov_le (k : ℕ) : finrank K (krylov A r k) ≤ k := by
  have h := finrank_range_le_card (R := K) fun i : Fin k ↦ (A ^ (i : ℕ)) *ᵥ r
  rwa [Fintype.card_fin] at h

/-- Each step adds at most one dimension to the Krylov spaces. -/
theorem finrank_krylov_succ_le (k : ℕ) :
    finrank K (krylov A r (k + 1)) ≤ finrank K (krylov A r k) + 1 := by
  rw [krylov_succ]
  refine (finrank_add_le_finrank_add_finrank _ _).trans (Nat.add_le_add_left ?_ _)
  simpa using finrank_span_le_card (R := K) ({(A ^ k) *ᵥ r} : Set (ι → K))

variable {A r}

/-- If `K_k(A, r)` has dimension less than `k`, the Krylov spaces have stopped growing at `k`. -/
private theorem krylov_eq_of_finrank_lt {k : ℕ} (h : finrank K (krylov A r k) < k) {j : ℕ}
    (hj : k ≤ j) : krylov A r j = krylov A r k := by
  induction k generalizing j with
  | zero => exact absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    have hsucc : krylov A r (k + 1) = krylov A r k := by
      by_cases hrank : finrank K (krylov A r k) = finrank K (krylov A r (k + 1))
      · exact (eq_of_le_of_finrank_eq (krylov_mono A r k.le_succ) hrank).symm
      · have hle := finrank_mono (krylov_mono A r k.le_succ : krylov A r k ≤ krylov A r (k + 1))
        have := finrank_krylov_succ_le A r k
        exact ih (by omega) k.le_succ
    rw [krylov_eq_of_krylov_succ_eq hsucc (by omega : k ≤ j), hsucc]

/-- Beyond the size of the matrix the Krylov spaces no longer grow. -/
private theorem krylov_eq_krylov_card {k : ℕ} (hk : Fintype.card ι ≤ k) :
    krylov A r k = krylov A r (Fintype.card ι) := by
  rcases (finrank_krylov_le A r (Fintype.card ι)).lt_or_eq with h | h
  · exact krylov_eq_of_finrank_lt h hk
  · have htop : krylov A r (Fintype.card ι) = ⊤ :=
      eq_top_of_finrank_eq (h.trans (finrank_fintype_fun_eq_card K).symm)
    exact le_antisymm (htop ▸ le_top) (krylov_mono A r hk)

variable (A r)

/-- The dimension of the Krylov space `K_k(A, r)` is `min k g`, where `g`, the grade of `r`, is
the dimension of `K_n(A, r)` for `n` the size of `A`. -/
theorem finrank_krylov (k : ℕ) :
    finrank K (krylov A r k) = min k (finrank K (krylov A r (Fintype.card ι))) := by
  rcases (finrank_krylov_le A r k).lt_or_eq with h | h
  · rcases le_total k (Fintype.card ι) with hk | hk
    · rw [krylov_eq_of_finrank_lt h hk, min_eq_right h.le]
    · rw [krylov_eq_krylov_card hk, min_eq_right ((finrank_krylov_le A r _).trans hk)]
  · have hk : k ≤ Fintype.card ι := h ▸ (finrank_le _).trans (finrank_fintype_fun_eq_card K).le
    rw [h, min_eq_left (h ▸ finrank_mono (krylov_mono A r hk))]

/-- The vectors `r, A r, …, A ^ (k - 1) r` are linearly independent if and only if `k` is at
most the grade of `r`, the dimension of `K_n(A, r)` for `n` the size of `A`. -/
theorem linearIndependent_pow_mulVec_iff {k : ℕ} :
    LinearIndependent K (fun i : Fin k ↦ (A ^ (i : ℕ)) *ᵥ r) ↔
      k ≤ finrank K (krylov A r (Fintype.card ι)) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank, ← krylov_def,
    finrank_krylov, eq_comm, min_eq_left_iff]

/-- A diagonal matrix with distinct diagonal entries has full Krylov rank at a vector
whose coordinates are all nonzero. -/
theorem finrank_krylov_diagonal (lam v : ι → K)
    (hlam : Function.Injective lam) (hv : ∀ i, v i ≠ 0) :
    finrank K (krylov (diagonal lam) v (Fintype.card ι)) = Fintype.card ι := by
  let e := Fintype.equivFin ι
  let V : Matrix ι ι K := diagonal v * reindex e.symm e.symm (vandermonde (lam ∘ e.symm))
  have hdet : V.det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Matrix.det_reindex_self]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => hv i)
      (Matrix.det_vandermonde_ne_zero_iff.mpr (hlam.comp e.symm.injective))
  have hseq : (fun i : ι => (diagonal lam ^ (e i).val) *ᵥ v) = V.col := by
    funext i
    ext j
    simp [V, Matrix.diagonal_mul, Matrix.reindex_apply, Matrix.vandermonde_apply,
      Matrix.diagonal_pow, Matrix.mulVec_diagonal, mul_comm]
  have hli' : LinearIndependent K (fun i : ι => (diagonal lam ^ (e i).val) *ᵥ v) := by
    rw [hseq]
    exact Matrix.linearIndependent_cols_of_det_ne_zero hdet
  have hli : LinearIndependent K
      (fun i : Fin (Fintype.card ι) => (diagonal lam ^ i.val) *ᵥ v) := by
    convert hli'.comp e.symm e.symm.injective using 1
    funext i
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  have h := (Matrix.linearIndependent_pow_mulVec_iff (diagonal lam) v).mp hli
  exact le_antisymm (Matrix.finrank_krylov_le (diagonal lam) v (Fintype.card ι)) h

variable {A r} in
/-- If `k` is at most the grade of `r`, the only polynomial `p` of degree less than `k` with
`p(A) r = 0` is `p = 0`: the vectors `r, A r, …, A ^ (k - 1) r` are linearly independent. -/
theorem eq_zero_of_aeval_mulVec_eq_zero {k : ℕ}
    (hk : k ≤ finrank K (krylov A r (Fintype.card ι))) {p : K[X]} (hp : p.degree < k)
    (h : aeval A p *ᵥ r = 0) : p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp0
  · rfl
  have hsum : ∑ i : Fin k, p.coeff i • (A ^ (i : ℕ)) *ᵥ r = 0 := by
    rw [← h, aeval_eq_sum_range' ((natDegree_lt_iff_degree_lt hp0).2 hp), sum_mulVec,
      ← Fin.sum_univ_eq_sum_range (fun i ↦ (p.coeff i • A ^ i) *ᵥ r)]
    simp_rw [smul_mulVec]
  ext i
  rw [coeff_zero]
  by_cases hi : i < k
  · exact Fintype.linearIndependent_iff.1 ((linearIndependent_pow_mulVec_iff A r).2 hk) _ hsum
      ⟨i, hi⟩
  · exact coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast not_lt.1 hi))

/-- The grade of `r`, the dimension of `K_n(A, r)` for `n` the size of `A`, is at most the
degree of the minimal polynomial of `A`. -/
theorem finrank_krylov_le_natDegree_minpoly :
    finrank K (krylov A r (Fintype.card ι)) ≤ (minpoly K A).natDegree := by
  set d := (minpoly K A).natDegree
  have hmonic : Monic (minpoly K A) := minpoly.monic (Algebra.IsIntegral.isIntegral A)
  have hdeg : degree (minpoly K A) = d := degree_eq_natDegree (Monic.ne_zero hmonic)
  have hlt : degree (minpoly K A - X ^ d) < d := hdeg ▸
    degree_sub_lt_left (by rw [degree_X_pow, hdeg]) (Monic.ne_zero hmonic)
      (by rw [Monic.leadingCoeff hmonic, leadingCoeff_X_pow])
  have hd : (A ^ d) *ᵥ r ∈ krylov A r d := by
    have h : A ^ d = -aeval A (minpoly K A - X ^ d) := by simp
    rw [h, neg_mulVec]
    exact neg_mem (aeval_mulVec_mem_krylov hlt)
  calc finrank K (krylov A r (Fintype.card ι))
      _ ≤ finrank K (krylov A r (max (Fintype.card ι) d)) :=
        finrank_mono (krylov_mono A r (le_max_left _ _))
      _ = finrank K (krylov A r d) := by
        rw [krylov_eq_of_krylov_succ_eq (krylov_succ_eq_iff.2 hd) (le_max_right _ _)]
      _ ≤ d := finrank_krylov_le A r d

variable {A r}

/-- From the grade `g` of `r` on, the Krylov spaces are all equal to `K_g(A, r)`. -/
theorem krylov_eq_of_finrank_le {k : ℕ} (hk : finrank K (krylov A r (Fintype.card ι)) ≤ k) :
    krylov A r k = krylov A r (finrank K (krylov A r (Fintype.card ι))) :=
  (eq_of_le_of_finrank_eq (krylov_mono A r hk) <| by
    have := finrank_krylov A r k
    have := finrank_krylov A r (finrank K (krylov A r (Fintype.card ι)))
    omega).symm

/-- From the grade `g` of `r` on, the Krylov spaces stop growing. -/
theorem krylov_succ_eq_of_finrank_le {k : ℕ}
    (hk : finrank K (krylov A r (Fintype.card ι)) ≤ k) : krylov A r (k + 1) = krylov A r k :=
  (krylov_eq_of_finrank_le (hk.trans k.le_succ)).trans (krylov_eq_of_finrank_le hk).symm

/-- Two consecutive Krylov spaces agree exactly when `k` is at least the grade `g` of `r`. -/
theorem krylov_succ_eq_iff_finrank_le {k : ℕ} :
    krylov A r (k + 1) = krylov A r k ↔ finrank K (krylov A r (Fintype.card ι)) ≤ k := by
  refine ⟨fun h ↦ ?_, krylov_succ_eq_of_finrank_le⟩
  have h1 := finrank_krylov A r (k + 1)
  have h2 := finrank_krylov A r k
  rw [h] at h1
  omega

/-- From the grade `g` of `r` on, the Krylov space `K_k(A, r)` is invariant under `A`. -/
theorem mulVec_mem_krylov_of_finrank_le {k : ℕ}
    (hk : finrank K (krylov A r (Fintype.card ι)) ≤ k) {v : ι → K} (hv : v ∈ krylov A r k) :
    A *ᵥ v ∈ krylov A r k :=
  mulVec_mem_krylov_of_krylov_succ_eq (krylov_succ_eq_of_finrank_le hk) hv

/-- For invertible `A`, the solution `A⁻¹ r` of `A x = r` lies in the Krylov space `K_k(A, r)`
as soon as `k` reaches the grade of `r`. -/
theorem inv_mulVec_mem_krylov (hA : IsUnit A) {k : ℕ}
    (hk : finrank K (krylov A r (Fintype.card ι)) ≤ k) : A⁻¹ *ᵥ r ∈ krylov A r k := by
  let f : krylov A r k →ₗ[K] krylov A r k :=
    A.mulVecLin.restrict fun _ hv ↦ mulVec_mem_krylov_of_finrank_le hk hv
  have hf : Function.Injective f := fun v w hvw ↦
    Subtype.ext (mulVec_injective_iff_isUnit.2 hA (congrArg Subtype.val hvw))
  have hr : r ∈ krylov A r k :=
    krylov_succ_eq_of_finrank_le hk ▸ self_mem_krylov (Nat.succ_pos k)
  obtain ⟨w, hw⟩ := LinearMap.injective_iff_surjective.1 hf ⟨r, hr⟩
  have hAw : A *ᵥ (w : ι → K) = r := congrArg Subtype.val hw
  have hw' : A⁻¹ *ᵥ (A *ᵥ (w : ι → K)) = w := by
    rw [mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det A).1 hA), one_mulVec]
  rw [hAw] at hw'
  exact hw' ▸ w.property

/-- The Krylov space `K_n(A, x)` of a matrix of order `n` is the whole space exactly when the
Krylov matrix `[x, A x, …, A ^ (n - 1) x]` is invertible. -/
theorem finrank_krylov_eq_iff_isUnit_krylovMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (x : Fin n → K) : finrank K (krylov A x n) = n ↔ IsUnit (krylovMatrix A x) := by
  rw [← linearIndependent_col_iff_isUnit, funext (col_krylovMatrix A x),
    linearIndependent_pow_mulVec_iff, Fintype.card_fin]
  exact ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (finrank_krylov_le A x n) h⟩

end Field

end Matrix
