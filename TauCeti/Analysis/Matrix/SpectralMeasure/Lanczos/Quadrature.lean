/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Arnoldi
import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic

/-!
# Exactness of the Lanczos moment rule

For a Hermitian matrix and a starting vector `b`, the first diagonal entry of a
polynomial in the order-`k` Lanczos matrix, scaled by `bᴴ b`, recovers the corresponding
moment through degree `2k - 1`. No full-rank assumption is needed.

We split each power across the two sides of the inner product. At degree `2k` the
error is the squared length lost by projecting `A ^ k *ᵥ b` onto the Krylov space.
Once the space stabilizes, the rule is exact in every degree.

## References

* G. Meurant and Z. Strakoš, *The Lanczos and conjugate gradient algorithms in finite
  precision arithmetic*, Acta Numerica 15 (2006), Theorem 2.1.
-/

public section

open Polynomial
open scoped ComplexOrder

namespace Matrix

variable {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {b : ι → 𝕜} {k m : ℕ}

/-- Arnoldi compression reproduces the coordinates of `A ^ m *ᵥ b` if all earlier
powers applied to `b` belong to the trial space. This includes `m = k`. -/
theorem pow_lanczosMatrix_mulVec_conjTranspose_arnoldiBasis
    (h : krylov A b m ≤ krylov A b k) :
    lanczosMatrix A b k ^ m *ᵥ ((arnoldiBasis A b k)ᴴ *ᵥ b) =
      (arnoldiBasis A b k)ᴴ *ᵥ (A ^ m *ᵥ b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hv : A ^ m *ᵥ b ∈ krylov A b k := h (pow_mulVec_mem_krylov (Nat.lt_succ_self _))
    rw [pow_succ', ← mulVec_mulVec, ih ((krylov_mono A b (Nat.le_succ m)).trans h),
      lanczosMatrix_eq, ← mulVec_mulVec, arnoldiBasis_mulVec_conjTranspose_mulVec hv,
      ← mulVec_mulVec, pow_succ', ← mulVec_mulVec]

/-- On the starting vector only the first diagonal entry of a matrix acting in
Arnoldi coordinates contributes to the quadratic form. -/
theorem star_dotProduct_mulVec_conjTranspose_arnoldiBasis (A : Matrix ι ι 𝕜) (b : ι → 𝕜)
    (hk : 0 < k) (M : Matrix (Fin k) (Fin k) 𝕜) :
    let u := (arnoldiBasis A b k)ᴴ *ᵥ b
    star u ⬝ᵥ M *ᵥ u = (star b ⬝ᵥ b) * M ⟨0, hk⟩ ⟨0, hk⟩ := by
  let u := (arnoldiBasis A b k)ᴴ *ᵥ b
  let z : Fin k := ⟨0, hk⟩
  have hu (i : Fin k) (hi : i ≠ z) : u i = 0 := by
    have h : 0 < i.val := Nat.pos_of_ne_zero (Fin.val_injective.ne hi)
    simpa only [u, mulVec, dotProduct, conjTranspose_apply, arnoldiBasis_apply, Pi.star_apply]
      using star_lanczosVec_dotProduct_of_mem_krylov (self_mem_krylov (A := A) (r := b) h)
  have hd (y : Fin k → 𝕜) : star u ⬝ᵥ y = star (u z) * y z := by
    rw [dotProduct, Finset.sum_eq_single z]
    · rfl
    · intro i _ hi
      rw [Pi.star_apply, hu i hi, star_zero, zero_mul]
    · simp
  have hb : star (u z) * u z = star b ⬝ᵥ b := by
    rw [← hd u]
    dsimp only [u]
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec,
      arnoldiBasis_mulVec_conjTranspose_mulVec (self_mem_krylov hk)]
  have hm : (M *ᵥ u) z = M z z * u z := by
    rw [mulVec, dotProduct, Finset.sum_eq_single z]
    · intro i _ hi
      rw [hu i hi, mul_zero]
    · simp
  change star u ⬝ᵥ M *ᵥ u = (star b ⬝ᵥ b) * M z z
  rw [hd, hm, ← hb, mul_assoc, mul_comm (M z z)]

/-- Every linear combination of the Arnoldi vectors belongs to the Krylov space. -/
theorem arnoldiBasis_mulVec_mem_krylov (A : Matrix ι ι 𝕜) (b : ι → 𝕜) (y : Fin k → 𝕜) :
    arnoldiBasis A b k *ᵥ y ∈ krylov A b k := by
  rw [mulVec_eq_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [op_smul_eq_smul]
  have he : (arnoldiBasis A b k)ᵀ i = lanczosVec A b i := col_arnoldiBasis A b k i
  rw [he]
  exact Submodule.smul_mem _ _ (lanczosVec_mem_krylov i.isLt)

namespace IsHermitian

/-- A moment of the compression as the inner product of two projected powers. -/
private theorem lanczosMatrix_pow_add_apply_zero (hA : A.IsHermitian) (hk : 0 < k)
    {i j : ℕ} (hi : krylov A b i ≤ krylov A b k) (hj : krylov A b j ≤ krylov A b k) :
    (star b ⬝ᵥ b) * (lanczosMatrix A b k ^ (i + j)) ⟨0, hk⟩ ⟨0, hk⟩ =
      star ((arnoldiBasis A b k)ᴴ *ᵥ (A ^ i *ᵥ b)) ⬝ᵥ
        ((arnoldiBasis A b k)ᴴ *ᵥ (A ^ j *ᵥ b)) := by
  have hT : (lanczosMatrix A b k).IsHermitian := by
    rw [lanczosMatrix_eq, IsHermitian, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  rw [← pow_lanczosMatrix_mulVec_conjTranspose_arnoldiBasis hi,
    ← pow_lanczosMatrix_mulVec_conjTranspose_arnoldiBasis hj,
    star_mulVec, ← dotProduct_mulVec, (hT.pow i).eq, mulVec_mulVec, ← pow_add]
  exact (star_dotProduct_mulVec_conjTranspose_arnoldiBasis A b hk _).symm

/-- **Lanczos moment exactness.** The scaled first diagonal entry of the
compressed power recovers the moment through degree `2k - 1`. -/
theorem star_dotProduct_pow_mulVec_eq_lanczosMatrix_pow (hA : A.IsHermitian) (b : ι → 𝕜)
    (hk : 0 < k) (hm : m < 2 * k) :
    star b ⬝ᵥ (A ^ m *ᵥ b) = (star b ⬝ᵥ b) * (lanczosMatrix A b k ^ m) ⟨0, hk⟩ ⟨0, hk⟩ := by
  obtain ⟨i, j, hi, hj, rfl⟩ : ∃ i j, i < k ∧ j ≤ k ∧ m = i + j :=
    ⟨m / 2, m - m / 2, by omega, by omega, by omega⟩
  conv_rhs =>
    rw [hA.lanczosMatrix_pow_add_apply_zero hk (krylov_mono A b hi.le) (krylov_mono A b hj),
      dotProduct_mulVec, ← star_mulVec, arnoldiBasis_mulVec_conjTranspose_mulVec
        (pow_mulVec_mem_krylov hi), star_mulVec, ← dotProduct_mulVec, (hA.pow i).eq,
      mulVec_mulVec, ← pow_add]

/-- **Lanczos quadrature for polynomials.** The degree bound does not require the
Krylov space to have full dimension. -/
theorem star_dotProduct_aeval_mulVec_eq_lanczosMatrix (hA : A.IsHermitian) (b : ι → 𝕜)
    (hk : 0 < k) {R : Type*} [CommSemiring R] [Algebra R 𝕜] {p : R[X]}
    (hp : p.natDegree < 2 * k) :
    star b ⬝ᵥ (aeval A p *ᵥ b) =
      (star b ⬝ᵥ b) * aeval (lanczosMatrix A b k) p ⟨0, hk⟩ ⟨0, hk⟩ := by
  rw [aeval_eq_sum_range' hp, aeval_eq_sum_range' hp, sum_mulVec, dotProduct_sum,
    Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [smul_mulVec, dotProduct_smul,
    hA.star_dotProduct_pow_mulVec_eq_lanczosMatrix_pow b hk (Finset.mem_range.mp hi),
    Matrix.smul_apply, mul_smul_comm]

/-- At degree `2k` the quadrature error is the squared norm of the part of
`A ^ k *ᵥ b` orthogonal to the Krylov space. -/
theorem star_dotProduct_pow_two_mul_sub_lanczosMatrix_pow (hA : A.IsHermitian)
    (b : ι → 𝕜) (hk : 0 < k) :
    let v := A ^ k *ᵥ b
    let Q := arnoldiBasis A b k
    let r := v - Q *ᵥ (Qᴴ *ᵥ v)
    star b ⬝ᵥ (A ^ (2 * k) *ᵥ b) -
      (star b ⬝ᵥ b) * (lanczosMatrix A b k ^ (2 * k)) ⟨0, hk⟩ ⟨0, hk⟩ = star r ⬝ᵥ r := by
  let v := A ^ k *ᵥ b
  let Q := arnoldiBasis A b k
  let w := Q *ᵥ (Qᴴ *ᵥ v)
  have hw : w ∈ krylov A b k := arnoldiBasis_mulVec_mem_krylov A b _
  have hdot (x : ι → 𝕜) : star x ⬝ᵥ w = star (Qᴴ *ᵥ x) ⬝ᵥ (Qᴴ *ᵥ v) := by
    rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec]
  have hww : star w ⬝ᵥ w = star w ⬝ᵥ v := by
    rw [hdot, dotProduct_mulVec, ← star_mulVec, arnoldiBasis_mulVec_conjTranspose_mulVec hw]
  have hvv : star b ⬝ᵥ (A ^ (k + k) *ᵥ b) = star v ⬝ᵥ v := by
    dsimp only [v]
    rw [star_mulVec, ← dotProduct_mulVec, (hA.pow k).eq, mulVec_mulVec, pow_add]
  dsimp only
  rw [two_mul, hA.lanczosMatrix_pow_add_apply_zero hk (le_refl (krylov A b k)) le_rfl, hvv]
  change star v ⬝ᵥ v - star (Qᴴ *ᵥ v) ⬝ᵥ (Qᴴ *ᵥ v) = star (v - w) ⬝ᵥ (v - w)
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hww, hdot v, sub_self, sub_zero]

/-- Exactness at the first degree not covered by Lanczos quadrature characterizes
stabilization of the Krylov spaces. -/
theorem star_dotProduct_pow_two_mul_eq_iff_krylov_succ_eq (hA : A.IsHermitian)
    (b : ι → 𝕜) (hk : 0 < k) :
    star b ⬝ᵥ (A ^ (2 * k) *ᵥ b) =
      (star b ⬝ᵥ b) * (lanczosMatrix A b k ^ (2 * k)) ⟨0, hk⟩ ⟨0, hk⟩ ↔
        krylov A b (k + 1) = krylov A b k := by
  rw [← sub_eq_zero, hA.star_dotProduct_pow_two_mul_sub_lanczosMatrix_pow b hk,
    dotProduct_star_self_eq_zero, sub_eq_zero, krylov_succ_eq_iff]
  constructor
  · intro h
    exact h.symm ▸ arnoldiBasis_mulVec_mem_krylov A b _
  · exact fun h ↦ (arnoldiBasis_mulVec_conjTranspose_mulVec h).symm

end IsHermitian

/-- Once the Krylov space is invariant, the Lanczos moment rule holds in every
degree, even for a non-Hermitian matrix. -/
theorem star_dotProduct_aeval_mulVec_eq_lanczosMatrix_of_krylov_succ_eq (hk : 0 < k)
    (h : krylov A b (k + 1) = krylov A b k) {R : Type*} [CommSemiring R] [Algebra R 𝕜]
    (p : R[X]) :
    star b ⬝ᵥ (aeval A p *ᵥ b) =
      (star b ⬝ᵥ b) * aeval (lanczosMatrix A b k) p ⟨0, hk⟩ ⟨0, hk⟩ := by
  have he := aeval_mul_eq_mul_aeval (mul_arnoldiBasis_of_krylov_succ_eq h)
    (p.map (algebraMap R 𝕜))
  rw [aeval_map_algebraMap, aeval_map_algebraMap] at he
  have hb := arnoldiBasis_mulVec_conjTranspose_mulVec
    (self_mem_krylov (A := A) (r := b) hk)
  refine Eq.trans ?_ (star_dotProduct_mulVec_conjTranspose_arnoldiBasis A b hk _)
  rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
    ← he, ← mulVec_mulVec, hb]

end Matrix
