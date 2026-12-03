/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.InnerProductSpace.Gram.Hadamard
import TauCeti.Analysis.Matrix.GramFactorization
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular

/-!
# Kernel matrices

For a kernel `K : S → S → 𝕜` and points `x : Fin n → S`, the kernel matrix
`kernelMatrix K x` is the matrix `[K (x i) (x j)]`. Determinants of kernel matrices are the
correlation functions of determinantal point processes. This file collects the linear algebra
of these determinants for a positive semidefinite kernel, `Matrix.PosSemidef K` with `K` read as
a matrix indexed by `S`; the order on `𝕜` is `ComplexOrder`.

## Main definitions

* `TauCeti.kernelMatrix K x`: the matrix `[K (x i) (x j)]`.
* `TauCeti.pairCorrelation K x y`: the pair correlation `1 - |K x y|² / (K x x K y y)`.
* `TauCeti.reducedKernel K u`: the Schur complement kernel `K x y - K x u K u y / K u u`.

## Main results

* `TauCeti.posSemidef_iff_forall_posSemidef_kernelMatrix`: a kernel is positive semidefinite
  exactly when all its kernel matrices are.
* `TauCeti.det_kernelMatrix_mem_Icc`: Hadamard's inequality
  `0 ≤ det [K (x i) (x j)] ≤ ∏ i, K (x i) (x i)`.
* `TauCeti.det_kernelMatrix_eq_zero`: a repeated point makes the determinant vanish.
* `TauCeti.det_kernelMatrix_gauge`, `TauCeti.det_kernelMatrix_mul_sqrt`: gauge changes leave
  the determinants unchanged, and weights `√f x K x y √f y` multiply them by `∏ i, f (x i)`.
* `TauCeti.pairCorrelation_determinantal`: the second determinant is `K x x K y y g(x, y)` with
  `0 ≤ g ≤ 1`.
* `TauCeti.det_kernelMatrix_cons`, `TauCeti.posSemidef_reducedKernel`: the Schur complement
  formula for the determinant at `(u, x₁, …, xₙ)`, and positivity of the reduced kernel.
* `TauCeti.factorial_mul_det_kernelMatrix_finiteRank`: the Cauchy–Binet formula for a
  finite-rank kernel `∑ₖ λₖ φₖ(x) conj φₖ(y)`, summed over all maps `Fin n → Fin r`.

The two-point formula is adapted from the file `MSSS/PointProcesses/Determinantal.lean` of
`https://github.com/bjbraams/lean-MSSS`.

## References

* J. B. Hough, M. Krishnapur, Y. Peres, B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, AMS, 2009, (4.2.15) and (4.5.2).
* F. Lavancier, J. Møller, E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. B 77 (2015), (2.3).
-/

public section

noncomputable section

open Finset Equiv
open scoped ComplexOrder ComplexConjugate NNReal Matrix

namespace TauCeti

variable {S R 𝕜 : Type*} [RCLike 𝕜]

/-! ### Kernel matrices and Hadamard's inequality -/

/-- The matrix `[K (x i) (x j)]` of a kernel at a tuple of points. -/
@[expose] def kernelMatrix {n : ℕ} (K : S → S → R) (x : Fin n → S) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ K (x i) (x j)

@[simp]
theorem kernelMatrix_apply {n : ℕ} (K : S → S → R) (x : Fin n → S) (i j : Fin n) :
    kernelMatrix K x i j = K (x i) (x j) := rfl

/-- A kernel matrix is the submatrix of the kernel, read as a matrix indexed by `S`. -/
theorem kernelMatrix_eq_submatrix {n : ℕ} (K : S → S → R) (x : Fin n → S) :
    kernelMatrix K x = Matrix.submatrix K x x := rfl

section PosSemidef

variable [Ring R] [PartialOrder R] [StarRing R]

/-- A positive semidefinite kernel has positive semidefinite kernel matrices at every tuple,
repeated points allowed. -/
theorem posSemidef_kernelMatrix {K : S → S → R} (hK : Matrix.PosSemidef K) {n : ℕ}
    (x : Fin n → S) : (kernelMatrix K x).PosSemidef :=
  hK.submatrix x

/-- A kernel is positive semidefinite exactly when all its kernel matrices are. -/
theorem posSemidef_iff_forall_posSemidef_kernelMatrix {K : S → S → R} :
    Matrix.PosSemidef K ↔ ∀ (n : ℕ) (x : Fin n → S), (kernelMatrix K x).PosSemidef := by
  refine ⟨fun hK _ x ↦ posSemidef_kernelMatrix hK x, fun h ↦ ?_⟩
  refine Matrix.posSemidef_iff_submatrix_finset.2 fun s ↦ ?_
  exact (Matrix.posSemidef_submatrix_equiv s.equivFin.symm).1
    (h _ (Subtype.val ∘ s.equivFin.symm))

end PosSemidef

/-- **Hadamard's inequality for kernel matrices**: for a positive semidefinite kernel,
`0 ≤ det [K (x i) (x j)] ≤ ∏ i, K (x i) (x i)`. -/
theorem det_kernelMatrix_mem_Icc {K : S → S → 𝕜} (hK : Matrix.PosSemidef K) {n : ℕ}
    (x : Fin n → S) :
    0 ≤ (kernelMatrix K x).det ∧ (kernelMatrix K x).det ≤ ∏ i, K (x i) (x i) := by
  refine ⟨(posSemidef_kernelMatrix hK x).det_nonneg, ?_⟩
  obtain ⟨v, hv⟩ := Matrix.posSemidef_iff_exists_eq_gram.mp (posSemidef_kernelMatrix hK x)
  have hdiag (i : Fin n) : K (x i) (x i) = (‖v i‖ : 𝕜) ^ 2 := by
    rw [← kernelMatrix_apply K x i i, hv, Matrix.gram_apply, inner_self_eq_norm_sq_to_K]
  simpa only [hv, hdiag] using Matrix.det_gram_le_prod_norm_sq v

/-- A repeated point makes the kernel determinant vanish. -/
theorem det_kernelMatrix_eq_zero [CommRing R] (K : S → S → R) {n : ℕ} {x : Fin n → S}
    {i j : Fin n} (hij : i ≠ j) (hx : x i = x j) : (kernelMatrix K x).det = 0 :=
  Matrix.det_zero_of_row_eq hij (by ext k; simp [hx])

/-! ### Gauge, weights and the pair correlation -/

/-- A gauge change `h x K x y (h y)⁻¹` does not change kernel determinants. -/
theorem det_kernelMatrix_gauge [Field R] (K : S → S → R) {h : S → R} (hh : ∀ x, h x ≠ 0)
    {n : ℕ} (x : Fin n → S) :
    (kernelMatrix (fun y z ↦ h y * K y z * (h z)⁻¹) x).det = (kernelMatrix K x).det := by
  have hM : kernelMatrix (fun y z ↦ h y * K y z * (h z)⁻¹) x =
      Matrix.diagonal (fun i ↦ h (x i)) * kernelMatrix K x *
        Matrix.diagonal (fun i ↦ (h (x i))⁻¹) := by
    ext i j
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    mul_comm (∏ i, h (x i)), mul_assoc, ← prod_mul_distrib]
  simp [hh]

/-- **Weighted kernels.** For `f : S → ℝ≥0`, the kernel `√f(x) K(x,y) √f(y)` has determinants
`∏ i, f (x i) · det [K (x i) (x j)]`. -/
theorem det_kernelMatrix_mul_sqrt (K : S → S → 𝕜) (f : S → ℝ≥0) {n : ℕ} (x : Fin n → S) :
    (kernelMatrix (fun y z ↦ ((NNReal.sqrt (f y) : ℝ) : 𝕜) * K y z *
        ((NNReal.sqrt (f z) : ℝ) : 𝕜)) x).det =
      (∏ i, ((f (x i) : ℝ) : 𝕜)) * (kernelMatrix K x).det := by
  set d : Fin n → 𝕜 := fun i ↦ ((NNReal.sqrt (f (x i)) : ℝ) : 𝕜)
  have hM : kernelMatrix (fun y z ↦ ((NNReal.sqrt (f y) : ℝ) : 𝕜) * K y z *
      ((NNReal.sqrt (f z) : ℝ) : 𝕜)) x =
      Matrix.diagonal d * kernelMatrix K x * Matrix.diagonal d := by
    ext i j
    simp [d, Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm, ← mul_assoc,
    ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  simp only [d, ← RCLike.ofReal_mul, ← NNReal.coe_mul, NNReal.mul_self_sqrt]

/-- The pair correlation function `1 - |K x y|² / (K x x K y y)` of a kernel. -/
@[expose] def pairCorrelation (K : S → S → 𝕜) (x y : S) : ℝ :=
  1 - ‖K x y‖ ^ 2 / (RCLike.re (K x x) * RCLike.re (K y y))

theorem pairCorrelation_def (K : S → S → 𝕜) (x y : S) :
    pairCorrelation K x y = 1 - ‖K x y‖ ^ 2 / (RCLike.re (K x x) * RCLike.re (K y y)) := rfl

/-- **The pair correlation of a positive semidefinite kernel**: the second kernel determinant is
`K x x K y y g(x, y)` with `0 ≤ g(x, y) ≤ 1`. When `K x x K y y = 0` both sides vanish and
`g(x, y) = 1`, by the convention `a / 0 = 0`. -/
theorem pairCorrelation_determinantal {K : S → S → 𝕜} (hK : Matrix.PosSemidef K) (x y : S) :
    RCLike.re (kernelMatrix K ![x, y]).det =
        RCLike.re (K x x) * RCLike.re (K y y) * pairCorrelation K x y ∧
      0 ≤ pairCorrelation K x y ∧ pairCorrelation K x y ≤ 1 := by
  have him (a : S) : RCLike.im (K a a) = 0 := RCLike.conj_eq_iff_im.1 (hK.1.apply a a)
  have hdet : RCLike.re (kernelMatrix K ![x, y]).det =
      RCLike.re (K x x) * RCLike.re (K y y) - ‖K x y‖ ^ 2 := by
    simp [Matrix.det_fin_two, ← hK.1.apply y x, RCLike.star_def, RCLike.mul_conj, RCLike.mul_re,
      him]
  have hle : ‖K x y‖ ^ 2 ≤ RCLike.re (K x x) * RCLike.re (K y y) := by
    simpa only [RCLike.normSq_eq_def'] using hK.normSq_le x y
  have hnn : 0 ≤ RCLike.re (K x x) * RCLike.re (K y y) :=
    mul_nonneg (RCLike.nonneg_iff.1 hK.diag_nonneg).1 (RCLike.nonneg_iff.1 hK.diag_nonneg).1
  refine ⟨?_, ?_, sub_le_self _ (div_nonneg (sq_nonneg _) hnn)⟩
  · rcases hnn.eq_or_lt with h0 | hpos
    · rw [hdet, ← h0, zero_mul, le_antisymm (h0 ▸ hle) (sq_nonneg _), sub_zero]
    · rw [hdet, pairCorrelation, mul_sub, mul_one, mul_div_cancel₀ _ hpos.ne']
  · rcases hnn.eq_or_lt with h0 | hpos
    · simp [pairCorrelation, ← h0]
    · rw [pairCorrelation, sub_nonneg, div_le_one hpos]
      exact hle

/-! ### The Schur complement -/

/-- The reduced kernel `K x y - K x u K u y / K u u` at the point `u`; it is `K` itself when
`K u u = 0`. -/
@[expose] def reducedKernel [Field R] (K : S → S → R) (u : S) (x y : S) : R :=
  K x y - K x u * K u y / K u u

@[simp]
theorem reducedKernel_apply [Field R] (K : S → S → R) (u x y : S) :
    reducedKernel K u x y = K x y - K x u * K u y / K u u := rfl

theorem reducedKernel_of_apply_self_eq_zero [Field R] {K : S → S → R} {u : S} (hu : K u u = 0) :
    reducedKernel K u = K := by
  ext x y
  simp [hu]

/-- **Schur complement of kernel determinants.** If `K u u ≠ 0`, the determinant at
`(u, x₁, …, xₙ)` is `K u u` times the determinant of the reduced kernel at `(x₁, …, xₙ)`. -/
theorem det_kernelMatrix_cons [Field R] (K : S → S → R) {u : S} (hu : K u u ≠ 0) {n : ℕ}
    (x : Fin n → S) :
    (kernelMatrix K (Fin.cons u x : Fin (n + 1) → S)).det =
      K u u * (kernelMatrix (reducedKernel K u) x).det := by
  set M := kernelMatrix K (Fin.cons u x : Fin (n + 1) → S)
  let c : Fin (n + 1) → R := Fin.cons 0 fun i ↦ K (x i) u / K u u
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun i j ↦ M i j - c i * M 0 j
  have hB : M.det = B.det := Matrix.det_eq_of_forall_row_eq_smul_add_const c 0 rfl
    fun i j ↦ by simp [B, c]
  have hcol (i : Fin n) : B i.succ 0 = 0 := by simp [B, c, M, hu]
  have hsub : B.submatrix Fin.succ Fin.succ = kernelMatrix (reducedKernel K u) x := by
    ext i j
    simp [B, c, M]
    ring
  rw [hB, Matrix.det_succ_column_zero, Fin.sum_univ_succ,
    sum_eq_zero fun i _ ↦ by rw [hcol, mul_zero, zero_mul], add_zero, Fin.succAbove_zero, hsub]
  simp [B, c, M]

/-- **The reduced kernel of a positive semidefinite kernel is positive semidefinite.** -/
theorem posSemidef_reducedKernel {K : S → S → 𝕜} (hK : Matrix.PosSemidef K) (u : S) :
    Matrix.PosSemidef (reducedKernel K u) := by
  by_cases hu : K u u = 0
  · rwa [reducedKernel_of_apply_self_eq_zero hu]
  refine posSemidef_iff_forall_posSemidef_kernelMatrix.2 fun n x ↦ ?_
  let B : Matrix (Fin (n + 1)) (Fin n) 𝕜 :=
    Matrix.of (Fin.cons (fun j ↦ -(K u (x j) / K u u)) fun i j ↦ if i = j then 1 else 0)
  have hM : kernelMatrix (reducedKernel K u) x =
      Bᴴ * kernelMatrix K (Fin.cons u x : Fin (n + 1) → S) * B := by
    ext i j
    simp [B, Matrix.mul_apply, Fin.sum_univ_succ]
    field_simp
    ring
  rw [hM]
  exact (posSemidef_kernelMatrix hK _).conjTranspose_mul_mul_same B

/-! ### Finite-rank kernels -/

/-- **Cauchy–Binet for finite-rank kernels**: for `K = ∑ₖ λₖ φₖ ⊗ conj φₖ`,
`n! det [K (xᵢ, xⱼ)] = ∑_f ∏ᵢ λ_{f i} |det [φ_{f j} (xᵢ)]|²` over all maps `f : Fin n → Fin r`. -/
theorem factorial_mul_det_kernelMatrix_finiteRank {r : ℕ} (lam : Fin r → ℝ)
    (φ : Fin r → S → 𝕜) {n : ℕ} (x : Fin n → S) :
    (n.factorial : 𝕜) *
        (kernelMatrix (fun y z ↦ ∑ k, (lam k : 𝕜) * φ k y * conj (φ k z)) x).det =
      ∑ f : Fin n → Fin r, (∏ i, (lam (f i) : 𝕜)) *
        ((‖(Matrix.of fun i j ↦ φ (f j) (x i)).det‖ ^ 2 : ℝ) : 𝕜) := by
  set Φ : (Fin n → Fin r) → Matrix (Fin n) (Fin n) 𝕜 := fun f ↦ Matrix.of fun i j ↦ φ (f j) (x i)
  set T : (Fin n → Fin r) → 𝕜 := fun f ↦
    (∏ i, (lam (f i) : 𝕜)) * (∏ i, φ (f i) (x i)) * star (Φ f).det
  have hK : (kernelMatrix (fun y z ↦ ∑ k, (lam k : 𝕜) * φ k y * conj (φ k z)) x).det =
      ∑ f, T f := by
    have hAB : kernelMatrix (fun y z ↦ ∑ k, (lam k : 𝕜) * φ k y * conj (φ k z)) x =
        (Matrix.of fun i k ↦ (lam k : 𝕜) * φ k (x i)) * Matrix.of fun k j ↦ conj (φ k (x j)) := by
      ext i j
      simp [Matrix.mul_apply]
    rw [hAB, Matrix.det_mul_eq_sum_prod_mul_det_submatrix]
    refine sum_congr rfl fun f _ ↦ ?_
    have hB : (Matrix.of fun k j ↦ conj (φ k (x j))).submatrix f id = (Φ f)ᴴ := by
      ext
      simp [Φ]
    rw [hB, Matrix.det_conjTranspose]
    simp [T, prod_mul_distrib]
  -- Expand `det (Φ f)` along permutations and move each permutation into `f`.
  have hterm (f : Fin n → Fin r) (σ : Perm (Fin n)) :
      (∏ i, (lam (f i) : 𝕜)) * ((Perm.sign σ : ℤ) * ∏ i, φ (f (σ i)) (x i)) *
        star (Φ f).det = T (f ∘ σ) := by
    have hdet : (Φ (f ∘ σ)).det = Perm.sign σ * (Φ f).det := Matrix.det_permute' σ (Φ f)
    simp only [T, Function.comp_apply, hdet, star_mul', star_intCast,
      ← Equiv.prod_comp σ fun i ↦ (lam (f i) : 𝕜)]
    ring
  calc (n.factorial : 𝕜) * _ = ∑ σ : Perm (Fin n), ∑ f, T (f ∘ σ) := by
        have hcard : (n.factorial : 𝕜) = ((univ : Finset (Perm (Fin n))).card : 𝕜) := by
          simp [Fintype.card_perm]
        rw [hK, hcard, ← nsmul_eq_mul, ← sum_const]
        refine sum_congr rfl fun σ _ ↦ ?_
        exact ((Equiv.arrowCongr σ.symm (Equiv.refl (Fin r))).sum_comp T).symm
    _ = ∑ f, ∑ σ : Perm (Fin n), (∏ i, (lam (f i) : 𝕜)) *
          ((Perm.sign σ : ℤ) * ∏ i, φ (f (σ i)) (x i)) * star (Φ f).det := by
        rw [sum_comm]
        simp only [hterm]
    _ = _ := by
        refine sum_congr rfl fun f _ ↦ ?_
        have hΦ : (Φ f).det = ∑ σ : Perm (Fin n), (Perm.sign σ : ℤ) * ∏ i, φ (f (σ i)) (x i) := by
          rw [← Matrix.det_transpose, Matrix.det_apply']
          simp [Φ]
        rw [← sum_mul, ← mul_sum, ← hΦ, RCLike.ofReal_pow, ← RCLike.mul_conj, RCLike.star_def,
          mul_assoc]

end TauCeti
