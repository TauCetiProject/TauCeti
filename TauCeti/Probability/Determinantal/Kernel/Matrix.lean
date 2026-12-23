/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Matrix.DeterminantBound.Hadamard
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Kernel matrices of determinantal point processes

A kernel `K : S → S → 𝕜` on a space `S` is a matrix indexed by `S`, and its kernel matrix at a
tuple of points `x : ι → S` is the principal submatrix `(Matrix.of K).submatrix x x`, the
matrix `[K (x i) (x j)]`. The correlation functions of a determinantal point process are the
determinants of these matrices, so every identity and inequality between correlation functions
of such a process is a fact about kernel matrices, integrated against a product measure. This file
collects those facts.

* Rescaling a kernel to `a x * K x y * b y` multiplies its kernel determinants by
  `∏ i, a (x i) * b (x i)`. So a gauge change `h x * K x y * (h y)⁻¹` leaves them unchanged, and
  the weighted kernel `√f x * K x y * √f y` has determinants `∏ i, f (x i)` times those of `K`.
  This is how kernel determinants transform under a change of reference measure `f μ`, and under
  independent thinning with retention probability `f`.
* For a finite-rank kernel `∑ k, lam k * φ k x * conj (φ k y)`, `(card ι)!` times a kernel
  determinant is a sum of weighted squared determinants `|det [φ (f j) (x i)]|²` over all maps `f`
  into the eigenfunction indices. This is how kernel determinants of projection kernels and their
  mixtures become probability densities.
* The kernel matrices of a rank-one kernel `φ x * conj (φ y)` are outer products: they are
  positive semidefinite, and singular at two or more points.
* The pair correlation `pairCorrelation K x y = 1 - ‖K x y‖² / (K x x * K y y)` rewrites the
  two-point determinant, and lies in `[0, 1]` for a positive-semidefinite kernel: the points of a
  determinantal process repel one another.
* The reduced kernel `reducedKernel K u = K x y - K x u * K u y / K u u` is the Schur complement
  of the entry at `u`. A kernel determinant at a tuple starting with `u` is `K u u` times the
  determinant of the reduced kernel at the remaining points, and the reduced kernel of a
  positive-semidefinite kernel is positive semidefinite. The reduced kernel at `u` is the kernel
  of the reduced Palm distribution of a determinantal process at `u`.
* If kernels converge uniformly on `s × s` to a kernel bounded there, their kernel determinants
  converge uniformly on `sᵏ`, by the Lipschitz bound of the determinant on bounded matrices. For
  the kernels of determinantal point processes these are the correlation functions.

Positive semidefiniteness of a kernel is Mathlib's `Matrix.PosSemidef K`; its kernel matrices are
positive semidefinite by `Matrix.PosSemidef.submatrix`, and Hadamard's inequality
`Matrix.PosSemidef.det_le_prod_diag` bounds their determinants by `∏ i, K (x i) (x i)`.
Conversely, `Matrix.posSemidef_iff_forall_posSemidef_submatrix` recovers positive
semidefiniteness of a kernel from that of its kernel matrices at all tuples of points. A repeated
point makes a kernel determinant vanish, by `Matrix.det_submatrix_eq_zero_of_apply_eq`.

## Main definitions

* `TauCeti.pairCorrelation`: the pair correlation function of a kernel.
* `TauCeti.reducedKernel`: the Schur complement of a kernel at a point.

## Main results

* `TauCeti.det_submatrix_mul_mul`, `TauCeti.det_submatrix_gauge`,
  `TauCeti.det_submatrix_sqrt_mul_mul_sqrt`: rescaled, gauge-changed and weighted kernels.
* `TauCeti.factorial_mul_det_submatrix_finiteRank`: the Cauchy–Binet expansion of the kernel
  determinants of a finite-rank kernel.
* `TauCeti.posSemidef_submatrix_mul_conj`, `TauCeti.det_submatrix_mul_conj_eq_zero`: the kernel
  matrices of a rank-one kernel.
* `Matrix.IsHermitian.det_submatrix_pair_eq_mul_pairCorrelation`,
  `Matrix.PosSemidef.det_submatrix_pair_eq_mul_pairCorrelation`,
  `Matrix.PosSemidef.pairCorrelation_nonneg`, `Matrix.PosSemidef.pairCorrelation_le_one`: the
  two-point determinant through the pair correlation, and its bounds.
* `TauCeti.det_submatrix_cons_eq_mul_det_reducedKernel`: the Schur complement formula for kernel
  determinants.
* `Matrix.PosSemidef.reducedKernel`: the reduced kernel of a positive-semidefinite kernel is
  positive semidefinite.
* `TendstoUniformlyOn.tendstoUniformlyOn_det_submatrix`: kernel determinants converge uniformly
  under uniform convergence of the kernels.

## References

* J. B. Hough, M. Krishnapur, Y. Peres, B. Virág, *Zeros of Gaussian Analytic Functions and
  Determinantal Point Processes*, University Lecture Series 51, AMS (2009), §4.2 and (4.5.2).
* F. Baccelli, B. Błaszczyszyn, M. Karray, *Random Measures, Point Processes, and Stochastic
  Geometry*, Inria (2024), Remark 5.1.7 and Theorem 5.5.2.
* F. Lavancier, J. Møller, E. Rubak, *Determinantal point process models and statistical
  inference*, J. R. Stat. Soc. Ser. B 77 (2015), (2.3).
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder NNReal

namespace TauCeti

variable {S ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Rescaled kernels -/

section Rescale

variable {R : Type*} [CommRing R]

/-- Rescaling a kernel to `a y * K y z * b z` multiplies its kernel determinant at `x` by
`∏ i, a (x i)` and by `∏ i, b (x i)`. -/
theorem det_submatrix_mul_mul (K : S → S → R) (a b : S → R) (x : ι → S) :
    ((of fun y z ↦ a y * K y z * b z).submatrix x x).det =
      (∏ i, a (x i)) * (∏ i, b (x i)) * ((of K).submatrix x x).det := by
  have h : (of fun y z ↦ a y * K y z * b z).submatrix x x =
      of fun i j ↦ a (x i) * (of fun i j ↦ b (x j) * (of K).submatrix x x i j) i j := by
    ext i j
    simp only [submatrix_apply, of_apply]
    ring
  rw [h, det_mul_column, det_mul_row, mul_assoc]

/-- A gauge change `h y * K y z * (h z)⁻¹` by a nowhere-vanishing `h` leaves every kernel
determinant unchanged. -/
theorem det_submatrix_gauge {𝕜 : Type*} [Field 𝕜] (K : S → S → 𝕜) {h : S → 𝕜}
    (hh : ∀ y, h y ≠ 0) (x : ι → S) :
    ((of fun y z ↦ h y * K y z * (h z)⁻¹).submatrix x x).det = ((of K).submatrix x x).det := by
  rw [det_submatrix_mul_mul, ← Finset.prod_mul_distrib]
  simp [hh]

/-- **Weighted kernels.** For `f ≥ 0`, the kernel `√(f y) * K y z * √(f z)` has kernel
determinants `∏ i, f (x i)` times those of `K`. -/
theorem det_submatrix_sqrt_mul_mul_sqrt {𝕜 : Type*} [RCLike 𝕜] (K : S → S → 𝕜) (f : S → ℝ≥0)
    (x : ι → S) :
    ((of fun y z ↦ ((NNReal.sqrt (f y) : ℝ) : 𝕜) * K y z * ((NNReal.sqrt (f z) : ℝ) : 𝕜)).submatrix
      x x).det = (∏ i, ((f (x i) : ℝ) : 𝕜)) * ((of K).submatrix x x).det := by
  rw [det_submatrix_mul_mul, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← RCLike.ofReal_mul, ← NNReal.coe_mul, NNReal.mul_self_sqrt]

end Rescale

/-! ### Finite-rank kernels -/

section FiniteRank

variable {𝕜 : Type*} [RCLike 𝕜]

/-- **Cauchy–Binet for finite-rank kernels** (Hough–Krishnapur–Peres–Virág (4.5.2)). For the
kernel `K y z = ∑ k, lam k * φ k y * conj (φ k z)`, `(card ι)!` times its kernel determinant at
`x` is the sum, over all maps `f : ι → κ`, of `∏ i, lam (f i)` times the squared norm of the
determinant `det [φ (f j) (x i)]`. Maps that are not injective contribute `0`. -/
theorem factorial_mul_det_submatrix_finiteRank {κ : Type*} [Fintype κ] (lam : κ → 𝕜)
    (φ : κ → S → 𝕜) (x : ι → S) :
    ((Fintype.card ι).factorial : 𝕜) *
        ((of fun y z ↦ ∑ k, lam k * φ k y * star (φ k z)).submatrix x x).det =
      ∑ f : ι → κ, (∏ i, lam (f i)) * ((‖(of fun i j ↦ φ (f j) (x i)).det‖ ^ 2 : ℝ) : 𝕜) := by
  classical
  -- The kernel matrix is `Φ * diagonal lam * Φᴴ` for the evaluation matrix `Φ`.
  set Φ : Matrix ι κ 𝕜 := of fun i k ↦ φ k (x i)
  have hK : (of fun y z ↦ ∑ k, lam k * φ k y * star (φ k z)).submatrix x x =
      Φ * diagonal lam * Φᴴ := by
    ext i j
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Φ, of_apply, mul_diagonal, conjTranspose_apply]
    ring
  rw [hK, factorial_mul_det_mul_diagonal_mul_conjTranspose]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hsub : Φ.submatrix id f = of fun i j ↦ φ (f j) (x i) := by
    ext i j
    simp [Φ]
  rw [hsub, RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_pow]

end FiniteRank

/-! ### Rank-one kernels -/

section RankOne

open ComplexConjugate

variable {𝕜 : Type*} [RCLike 𝕜]

omit [Fintype ι] [DecidableEq ι] in
/-- The kernel matrices of a rank-one kernel `φ y * conj (φ z)` are the outer products of the
vector `φ ∘ x` with its conjugate. -/
theorem submatrix_mul_conj_eq_vecMulVec (φ : S → 𝕜) (x : ι → S) :
    (of fun y z ↦ φ y * conj (φ z)).submatrix x x =
      vecMulVec (fun i ↦ φ (x i)) (star fun i ↦ φ (x i)) := by
  ext i j
  simp [vecMulVec_apply]

omit [Fintype ι] [DecidableEq ι] in
/-- The kernel matrices of a rank-one kernel `φ y * conj (φ z)` are positive semidefinite. -/
theorem posSemidef_submatrix_mul_conj (φ : S → 𝕜) (x : ι → S) :
    ((of fun y z ↦ φ y * conj (φ z)).submatrix x x).PosSemidef := by
  rw [submatrix_mul_conj_eq_vecMulVec]
  exact posSemidef_vecMulVec_self_star _

/-- The kernel determinants of a rank-one kernel `φ y * conj (φ z)` at two or more points
vanish. -/
theorem det_submatrix_mul_conj_eq_zero [Nontrivial ι] (φ : S → 𝕜) (x : ι → S) :
    ((of fun y z ↦ φ y * conj (φ z)).submatrix x x).det = 0 := by
  rw [submatrix_mul_conj_eq_vecMulVec, det_vecMulVec]

end RankOne

/-! ### The pair correlation -/

section PairCorrelation

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The pair correlation function `1 - ‖K x y‖² / (K x x * K y y)` of a kernel `K`, with the
diagonal entries read through their real parts. Where `K x x * K y y = 0` it is `1`, by the
convention `a / 0 = 0`. -/
def pairCorrelation (K : S → S → 𝕜) (x y : S) : ℝ :=
  1 - ‖K x y‖ ^ 2 / (RCLike.re (K x x) * RCLike.re (K y y))

/-- The defining formula of the pair correlation function. -/
theorem pairCorrelation_def (K : S → S → 𝕜) (x y : S) :
    pairCorrelation K x y = 1 - ‖K x y‖ ^ 2 / (RCLike.re (K x x) * RCLike.re (K y y)) := (rfl)

end PairCorrelation

end TauCeti

namespace Matrix

open TauCeti

variable {S 𝕜 : Type*} [RCLike 𝕜] {K : S → S → 𝕜}

/-- **The two-point determinant of a Hermitian kernel** (Lavancier–Møller–Rubak (2.3)). Where
`K x x * K y y ≠ 0`, the kernel determinant at the pair `(x, y)` is
`K x x * K y y * pairCorrelation K x y`. -/
theorem IsHermitian.det_submatrix_pair_eq_mul_pairCorrelation (hK : IsHermitian K) {x y : S}
    (hxy : RCLike.re (K x x) * RCLike.re (K y y) ≠ 0) :
    ((of K).submatrix ![x, y] ![x, y]).det =
      ((RCLike.re (K x x) * RCLike.re (K y y) * pairCorrelation K x y : ℝ) : 𝕜) := by
  have hd : ((of K).submatrix ![x, y] ![x, y]).det =
      ((RCLike.re (K x x) * RCLike.re (K y y) - ‖K x y‖ ^ 2 : ℝ) : 𝕜) :=
    (hK.submatrix ![x, y]).det_fin_two
  rw [hd, pairCorrelation_def, mul_sub, mul_one, mul_div_cancel₀ _ hxy]

/-- **The two-point determinant of a positive-semidefinite kernel.** At every pair `(x, y)`, the
kernel determinant is `K x x * K y y * pairCorrelation K x y`: where `K x x * K y y = 0`, the
off-diagonal entries vanish as well. -/
theorem PosSemidef.det_submatrix_pair_eq_mul_pairCorrelation (hK : PosSemidef K) (x y : S) :
    ((of K).submatrix ![x, y] ![x, y]).det =
      ((RCLike.re (K x x) * RCLike.re (K y y) * pairCorrelation K x y : ℝ) : 𝕜) := by
  by_cases hxy : RCLike.re (K x x) * RCLike.re (K y y) = 0
  · have hre (z : S) (hz : RCLike.re (K z z) = 0) : K z z = 0 := by
      rw [← hK.isHermitian.coe_re_apply_self z, hz, RCLike.ofReal_zero]
    rw [hxy, zero_mul, RCLike.ofReal_zero, det_fin_two]
    rcases mul_eq_zero.mp hxy with h | h
    · simp [hre x h, hK.eq_zero_of_apply_self_eq_zero_left (hre x h),
        hK.eq_zero_of_apply_self_eq_zero_right (hre x h)]
    · simp [hre y h, hK.eq_zero_of_apply_self_eq_zero_left (hre y h),
        hK.eq_zero_of_apply_self_eq_zero_right (hre y h)]
  · exact hK.isHermitian.det_submatrix_pair_eq_mul_pairCorrelation hxy

/-- The pair correlation of a positive-semidefinite kernel is nonnegative: this is the
Cauchy–Schwarz inequality `‖K x y‖² ≤ K x x * K y y`. -/
theorem PosSemidef.pairCorrelation_nonneg (hK : PosSemidef K) (x y : S) :
    0 ≤ pairCorrelation K x y := by
  rw [pairCorrelation_def, sub_nonneg, ← RCLike.normSq_eq_def']
  exact div_le_one_of_le₀ (hK.normSq_le x y)
    (mul_nonneg (hK.re_apply_self_nonneg x) (hK.re_apply_self_nonneg y))

/-- The pair correlation of a positive-semidefinite kernel is at most `1`: the points of a
determinantal process repel one another. -/
theorem PosSemidef.pairCorrelation_le_one (hK : PosSemidef K) (x y : S) :
    pairCorrelation K x y ≤ 1 := by
  rw [pairCorrelation_def, sub_le_self_iff]
  exact div_nonneg (sq_nonneg _)
    (mul_nonneg (hK.re_apply_self_nonneg x) (hK.re_apply_self_nonneg y))

end Matrix

/-! ### The reduced kernel -/

namespace TauCeti

variable {S : Type*} {𝕜 : Type*}

section Field

variable [Field 𝕜]

/-- The reduced kernel `K x y - K x u * K u y / K u u` of `K` at the point `u`: the Schur
complement of the entry of `K` at `u`. It is `K` itself when `K u u = 0`, by the convention
`a / 0 = 0`. -/
def reducedKernel (K : S → S → 𝕜) (u : S) (x y : S) : 𝕜 :=
  K x y - K x u * K u y / K u u

/-- The defining formula of the reduced kernel. -/
theorem reducedKernel_apply (K : S → S → 𝕜) (u x y : S) :
    reducedKernel K u x y = K x y - K x u * K u y / K u u := (rfl)

/-- The reduced kernel at a point of vanishing diagonal is the kernel itself. -/
theorem reducedKernel_of_apply_self_eq_zero {K : S → S → 𝕜} {u : S} (hu : K u u = 0) :
    reducedKernel K u = K := by
  ext x y
  simp [reducedKernel_apply, hu]

/-- The row of the reduced kernel at `u` vanishes when `K u u ≠ 0`. -/
@[simp]
theorem reducedKernel_self_left {K : S → S → 𝕜} {u : S} (hu : K u u ≠ 0) (y : S) :
    reducedKernel K u u y = 0 := by
  rw [reducedKernel_apply, mul_div_cancel_left₀ _ hu, sub_self]

/-- The column of the reduced kernel at `u` vanishes when `K u u ≠ 0`. -/
@[simp]
theorem reducedKernel_self_right {K : S → S → 𝕜} {u : S} (hu : K u u ≠ 0) (x : S) :
    reducedKernel K u x u = 0 := by
  rw [reducedKernel_apply, mul_div_cancel_right₀ _ hu, sub_self]

/-- **The Schur complement formula for kernel determinants.** If `K u u ≠ 0`, the kernel
determinant at `(u, x₀, …, xₙ₋₁)` is `K u u` times the determinant of the reduced kernel at
`(x₀, …, xₙ₋₁)`. -/
theorem det_submatrix_cons_eq_mul_det_reducedKernel (K : S → S → 𝕜) {u : S} (hu : K u u ≠ 0)
    {n : ℕ} (x : Fin n → S) :
    ((of K).submatrix (Fin.cons u x : Fin (n + 1) → S) (Fin.cons u x)).det =
      K u u * ((of (reducedKernel K u)).submatrix x x).det := by
  set y : Fin (n + 1) → S := Fin.cons u x
  -- Subtract `K (x i) u / K u u` times the row of `u` from the row of `x i`.
  let c : Fin (n + 1) → 𝕜 := Fin.cons 0 fun i ↦ K (x i) u / K u u
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 := of fun i j ↦ K (y i) (y j) - c i * K u (y j)
  have hB : ((of K).submatrix y y).det = B.det :=
    det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) fun i j ↦ by
      simp [B, y, c]
  -- The first column of `B` is `K u u` followed by zeros, and the rest is the reduced kernel.
  have hcol (i : Fin n) : B i.succ 0 = 0 := by
    simp [B, y, c, div_mul_cancel₀ _ hu]
  have hminor : B.submatrix Fin.succ Fin.succ = (of (reducedKernel K u)).submatrix x x := by
    ext i j
    simp [B, y, c, reducedKernel_apply, div_mul_eq_mul_div]
  rw [hB, det_succ_column_zero, Fin.sum_univ_succ]
  simp [hcol, hminor, B, y, c]

end Field

end TauCeti

namespace Matrix

open TauCeti

variable {S 𝕜 : Type*} [RCLike 𝕜] {K : S → S → 𝕜}

/-- **The reduced kernel of a positive-semidefinite kernel is positive semidefinite.** For
`K u u > 0` this is the positivity of the Schur complement of the entry at `u`. -/
theorem PosSemidef.reducedKernel (hK : PosSemidef K) (u : S) :
    PosSemidef (TauCeti.reducedKernel K u) := by
  classical
  by_cases hu : K u u = 0
  · rwa [reducedKernel_of_apply_self_eq_zero hu]
  -- `K` restricted to `{u} ⊕ S` is the block matrix of the entry at `u`, its row and `K`.
  let A : Matrix Unit Unit 𝕜 := diagonal fun _ ↦ K u u
  let B : Matrix Unit S 𝕜 := of fun _ j ↦ K u j
  have hA : A.PosDef := posDef_diagonal_iff.mpr fun _ ↦ lt_of_le_of_ne hK.diag_nonneg (Ne.symm hu)
  have hblocks : fromBlocks A B Bᴴ (of K) =
      (of K).submatrix (Sum.elim (fun _ ↦ u) id) (Sum.elim (fun _ ↦ u) id) := by
    ext (_ | i) (_ | j) <;> simp [A, B, hK.isHermitian.apply]
  cases hA.isUnit.nonempty_invertible
  -- `of` is the identity of `S → S → 𝕜`, so `hK` and the goal are about `of K` and
  -- `of (reducedKernel K u)`.
  have h := (PosDef.fromBlocks₁₁ B (of K) hA).mp (hblocks ▸ hK.submatrix _)
  suffices hR : of (TauCeti.reducedKernel K u) = of K - Bᴴ * A⁻¹ * B by
    exact (hR ▸ h : PosSemidef (of (TauCeti.reducedKernel K u)))
  ext x y
  rw [of_apply, reducedKernel_apply, Matrix.sub_apply, Matrix.mul_apply]
  simp [A, B, mul_diagonal, hK.isHermitian.apply, div_eq_mul_inv]
  ring

end Matrix

/-! ### Uniform convergence of kernel determinants -/

open Set Filter Function in
/-- **Kernel determinants under uniform convergence.** If kernels `Kᵢ` converge to `K` uniformly
on `s × s` and `K` is bounded on `s × s`, the kernel determinants `det [Kᵢ (xₚ, x_q)]` converge to
`det [K (xₚ, x_q)]` uniformly on `sᵏ`. For the kernels of determinantal point processes these
determinants are the `k`-point correlation functions. -/
theorem TendstoUniformlyOn.tendstoUniformlyOn_det_submatrix {S 𝕜 ι : Type*} [RCLike 𝕜]
    {l : Filter ι} {K : S → S → 𝕜} {Kᵢ : ι → S → S → 𝕜} {s : Set S} {c : ℝ}
    (h : TendstoUniformlyOn (fun i ↦ uncurry (Kᵢ i)) (uncurry K) l (s ×ˢ s))
    (hK : ∀ x ∈ s, ∀ y ∈ s, ‖K x y‖ ≤ c) (k : ℕ) :
    TendstoUniformlyOn (fun i (x : Fin k → S) ↦ ((Matrix.of (Kᵢ i)).submatrix x x).det)
      (fun x ↦ ((Matrix.of K).submatrix x x).det) l (univ.pi fun _ ↦ s) := by
  have hK' (q : S × S) (hq : q ∈ s ×ˢ s) : ‖uncurry K q‖ ≤ |c| :=
    (hK _ hq.1 _ hq.2).trans (le_abs_self c)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  -- The determinant is Lipschitz with constant `L` on matrices with entries of norm at most
  -- `|c| + 1`.
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = k * (√(k : ℝ) * (|c| + 1)) ^ (k - 1) * √(k : ℝ) := ⟨_, rfl⟩
  have hL0 : 0 ≤ L := by
    rw [hL]
    positivity
  have hδ : 0 < ε / (L + 1) := div_pos hε (by linarith)
  have hδL : L * (ε / (L + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
    nlinarith
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h _ hδ,
    h.eventually_forall_norm_le_add_one hK'] with i hi hb x hx
  have hxs (p q : Fin k) : (x p, x q) ∈ s ×ˢ s :=
    mk_mem_prod (hx p (mem_univ _)) (hx q (mem_univ _))
  rw [dist_eq_norm]
  calc ‖((Matrix.of K).submatrix x x).det - ((Matrix.of (Kᵢ i)).submatrix x x).det‖
      ≤ k * (√(k : ℝ) * (|c| + 1)) ^ (k - 1) * (√(k : ℝ) * (ε / (L + 1))) := by
        simpa using norm_det_sub_det_le_sqrt_card (A := (Matrix.of K).submatrix x x)
          (B := (Matrix.of (Kᵢ i)).submatrix x x)
          (fun p q ↦ (hK' _ (hxs p q)).trans (by linarith)) (fun p q ↦ hb _ (hxs p q))
          fun p q ↦ by simpa [dist_eq_norm] using (hi _ (hxs p q)).le
    _ = L * (ε / (L + 1)) := by
        rw [hL]
        ring
    _ < ε := hδL
