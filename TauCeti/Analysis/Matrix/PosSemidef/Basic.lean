/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Analysis.SpecificLimits.SqLeMulDoubling
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Analytic bounds for positive-semidefinite matrices

This file supplements the foundational API in `TauCeti.LinearAlgebra.Matrix.PosSemidef` with
scalar Cauchy--Schwarz and vanishing bounds for `RCLike`-valued positive-semidefinite matrices,
together with the resulting estimate for *Hankel* matrices: a sequence bounded above whose Hankel
matrix `(m, n) ↦ a (m + n)` is positive semidefinite cannot increase at the first step.

The results apply in particular to positive-definite kernels, represented directly as matrices,
but do not depend on Tau Ceti's positive-definite-function theory. No Mathlib code is vendored.

## Main declarations

* `Matrix.PosSemidef.re_apply_self_nonneg`: the diagonal entries have nonnegative real part.
* `Matrix.IsHermitian.det_fin_two`: the determinant of a `2 × 2` Hermitian matrix is the real
  number `re (A 0 0) * re (A 1 1) - ‖A 0 1‖ ^ 2`.
* `Matrix.PosSemidef.normSq_le`, `Matrix.PosSemidef.normSq_star_dotProduct_mulVec_le`, and
  `Matrix.PosSemidef.norm_star_dotProduct_mulVec_le`: scalar and vector Cauchy--Schwarz.
* `Matrix.PosSemidef.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one`: operator norm bound
  for an adjoint-scaling pair `G₂ * C = Tᴴ * G₁`, `T * C = c • 1`.
* `Matrix.PosSemidef.eq_zero_of_apply_self_eq_zero_left` and
  `Matrix.PosSemidef.eq_zero_of_apply_self_eq_zero_right`: zero-diagonal vanishing.
* `Matrix.PosSemidef.norm_le_one_of_apply_self_eq_one`: the normalized scalar bound.
* `Matrix.PosSemidef.norm_le_of_norm_apply_self_le`: the diagonal bounds every entry.
* `Matrix.IsHermitian.ofReal_re_det`, `Matrix.PosSemidef.re_det_nonneg`: the determinant of a
  Hermitian matrix is real, and that of a positive-semidefinite matrix has nonnegative real part.
* `Matrix.posSemidef_iff_of_apply_eq_mul_mul_conj`, `Matrix.posDef_iff_of_apply_eq_mul_mul_conj`:
  over any index type, a congruence by an invertible diagonal matrix times a positive real
  preserves positive semidefiniteness and positive definiteness.
* `Matrix.PosSemidef.of_dotProduct_mulVec_nonneg_of_apply_eq_one`: a Hermitian matrix whose
  quadratic form is nonnegative on an affine hyperplane `v i = 1` is positive semidefinite.
* `TauCeti.isCompact_setOf_posSemidef_diag_mem`: the positive-semidefinite matrices whose diagonal
  entries lie in given compact sets form a compact set.
* `TauCeti.sub_nonneg_of_posSemidef_hankel`: a positive-semidefinite Hankel sequence bounded above
  does not increase at the first step.

## References

* C. Berg, J. P. R. Christensen, P. Ressel, *Harmonic Analysis on Semigroups* (GTM 100, 1984),
  Chapter 3.
-/

public section

open Matrix
open scoped ComplexConjugate ComplexOrder

/-- **The determinant of a `2 × 2` Hermitian matrix** is the real number
`re (A 0 0) * re (A 1 1) - ‖A 0 1‖ ^ 2`. -/
theorem Matrix.IsHermitian.det_fin_two {𝕜 : Type*} [RCLike 𝕜] {A : Matrix (Fin 2) (Fin 2) 𝕜}
    (hA : A.IsHermitian) :
    A.det = ((RCLike.re (A 0 0) * RCLike.re (A 1 1) - ‖A 0 1‖ ^ 2 : ℝ) : 𝕜) := by
  rw [Matrix.det_fin_two, ← hA.apply 1 0]
  simp only [RCLike.star_def, RCLike.mul_conj, RCLike.ofReal_sub, RCLike.ofReal_mul,
    RCLike.ofReal_pow, hA.coe_re_apply_self]

namespace Matrix.PosSemidef

universe u v

variable {α : Type v}

variable {𝕜 : Type u} [RCLike 𝕜]

/-- The `2 × 2` principal submatrix at two indices is positive semidefinite. -/
private theorem finTwo_posSemidef {K : α → α → 𝕜}
    (hK : Matrix.PosSemidef K) (a b : α) :
    (Matrix.of fun i j : Fin 2 => K (![a, b] i) (![a, b] j)).PosSemidef := by
  have h := hK.submatrix (fun i : Fin 2 => ![a, b] i)
  have heq : Matrix.submatrix (Matrix.of K) (fun i : Fin 2 => ![a, b] i)
      (fun i : Fin 2 => ![a, b] i) =
      Matrix.of fun i j : Fin 2 => K (![a, b] i) (![a, b] j) := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
  exact heq ▸ h

/-- The diagonal entries of an `RCLike`-valued positive-semidefinite matrix have nonnegative real
part. -/
theorem re_apply_self_nonneg {K : α → α → 𝕜} (hK : Matrix.PosSemidef K) (i : α) :
    0 ≤ RCLike.re (K i i) :=
  (RCLike.nonneg_iff.mp hK.diag_nonneg).1

/-- Scalar Cauchy--Schwarz for an `RCLike`-valued positive-semidefinite matrix. -/
theorem normSq_le {K : α → α → 𝕜}
    (hK : Matrix.PosSemidef K) (a b : α) :
    RCLike.normSq (K a b) ≤ RCLike.re (K a a) * RCLike.re (K b b) := by
  have hA := finTwo_posSemidef hK a b
  have hdet := (RCLike.nonneg_iff.1 hA.det_nonneg).1
  rw [hA.isHermitian.det_fin_two, RCLike.ofReal_re] at hdet
  simpa [RCLike.normSq_eq_def'] using hdet

/-- A zero diagonal entry forces the corresponding row entry to vanish. -/
theorem eq_zero_of_apply_self_eq_zero_left {K : α → α → 𝕜}
    (hK : Matrix.PosSemidef K) {a b : α} (ha : K a a = 0) : K a b = 0 := by
  have hnorm := hK.normSq_le a b
  have hdiag : RCLike.re (K a a) * RCLike.re (K b b) = 0 := by simp [ha]
  have hnorm_zero : RCLike.normSq (K a b) = 0 :=
    le_antisymm (by simpa [hdiag] using hnorm) (RCLike.normSq_nonneg _)
  exact RCLike.normSq_eq_zero.mp hnorm_zero

/-- A zero diagonal entry forces the corresponding column entry to vanish. -/
theorem eq_zero_of_apply_self_eq_zero_right {K : α → α → 𝕜}
    (hK : Matrix.PosSemidef K) {a b : α} (hb : K b b = 0) : K a b = 0 := by
  have hba := hK.eq_zero_of_apply_self_eq_zero_left (a := b) (b := a) hb
  have hconj : conj (K a b) = K b a := by
    simpa only [starRingEnd_apply] using hK.isHermitian.apply b a
  rw [hba] at hconj
  have := congrArg conj hconj
  simpa using this

/-- If two diagonal entries are `1`, then the corresponding off-diagonal entry has norm at most
`1`. -/
theorem norm_le_one_of_apply_self_eq_one {K : α → α → 𝕜}
    (hK : Matrix.PosSemidef K) {a b : α} (ha : K a a = 1) (hb : K b b = 1) :
    ‖K a b‖ ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  simpa [RCLike.normSq_eq_def', pow_two, ha, hb] using hK.normSq_le a b

/-- **The diagonal of a positive-semidefinite matrix bounds all of its entries.** Cauchy--Schwarz
turns a uniform bound on the (nonnegative real) diagonal entries into the same bound everywhere. -/
theorem norm_le_of_norm_apply_self_le {K : α → α → 𝕜} {C : ℝ}
    (hK : Matrix.PosSemidef K) (hdiag : ∀ i, ‖K i i‖ ≤ C) (a b : α) : ‖K a b‖ ≤ C := by
  have hnonneg : ∀ i : α, 0 ≤ RCLike.re (K i i) := hK.re_apply_self_nonneg
  have hre : ∀ i : α, RCLike.re (K i i) ≤ C := fun i => (RCLike.re_le_norm _).trans (hdiag i)
  refine le_of_sq_le_sq ?_ ((hnonneg a).trans (hre a))
  calc ‖K a b‖ ^ 2 = RCLike.normSq (K a b) := (RCLike.normSq_eq_def' _).symm
    _ ≤ RCLike.re (K a a) * RCLike.re (K b b) := hK.normSq_le a b
    _ ≤ C * C := mul_le_mul (hre a) (hre b) (hnonneg b) ((hnonneg a).trans (hre a))
    _ = C ^ 2 := (sq C).symm

end Matrix.PosSemidef

/-! ## A positive value of a Hermitian quadratic form -/

/-- A Hermitian matrix that is not negative semidefinite has a vector of positive square. -/
theorem Matrix.IsHermitian.exists_dotProduct_mulVec_pos_of_not_posSemidef_neg
    {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜] {M : Matrix n n 𝕜} (hM : M.IsHermitian)
    (hneg : ¬ (-M).PosSemidef) : ∃ v : n → 𝕜, 0 < star v ⬝ᵥ M *ᵥ v := by
  obtain ⟨v, hv⟩ := not_forall.mp fun h ↦ hneg (PosSemidef.of_dotProduct_mulVec_nonneg hM.neg h)
  rw [neg_mulVec, dotProduct_neg, neg_nonneg] at hv
  have him := RCLike.conj_eq_iff_im.mp (hM.star_dotProduct_mulVec_comm v v)
  exact ⟨v, RCLike.pos_iff.mpr
    ⟨lt_of_not_ge (fun h ↦ hv (RCLike.nonpos_iff.mpr ⟨h, him⟩)), him⟩⟩

/-! ## The determinant of a Hermitian or positive-semidefinite matrix -/

namespace Matrix

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

/-- The determinant of a Hermitian matrix is real: it is the image of its real part. -/
theorem IsHermitian.ofReal_re_det (hA : A.IsHermitian) : ((RCLike.re A.det : ℝ) : 𝕜) = A.det := by
  rw [← RCLike.conj_eq_iff_re, ← RCLike.star_def, ← det_conjTranspose, hA.eq]

/-- The real part of the determinant of a positive-semidefinite matrix is nonnegative. -/
theorem PosSemidef.re_det_nonneg (hA : A.PosSemidef) : 0 ≤ RCLike.re A.det :=
  (RCLike.nonneg_iff.1 hA.det_nonneg).1

end Matrix

/-! ## Congruence by an invertible diagonal matrix -/

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜]

/-- If `N i j = r * (d i * M i j * conj (d j))` with `r > 0`, each finite principal submatrix of
`N` is the congruence of that of `M` by the diagonal matrix of the `√r * d i`. -/
private theorem submatrix_eq_diagonal_mul_mul_star_of_apply_eq_mul_mul_conj [DecidableEq n]
    {M N : Matrix n n 𝕜} {r : ℝ} (hr : 0 < r) {d : n → 𝕜}
    (h : ∀ i j, N i j = r * (d i * M i j * starRingEnd 𝕜 (d j))) (s : Finset n) :
    (N.submatrix (↑) (↑) : Matrix s s 𝕜) =
      diagonal (fun i : s ↦ (Real.sqrt r : 𝕜) * d i) * M.submatrix (↑) (↑) *
        star (diagonal fun i : s ↦ (Real.sqrt r : 𝕜) * d i) := by
  have hs : (Real.sqrt r : 𝕜) * Real.sqrt r = r := by
    rw [← RCLike.ofReal_mul, Real.mul_self_sqrt hr.le]
  ext i j
  rw [submatrix_apply, h, star_eq_conjTranspose, diagonal_conjTranspose, mul_diagonal,
    diagonal_mul, submatrix_apply]
  simp only [Pi.star_apply, RCLike.star_def, map_mul, RCLike.conj_ofReal]
  linear_combination (d i * M i j * starRingEnd 𝕜 (d j)) * hs.symm

/-- The diagonal matrix of the `√r * d i`, for `r > 0` and nonzero `d i`, is a unit. -/
private theorem isUnit_diagonal_sqrt_mul {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
    (hr : 0 < r) {d : s → 𝕜} (hd : ∀ i, d i ≠ 0) :
    IsUnit (diagonal fun i : s ↦ (Real.sqrt r : 𝕜) * d i) :=
  isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i ↦
    (mul_ne_zero (RCLike.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hr).ne') (hd i)).isUnit)

/-- If `N i j = r * (d i * M i j * conj (d j))` with `r > 0` and every `d i ≠ 0`, then `N` is
positive semidefinite exactly when `M` is: `N` is a congruence of `M` by an invertible diagonal
matrix. -/
theorem posSemidef_iff_of_apply_eq_mul_mul_conj {M N : Matrix n n 𝕜} {r : ℝ} (hr : 0 < r)
    {d : n → 𝕜} (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, N i j = r * (d i * M i j * starRingEnd 𝕜 (d j))) :
    N.PosSemidef ↔ M.PosSemidef := by
  classical
  rw [posSemidef_iff_submatrix_finset, posSemidef_iff_submatrix_finset (M := M)]
  refine forall_congr' fun s ↦ ?_
  rw [submatrix_eq_diagonal_mul_mul_star_of_apply_eq_mul_mul_conj hr h]
  exact IsUnit.posSemidef_star_right_conjugate_iff (isUnit_diagonal_sqrt_mul hr fun i : s ↦ hd i)

/-- If `N i j = r * (d i * M i j * conj (d j))` with `r > 0` and every `d i ≠ 0`, then `N` is
positive definite exactly when `M` is: `N` is a congruence of `M` by an invertible diagonal
matrix. -/
theorem posDef_iff_of_apply_eq_mul_mul_conj {M N : Matrix n n 𝕜} {r : ℝ} (hr : 0 < r)
    {d : n → 𝕜} (hd : ∀ i, d i ≠ 0)
    (h : ∀ i j, N i j = r * (d i * M i j * starRingEnd 𝕜 (d j))) :
    N.PosDef ↔ M.PosDef := by
  classical
  rw [posDef_iff_submatrix_finset, posDef_iff_submatrix_finset (M := M)]
  refine forall_congr' fun s ↦ ?_
  rw [submatrix_eq_diagonal_mul_mul_star_of_apply_eq_mul_mul_conj hr h]
  exact IsUnit.posDef_star_right_conjugate_iff (isUnit_diagonal_sqrt_mul hr fun i : s ↦ hd i)

end Matrix

/-! ## Positivity on an affine hyperplane -/

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n]

/-- **Vector Cauchy--Schwarz for a positive-semidefinite matrix:** for any `RCLike`-valued
positive-semidefinite matrix `G` and vectors `x, y`,
`RCLike.normSq (star x ⬝ᵥ G *ᵥ y) ≤ RCLike.re (star x ⬝ᵥ G *ᵥ x) * RCLike.re (star y ⬝ᵥ G *ᵥ y)`. -/
theorem PosSemidef.normSq_star_dotProduct_mulVec_le
    {G : Matrix n n 𝕜} (hG : G.PosSemidef) (x y : n → 𝕜) :
    RCLike.normSq (star x ⬝ᵥ G *ᵥ y) ≤
      RCLike.re (star x ⬝ᵥ G *ᵥ x) * RCLike.re (star y ⬝ᵥ G *ᵥ y) := by
  let V : Matrix n (Fin 2) 𝕜 := Matrix.of fun i j ↦ ![x, y] j i
  have hcol (j : Fin 2) : V.col j = ![x, y] j := by ext i; simp [V]
  have hK := (hG.conjTranspose_mul_mul_same V).normSq_le 0 1
  simpa only [Matrix.conjTranspose_mul_mul_apply, hcol, Matrix.cons_val_zero,
    Matrix.cons_val_one] using hK

/-- **Cauchy--Schwarz for a positive-semidefinite `RCLike`-valued matrix:** for any positive-
semidefinite matrix `G : Matrix n n 𝕜` and vectors `x, y : n → 𝕜`,
`‖star x ⬝ᵥ (G *ᵥ y)‖ ≤ √(RCLike.re (star x ⬝ᵥ (G *ᵥ x))) * √(RCLike.re (star y ⬝ᵥ (G *ᵥ y)))`. -/
theorem PosSemidef.norm_star_dotProduct_mulVec_le
    {G : Matrix n n 𝕜} (hG : G.PosSemidef) (x y : n → 𝕜) :
    ‖star x ⬝ᵥ (G *ᵥ y)‖ ≤
      √(RCLike.re (star x ⬝ᵥ (G *ᵥ x))) * √(RCLike.re (star y ⬝ᵥ (G *ᵥ y))) := by
  simpa only [RCLike.sqrt_normSq_eq_norm, Real.sqrt_mul (hG.re_dotProduct_nonneg x)] using
    Real.sqrt_le_sqrt (hG.normSq_star_dotProduct_mulVec_le x y)

/-- **Operator norm bound for positive-semidefinite forms when `G₂ * C = Tᴴ * G₁` and
`T * C = c • 1`.** For any matrix `G₁`, positive-semidefinite `G₂`, and
`max 0 (RCLike.re c) ≤ M`, `RCLike.re (star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ)) ≤ M * ‖ξ‖²_{G₂}` for
every `ξ : n → 𝕜`. -/
theorem PosSemidef.re_star_dotProduct_mulVec_le_mul_of_mul_eq_smul_one
    {m : Type*} [Fintype m] [DecidableEq m]
    {G₁ : Matrix m m 𝕜} {G₂ : Matrix n n 𝕜} (hG₂ : G₂.PosSemidef)
    {T : Matrix m n 𝕜} {C : Matrix n m 𝕜} {c : 𝕜} {M : ℝ}
    (hGC : G₂ * C = Tᴴ * G₁) (hTC : T * C = c • 1) (hM : max 0 (RCLike.re c) ≤ M)
    (ξ : n → 𝕜) :
    RCLike.re (star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ)) ≤ M * RCLike.re (star ξ ⬝ᵥ G₂ *ᵥ ξ) := by
  set z : 𝕜 := star (T *ᵥ ξ) ⬝ᵥ G₁ *ᵥ (T *ᵥ ξ)
  set r : ℝ := RCLike.re (star ξ ⬝ᵥ G₂ *ᵥ ξ)
  have hr : 0 ≤ r := hG₂.re_dotProduct_nonneg ξ
  rcases le_or_gt (RCLike.re z) 0 with ht | ht
  · exact ht.trans (mul_nonneg ((le_max_left 0 _).trans hM) hr)
  · have h01 : star ξ ⬝ᵥ G₂ *ᵥ (C *ᵥ (T *ᵥ ξ)) = z :=
      (Matrix.star_mulVec_dotProduct_mulVec_of_conjTranspose_mul_eq hGC.symm ξ (T *ᵥ ξ)).symm
    have h11 : star (C *ᵥ (T *ᵥ ξ)) ⬝ᵥ G₂ *ᵥ (C *ᵥ (T *ᵥ ξ)) = c * star z := by
      rw [hG₂.isHermitian.star_dotProduct_mulVec_eq_mul_conjTranspose_of_mul_eq_smul_one hGC hTC]
      congr 1; symm
      dsimp only [z]; rw [star_dotProduct, star_star, star_mulVec, ← dotProduct_mulVec]
    have him : RCLike.im (c * star z) = 0 := by
      rw [← h11]
      exact hG₂.isHermitian.im_star_dotProduct_mulVec_self _
    have hre_mul : RCLike.re c * RCLike.normSq z = RCLike.re (c * star z) * RCLike.re z := by
      simp only [← starRingEnd_apply, RCLike.mul_im, RCLike.conj_re, RCLike.conj_im] at him
      simp only [← starRingEnd_apply, RCLike.normSq_apply, RCLike.mul_re, RCLike.conj_re,
        RCLike.conj_im]
      linear_combination -RCLike.im z * him
    have hcs := hG₂.normSq_star_dotProduct_mulVec_le ξ (C *ᵥ (T *ᵥ ξ))
    rw [h01, h11] at hcs
    have hnorm_pos : 0 < RCLike.normSq z :=
      RCLike.normSq_pos.mpr fun hz ↦ by simp [hz] at ht
    have hcs' : RCLike.re z * RCLike.normSq z ≤ (RCLike.re c * r) * RCLike.normSq z := by
      nlinarith [mul_le_mul_of_nonneg_left hcs ht.le, hre_mul]
    exact (le_of_mul_le_mul_right hcs' hnorm_pos).trans
      (mul_le_mul_of_nonneg_right ((le_max_right 0 _).trans hM) hr)

/-- A Hermitian matrix `A` is positive semidefinite as soon as `star v ⬝ᵥ (A *ᵥ v) ≥ 0` for every
vector `v` on the affine hyperplane `v i = 1`. This is the matrix form of homogenization: the
quadratic form scales by `conj t * t` with `t = v i`, and the hyperplane `v i = 0` is reached by
continuity. -/
theorem PosSemidef.of_dotProduct_mulVec_nonneg_of_apply_eq_one {A : Matrix n n 𝕜}
    (hA : A.IsHermitian) (i : n) (h : ∀ v : n → 𝕜, v i = 1 → 0 ≤ star v ⬝ᵥ (A *ᵥ v)) :
    A.PosSemidef := by
  classical
  set q : (n → 𝕜) → 𝕜 := fun v ↦ star v ⬝ᵥ (A *ᵥ v)
  -- Off the hyperplane `v i = 0`, `q v = conj t * t * q (t⁻¹ • v)` with `t = v i`.
  have hq (v : n → 𝕜) (hv : v i ≠ 0) : 0 ≤ q v := by
    have hsmul (c : 𝕜) (w : n → 𝕜) : q (c • w) = star c * c * q w := by
      simp only [q, star_smul, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [← smul_inv_smul₀ hv v, hsmul]
    exact mul_nonneg (star_mul_self_nonneg _) (h _ (by simp [inv_mul_cancel₀ hv]))
  refine .of_dotProduct_mulVec_nonneg hA fun v ↦ ?_
  -- On the hyperplane, `q v` is a limit of values off it.
  have hcont : Continuous fun s : 𝕜 ↦ q (Function.update v i s) := by
    simp only [q]
    fun_prop
  have hclosed := isClosed_le (f := fun _ ↦ (0 : 𝕜)) continuous_const hcont
  have hsub : ({0}ᶜ : Set 𝕜) ⊆ {s | 0 ≤ q (Function.update v i s)} := fun s hs ↦
    hq _ (by simpa using hs)
  have := hclosed.closure_subset_iff.2 hsub
  rw [(dense_compl_singleton (0 : 𝕜)).closure_eq] at this
  simpa using this (Set.mem_univ (v i))

end Matrix

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ## Compactness -/

/-- **Positive semidefinite matrices with bounded diagonal.** The real or complex positive
semidefinite matrices whose diagonal entries lie in given compact sets form a compact set. The index
type may be infinite. -/
theorem isCompact_setOf_posSemidef_diag_mem {ι : Type*} {B : ι → Set 𝕜}
    (hB : ∀ i, IsCompact (B i)) :
    IsCompact {M : Matrix ι ι 𝕜 | M.PosSemidef ∧ ∀ i, M i i ∈ B i} := by
  choose D hD using fun i ↦ (hB i).isBounded.exists_norm_le
  have hbox : IsCompact (Set.univ.pi fun i : ι ↦ Set.univ.pi fun j : ι ↦
      Metric.closedBall (0 : 𝕜) √(|D i| * |D j|)) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
  refine hbox.of_isClosed_subset ?_ fun M hM i _ j _ ↦ ?_
  · simp only [Set.ofPred_and, Set.ofPred_forall]
    exact isClosed_setOfPred_posSemidef.inter <| isClosed_iInter fun i ↦
      (hB i).isClosed.preimage (continuous_id.matrix_elem i i)
  · have hle (i : ι) : RCLike.re (M i i) ≤ |D i| :=
      (RCLike.re_le_norm _).trans ((hD i _ (hM.2 i)).trans (le_abs_self _))
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← RCLike.normSq_eq_def']
    exact (hM.1.normSq_le i j).trans <|
      mul_le_mul (hle i) (hle j) (RCLike.nonneg_iff.1 hM.1.diag_nonneg).1 (abs_nonneg _)

/-! ## Bounded positive-semidefinite Hankel sequences -/

/-- **A positive-semidefinite Hankel sequence bounded above does not increase at the first step.**
If `(m, n) ↦ a (m + n)` is positive semidefinite and the real parts of `a` are bounded above by `D`
— the entries are automatically real — then `a 1 ≤ a 0` in the `RCLike` order. Cauchy--Schwarz
alone gives `a n ^ 2 ≤ a 0 * a (2 n)`, and the bound rules out a ratio `a 1 / a 0` greater
than `1`. -/
theorem sub_nonneg_of_posSemidef_hankel {a : ℕ → 𝕜} {D : ℝ}
    (ha : Matrix.PosSemidef fun m n : ℕ => a (m + n)) (hbd : ∀ n, RCLike.re (a n) ≤ D) :
    0 ≤ a 0 - a 1 := by
  have hreal : ∀ n, (starRingEnd 𝕜) (a n) = a n := by
    intro n
    simpa using ha.isHermitian.apply n 0
  have him : ∀ n, RCLike.im (a n) = 0 := fun n => RCLike.conj_eq_iff_im.mp (hreal n)
  set b : ℕ → ℝ := fun n => RCLike.re (a n) with hbdef
  have hnormSq : ∀ n, RCLike.normSq (a n) = b n ^ 2 := by
    intro n
    rw [RCLike.normSq_apply, him n]
    simp [hbdef, sq]
  have hb0 : 0 ≤ b 0 := by
    have h := ha.diag_nonneg (i := 0)
    simpa [hbdef] using (RCLike.nonneg_iff.mp (by simpa using h)).1
  have hsq : ∀ n, b n ^ 2 ≤ b 0 * b (n + n) := by
    intro n
    have h := ha.normSq_le 0 n
    simpa [hnormSq, hbdef] using h
  have hmain : b 1 ≤ b 0 := apply_one_le_apply_zero_of_sq_le_mul hb0 hsq hbd
  rw [RCLike.nonneg_iff]
  constructor
  · simpa [hbdef] using sub_nonneg.mpr hmain
  · simp [him 0, him 1]

end TauCeti
