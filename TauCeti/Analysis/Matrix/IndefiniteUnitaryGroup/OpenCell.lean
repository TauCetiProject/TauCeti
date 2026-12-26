/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.LDU
import TauCeti.Analysis.Matrix.DeterminantBound
import TauCeti.Analysis.Matrix.DeterminantBound.L2OpNorm
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Data.Nat.Factorial.NatCast
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Matrices bounded in the open cell

Let `Z` be a square matrix of size `ϱ + 1` over a seminormed commutative ring, such as `ℝ` or
`ℂ`, with leading principal minors
`D_{ϱ+1} = det Z` and `D_ϱ` (the determinant of the top left block of size `ϱ`). For a real
number `N` the **discriminant** of `Z` is

`g_N(Z) = |D_{ϱ+1}|² - N² |D_ϱ|²`  (`Matrix.gramDisc N Z`).

The **open cell** (`TauCeti.Matrix.besselOpenCell`) is the set of invertible `Z` whose inverse
has last diagonal entry `ξ(Z)` of norm less than `1`; put `ν(Z) = (1 - |ξ(Z)|²) ^ (1/2)`
(`Matrix.openCellNu`). The matrix `Z` is **bounded in the cell by `P`**
(`Matrix.IsBoundedInCell P Z`) if it lies in the open cell and `‖Z‖`, `‖Z⁻¹‖` and `ν(Z)⁻¹` are at
most `P`; here `𝕜` is `RCLike` and matrices carry the `ℓ²` operator norm: these definitions and
results are stated in the scope `Matrix.Norms.L2Operator`, which users must open.

By the cofactor formula `ξ(Z) = D_ϱ / D_{ϱ+1}` (`Matrix.inv_apply_last_last`), so over a normed
field `1 - |ξ(Z)|² = g_1(Z) / |D_{ϱ+1}|²` for invertible `Z`
(`Matrix.openCellNu_eq_sqrt_gramDisc_div`): a matrix lies in the open cell exactly when
`g_1(Z) > 0` (`TauCeti.Matrix.mem_besselOpenCell_iff_gramDisc_pos`), so the open cell is open
(`TauCeti.Matrix.isOpen_besselOpenCell`), and `ν` is positive there (`Matrix.openCellNu_pos`).
Bounds on the matrix size and a lower bound for `g_1(Z)` control `‖Z‖`, `‖Z⁻¹‖` and `ν(Z)⁻¹`.
The determinant and the corner minor have separate Lipschitz constants on an operator-norm ball
of any radius (`Matrix.abs_gramDisc_sub_le_l2_opNorm`). This lets the cell bounds persist on a
small ball around `Z`.

## Main definitions

* `Matrix.gramDisc N Z`: the discriminant `|det Z|² - N² |D_ϱ|²`.
* `TauCeti.Matrix.besselOpenCell 𝕜 ϱ`: the open cell.
* `Matrix.openCellNu Z`: the number `ν(Z) = (1 - |ξ(Z)|²) ^ (1/2)`.
* `Matrix.IsBoundedInCell P Z`: `Z` is bounded in the cell by `P`.

## Main results

* `TauCeti.Matrix.mem_besselOpenCell_iff_gramDisc_pos`, `TauCeti.Matrix.isOpen_besselOpenCell`,
  `Matrix.openCellNu_pos` and `Matrix.openCellNu_eq_sqrt_gramDisc_div`: the open cell and `ν`
  through the discriminant.
* `TauCeti.Matrix.conjTranspose_mem_besselOpenCell_iff`: the open cell is stable under `ᴴ`.
* `Matrix.gramDisc_le_pow_of_norm_apply_le`: if `ϱ + 1 ≤ M` and the entries of `Z` have norm at
  most `M²`, then `g_N(Z) ≤ M ^ (6 (ϱ + 1))`.
* `Matrix.isBoundedInCell_of_inv_le_gramDisc`: if `ϱ + 1 ≤ M`, the entries of `Z` have norm at
  most `M²` and `g_1(Z) ≥ M⁻¹`, then `Z` is bounded in the cell by every `T ≥ M ^ (8 (ϱ + 1))`.
* `Matrix.gramDisc_div_two_le_and_isBoundedInCell`: if moreover `M ≥ 2` and
  `P ≥ M ^ (9 (ϱ + 1))`, every `Z'` with `‖Z' - Z‖ ≤ P⁻⁶` has `g_1(Z') ≥ g_1(Z) / 2` and is bounded
  in the cell by `P`.

## References

The open cell and these bounds are used in the analysis of Bessel functions on `U(p, q)` near
the big cell. The statements follow the formal proof in the folder `grh` of
https://github.com/lsernau/grh-lean at commit 72fead102f663d5c7a407964a13dc0cf9d977207, file
`New/Spanning/Bessel/OpenCellBound.lean`, declarations
`New.RealPlace.isBoundedInCell_of_inv_le_gramDiscReal` and
`New.RealPlace.gramDiscReal_div_two_le_and_isBoundedInCell`. The normalized discriminant,
its factorization and the cell characterization follow `New.RealPlace.gramDiscReal` (defined in
`New/Spanning/Bessel/Basic.lean`), `New.RealPlace.gramDiscReal_eq_norm_det_sq_mul` and
`New.RealPlace.mem_openCell_iff` at the same revision. The upper bound for the discriminant is
adapted from `New.gramDiscReal_le_pow` in `src/New/Spanning/Bessel/OpenCellBound.lean` of
leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, Apache 2.0, at commit bc0e48a9c6),
which descends from grh-lean (Copyright 2026 Anthropic, PBC).
-/

public section

noncomputable section

open Fin Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 : Type*} {ϱ : ℕ}

/-! ### Definitions -/

section SeminormedCommRing

variable [SeminormedCommRing 𝕜]

/-- The **discriminant** `g_N(Z) = |D_{ϱ+1}|² - N² |D_ϱ|²` of a square matrix `Z` of size
`ϱ + 1`, where `D_{ϱ+1} = det Z` and `D_ϱ` is the leading principal minor of order `ϱ`. -/
def gramDisc (N : ℝ) (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜) : ℝ :=
  ‖Z.det‖ ^ 2 - N ^ 2 * ‖(Z.submatrix castSucc castSucc).det‖ ^ 2

/-- Unfolding lemma for `Matrix.gramDisc`. -/
theorem gramDisc_def (N : ℝ) (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜) :
    gramDisc N Z = ‖Z.det‖ ^ 2 - N ^ 2 * ‖(Z.submatrix castSucc castSucc).det‖ ^ 2 :=
  (rfl)

/-- Left lower and right upper unitriangular multiplication preserve the frame discriminant. -/
theorem gramDisc_mul_mul_of_blockUnitriangular
    (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜) (N : ℝ)
    {L U : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜}
    (hL : L.BlockUnitriangular OrderDual.toDual) (hU : U.BlockUnitriangular id) :
    gramDisc N (L * Z * U) = gramDisc N Z := by
  have hfull : (L * Z * U).det = Z.det := by
    simpa only [Fin.castLE_rfl, submatrix_id_id] using
      det_submatrix_castLE_mul_mul (M := Z) hL hU (Nat.le_refl (ϱ + 1))
  have hcorner : ((L * Z * U).submatrix castSucc castSucc).det =
      (Z.submatrix castSucc castSucc).det :=
    det_submatrix_castLE_mul_mul hL hU (Nat.le_succ ϱ)
  simp only [gramDisc_def, hfull, hcorner]

/-- The number `ν(Z) = (1 - |ξ(Z)|²) ^ (1/2)`, where `ξ(Z)` is the last diagonal entry of `Z⁻¹`.
It is positive on the open cell. -/
def openCellNu (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜) : ℝ :=
  √(1 - ‖Z⁻¹ (last ϱ) (last ϱ)‖ ^ 2)

/-- Unfolding lemma for `Matrix.openCellNu`. -/
theorem openCellNu_def (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜) :
    openCellNu Z = √(1 - ‖Z⁻¹ (last ϱ) (last ϱ)‖ ^ 2) :=
  (rfl)

/-- The discriminant is invariant under conjugate transposition. -/
@[simp] theorem gramDisc_conjTranspose [StarRing 𝕜] [NormedStarGroup 𝕜] (N : ℝ)
    (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜) : gramDisc N Zᴴ = gramDisc N Z := by
  simp only [gramDisc_def, det_conjTranspose, ← conjTranspose_submatrix, norm_star]

end SeminormedCommRing

end Matrix

/-! ### The open cell and the discriminant -/

namespace TauCeti.Matrix

open _root_.Matrix

variable {𝕜 : Type*} {ϱ : ℕ}

section SeminormedCommRing

variable [SeminormedCommRing 𝕜]

variable (𝕜 ϱ) in
/-- The **open cell** of the Bessel analysis: the invertible square matrices of size `ϱ + 1`
whose inverse has last diagonal entry of norm less than `1`. -/
def besselOpenCell : Set (Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜) :=
  {Z | IsUnit Z ∧ ‖Z⁻¹ (last ϱ) (last ϱ)‖ < 1}

/-- Membership in the open cell, unfolded. -/
theorem mem_besselOpenCell_iff {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜} :
    Z ∈ besselOpenCell 𝕜 ϱ ↔ IsUnit Z ∧ ‖Z⁻¹ (last ϱ) (last ϱ)‖ < 1 :=
  (Iff.rfl)

/-- The open cell is stable under conjugate transposition. -/
theorem conjTranspose_mem_besselOpenCell_iff
    [StarRing 𝕜] [NormedStarGroup 𝕜] {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜} :
    Zᴴ ∈ besselOpenCell 𝕜 ϱ ↔ Z ∈ besselOpenCell 𝕜 ϱ := by
  rw [mem_besselOpenCell_iff, mem_besselOpenCell_iff, ← star_eq_conjTranspose, isUnit_star,
    star_eq_conjTranspose, ← conjTranspose_nonsing_inv, conjTranspose_apply, norm_star]

end SeminormedCommRing

section NormedField

variable [NormedField 𝕜]

/-- A matrix lies in the open cell exactly when its discriminant `g_1(Z)` is positive. -/
@[simp]
theorem mem_besselOpenCell_iff_gramDisc_pos {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜} :
    Z ∈ besselOpenCell 𝕜 ϱ ↔ 0 < gramDisc 1 Z := by
  rw [mem_besselOpenCell_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, inv_apply_last_last,
    Ring.inverse_eq_inv', ← div_eq_inv_mul, norm_div, gramDisc_def, one_pow, one_mul, sub_pos]
  constructor
  · rintro ⟨hD, h⟩
    exact pow_lt_pow_left₀ ((div_lt_one (norm_pos_iff.2 hD)).1 h) (norm_nonneg _) two_ne_zero
  · intro h
    have hlt := lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
    have hD : 0 < ‖Z.det‖ := (norm_nonneg _).trans_lt hlt
    exact ⟨norm_pos_iff.1 hD, (div_lt_one hD).2 hlt⟩

/-- The open cell is open. -/
theorem isOpen_besselOpenCell : IsOpen (besselOpenCell 𝕜 ϱ) := by
  have hg : Continuous fun Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜 ↦ gramDisc 1 Z := by
    simp only [gramDisc_def]
    exact (continuous_id.matrix_det.norm.pow 2).sub (continuous_const.mul
      ((continuous_id.matrix_submatrix _ _).matrix_det.norm.pow 2))
  have hcell : besselOpenCell 𝕜 ϱ = (fun Z ↦ gramDisc 1 Z) ⁻¹' Set.Ioi 0 :=
    Set.ext fun _ ↦ mem_besselOpenCell_iff_gramDisc_pos
  rw [hcell]
  exact isOpen_Ioi.preimage hg

/-- On the open cell, `det Z * star (det Z) - D * star D ≠ 0`, where `D` is the leading principal
minor of order `ϱ`: the two products have norms `‖det Z‖²` and `‖D‖²`, and `g_1(Z) > 0`. -/
theorem det_mul_star_sub_ne_zero_of_mem_besselOpenCell [StarAddMonoid 𝕜] [NormedStarGroup 𝕜]
    {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜} (hZ : Z ∈ besselOpenCell 𝕜 ϱ) :
    Z.det * star Z.det - (Z.submatrix castSucc castSucc).det *
      star (Z.submatrix castSucc castSucc).det ≠ 0 := by
  intro h0
  have h := (mem_besselOpenCell_iff_gramDisc_pos.1 hZ).trans_eq (gramDisc_def 1 Z)
  have h' := congrArg norm (sub_eq_zero.1 h0)
  simp only [norm_mul, norm_star] at h'
  rw [one_pow, one_mul, sq, sq, h', sub_self] at h
  exact lt_irrefl 0 h

end NormedField

end TauCeti.Matrix

open TauCeti.Matrix (besselOpenCell mem_besselOpenCell_iff mem_besselOpenCell_iff_gramDisc_pos)

namespace Matrix

variable {𝕜 : Type*} {ϱ : ℕ}

/-! ### The number `ν` and bounded matrices -/

/-- `ν(Z)` is positive on the open cell. -/
theorem openCellNu_pos [SeminormedCommRing 𝕜] {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜}
    (hZ : Z ∈ besselOpenCell 𝕜 ϱ) : 0 < openCellNu Z := by
  rw [openCellNu_def, Real.sqrt_pos, sub_pos]
  exact pow_lt_one₀ (norm_nonneg _) (mem_besselOpenCell_iff.1 hZ).2 two_ne_zero

section NormedField

variable [NormedField 𝕜]

/-- For a nonsingular `Z`, `g_N(Z) = ‖det Z‖² (1 - N² ‖ξ(Z)‖²)`, where `ξ(Z)` is the last
diagonal entry of `Z⁻¹`. -/
theorem gramDisc_eq_norm_det_sq_mul (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜) (N : ℝ)
    (hZ : Z.det ≠ 0) :
    gramDisc N Z = ‖Z.det‖ ^ 2 * (1 - N ^ 2 * ‖Z⁻¹ (last ϱ) (last ϱ)‖ ^ 2) := by
  rw [gramDisc_def, inv_apply_last_last, Ring.inverse_eq_inv', ← div_eq_inv_mul, norm_div]
  field_simp [norm_ne_zero_iff.mpr hZ]

/-- For an invertible `Z`, `ν(Z) = g_1(Z) ^ (1/2) / |det Z|`, where `ν(Z)` is the square root
of one minus the squared norm of the last diagonal entry of `Z⁻¹`. -/
theorem openCellNu_eq_sqrt_gramDisc_div {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜}
    (hZ : IsUnit Z) : openCellNu Z = √(gramDisc 1 Z) / ‖Z.det‖ := by
  have hdet := ((isUnit_iff_isUnit_det Z).1 hZ).ne_zero
  have hD := norm_ne_zero_iff.mpr hdet
  rw [Z.gramDisc_eq_norm_det_sq_mul 1 hdet, one_pow, one_mul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_comm, mul_div_cancel_right₀ _ hD,
    openCellNu_def]

end NormedField

variable [RCLike 𝕜]

/-- `Z` is **bounded in the cell by `P`**: it lies in the open cell, and its `ℓ²` operator norm,
that of its inverse, and `ν(Z)⁻¹` are at most `P`. -/
def IsBoundedInCell (P : ℝ) (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜) : Prop :=
  Z ∈ besselOpenCell 𝕜 ϱ ∧ ‖Z‖ ≤ P ∧ ‖Z⁻¹‖ ≤ P ∧ (openCellNu Z)⁻¹ ≤ P

/-- Unfolding lemma for `Matrix.IsBoundedInCell`. -/
theorem isBoundedInCell_iff {P : ℝ} {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜} :
    IsBoundedInCell P Z ↔ Z ∈ besselOpenCell 𝕜 ϱ ∧ ‖Z‖ ≤ P ∧ ‖Z⁻¹‖ ≤ P ∧ (openCellNu Z)⁻¹ ≤ P :=
  (Iff.rfl)

/-! ### Bounds from the entries and the discriminant -/

/-- **Upper bound for the discriminant.** If `ϱ + 1 ≤ M` and the entries of `Z` have norm at most
`M²`, then `g_N(Z) ≤ M ^ (6 (ϱ + 1))` for every `N`. -/
theorem gramDisc_le_pow_of_norm_apply_le {R : Type*} [SeminormedCommRing R] (N : ℝ)
    {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) R} {M : ℝ} (hM : (ϱ + 1 : ℝ) ≤ M)
    (hZ : ∀ i j, ‖Z i j‖ ≤ M ^ 2) : gramDisc N Z ≤ M ^ (6 * (ϱ + 1)) := by
  have hfac : ((ϱ + 1).factorial : ℝ) ≤ M ^ (ϱ + 1) :=
    Nat.cast_factorial_le_pow_of_le (by push_cast; exact hM)
  have hdet : ‖Z.det‖ ≤ M ^ (3 * (ϱ + 1)) := by
    calc ‖Z.det‖ ≤ (ϱ + 1).factorial * (M ^ 2) ^ (ϱ + 1) := by
          simpa only [Fintype.card_fin] using norm_det_le_factorial_mul_pow_of_nonempty hZ
      _ ≤ M ^ (ϱ + 1) * (M ^ 2) ^ (ϱ + 1) := by gcongr
      _ = M ^ (3 * (ϱ + 1)) := by ring
  calc gramDisc N Z ≤ ‖Z.det‖ ^ 2 := by
        rw [gramDisc_def]
        exact sub_le_self _ (by positivity)
    _ ≤ (M ^ (3 * (ϱ + 1))) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdet 2
    _ = M ^ (6 * (ϱ + 1)) := by ring

/-- On the open cell the inverse operator norm is at most the `(ϱ + 1)`-dimensional
matrix norm to the power `ϱ`, divided by the square root of the normalized discriminant. -/
theorem norm_inv_le_of_gramDisc_pos (Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜)
    (hZ : 0 < gramDisc 1 Z) : ‖Z⁻¹‖ ≤ ‖Z‖ ^ ϱ / √(gramDisc 1 Z) := by
  have hdetBound : √(gramDisc 1 Z) ≤ ‖Z.det‖ := by
    rw [Real.sqrt_le_left (norm_nonneg _), gramDisc_def]
    exact sub_le_self _ (by positivity)
  simpa only [Fintype.card_fin, Nat.add_sub_cancel] using
    Z.l2_opNorm_inv_le_of_le_norm_det (Real.sqrt_pos.2 hZ) hdetBound

/-- The discriminant is Lipschitz on the zero-centered closed Euclidean operator-norm ball of
radius `R`. Its constant is the sum of the full determinant and weighted corner constants. -/
theorem abs_gramDisc_sub_le_l2_opNorm (N : ℝ)
    {A B : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜}
    {R : ℝ} (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R) :
    |gramDisc N A - gramDisc N B| ≤
      (2 * (ϱ + 1 : ℝ) * R ^ (ϱ + (ϱ + 1)) + N ^ 2 * (2 * ϱ * R ^ (ϱ - 1 + ϱ))) * ‖A - B‖ := by
  have hsub (X : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜) :
      ‖X.submatrix castSucc castSucc‖ ≤ ‖X‖ :=
    l2_opNorm_submatrix_le X (castSucc_injective ϱ) (castSucc_injective ϱ)
  have hdiff : ‖(A.submatrix castSucc castSucc) - (B.submatrix castSucc castSucc)‖ ≤ ‖A - B‖ := by
    simpa only [submatrix_sub, Pi.sub_apply] using hsub (A - B)
  have hfull := abs_norm_det_sq_sub_le_l2_opNorm hA hB
  have hcorner := abs_norm_det_sq_sub_le_l2_opNorm ((hsub A).trans hA) ((hsub B).trans hB)
  simp only [Fintype.card_fin, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, mul_assoc,
    ← pow_add] at hfull hcorner
  have hR := (norm_nonneg A).trans hA
  rw [gramDisc_def, gramDisc_def, sub_sub_sub_comm, ← mul_sub, add_mul, mul_assoc (N ^ 2)]
  refine (abs_sub _ _).trans (add_le_add (by simpa only [mul_assoc] using hfull) ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg N)]
  refine mul_le_mul_of_nonneg_left (hcorner.trans ?_) (sq_nonneg N)
  simp only [mul_assoc]
  gcongr

/-- For `R ≥ 1` the normalized discriminant is Lipschitz on the closed operator-norm ball of
radius `R` with constant `4 * (ϱ + 1) * R ^ (2 * (ϱ + 1))`. -/
private theorem abs_gramDisc_one_sub_le_of_one_le {A B : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜}
    {R : ℝ} (hR : 1 ≤ R) (hA : ‖A‖ ≤ R) (hB : ‖B‖ ≤ R) :
    |gramDisc 1 A - gramDisc 1 B| ≤ 4 * (ϱ + 1 : ℝ) * R ^ (2 * (ϱ + 1)) * ‖A - B‖ := by
  refine (abs_gramDisc_sub_le_l2_opNorm 1 hA hB).trans ?_
  rw [one_pow, one_mul]
  calc
    _ ≤ (2 * (ϱ + 1 : ℝ) * R ^ (2 * (ϱ + 1)) + 2 * (ϱ + 1 : ℝ) * R ^ (2 * (ϱ + 1))) *
        ‖A - B‖ := by
      gcongr
      · omega
      · exact le_add_of_nonneg_right zero_le_one
      · omega
    _ = _ := by ring

/-- Convert the entrywise bound at scale `M` into an operator-norm bound. -/
private theorem l2_opNorm_le_cube_of_norm_apply_le {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜}
    {M : ℝ} (hM : (ϱ + 1 : ℝ) ≤ M) (hZ : ∀ i j, ‖Z i j‖ ≤ M ^ 2) : ‖Z‖ ≤ M ^ 3 := by
  calc
    ‖Z‖ ≤ (ϱ + 1 : ℝ) * M ^ 2 := by
      simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
        l2_opNorm_le_card_mul_of_norm_apply_le hZ
    _ ≤ M ^ 3 := by rw [pow_succ' M 2]; gcongr

/-- Convert an operator-norm bound and a discriminant margin into uniform bounds in the cell. -/
private theorem isBoundedInCell_of_norm_le {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜} {M : ℝ}
    (hM : 1 ≤ M) (hZ : ‖Z‖ ≤ M ^ 4) (hg : (M ^ 2)⁻¹ ≤ gramDisc 1 Z) :
    IsBoundedInCell (M ^ (8 * (ϱ + 1))) Z := by
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hpos : 0 < gramDisc 1 Z := (by positivity : 0 < (M ^ 2)⁻¹).trans_le hg
  have hcell := mem_besselOpenCell_iff_gramDisc_pos.2 hpos
  have hs : (√(gramDisc 1 Z))⁻¹ ≤ M := by
    have h := Real.sqrt_le_sqrt hg
    rw [Real.sqrt_inv, Real.sqrt_sq hM₀.le] at h
    exact (inv_le_comm₀ hM₀ (Real.sqrt_pos.2 hpos)).1 h
  have hpow (j : ℕ) : ‖Z‖ ^ j ≤ M ^ (4 * j) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hZ _
  refine ⟨hcell, hZ.trans (pow_le_pow_right₀ hM (by omega)), ?_, ?_⟩
  · calc
      ‖Z⁻¹‖ ≤ ‖Z‖ ^ ϱ * (√(gramDisc 1 Z))⁻¹ := by
        simpa only [div_eq_mul_inv] using Z.norm_inv_le_of_gramDisc_pos hpos
      _ ≤ M ^ (4 * ϱ) * M := by gcongr; exact hpow _
      _ ≤ M ^ (8 * (ϱ + 1)) := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hM (by omega)
  · rw [openCellNu_eq_sqrt_gramDisc_div (mem_besselOpenCell_iff.1 hcell).1, inv_div, div_eq_mul_inv]
    calc
      _ ≤ M ^ (4 * (ϱ + 1)) * M := by
        gcongr
        exact Z.norm_det_le_l2_opNorm_pow.trans
          (by simpa only [Fintype.card_fin] using hpow (ϱ + 1))
      _ ≤ M ^ (8 * (ϱ + 1)) := by
        rw [← pow_succ]
        exact pow_le_pow_right₀ hM (by omega)

/-- **Bounded in the cell.** If `ϱ + 1 ≤ M`, the entries of `Z` have norm at most `M²` and
`g_1(Z) ≥ M⁻¹`, then `Z` is bounded in the cell by every `T ≥ M ^ (8 (ϱ + 1))`. -/
theorem isBoundedInCell_of_inv_le_gramDisc {Z : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜}
    {M T : ℝ} (hn : ϱ + 1 ≤ M) (hZ : ∀ i j, ‖Z i j‖ ≤ M ^ 2) (hg : M⁻¹ ≤ gramDisc 1 Z)
    (hT : M ^ (8 * (ϱ + 1)) ≤ T) : IsBoundedInCell T Z := by
  have hM : 1 ≤ M := by linarith [(Nat.cast_nonneg ϱ : (0 : ℝ) ≤ ϱ)]
  have hnorm := (l2_opNorm_le_cube_of_norm_apply_le hn hZ).trans
    (pow_le_pow_right₀ hM (by decide : 3 ≤ 4))
  have hdisc := (inv_anti₀ (by positivity) (le_self_pow₀ hM two_ne_zero)).trans hg
  obtain ⟨hc, h₁, h₂, h₃⟩ := isBoundedInCell_of_norm_le hM hnorm hdisc
  exact ⟨hc, h₁.trans hT, h₂.trans hT, h₃.trans hT⟩

/-- At the chosen scale the discriminant loss on the small operator-norm ball is at most
`M⁻¹ / 2`, using radius `M ^ 4` for the enclosing zero-centered ball. -/
private theorem gramDisc_perturbation_loss {Z Z' : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜} {M P : ℝ}
    (hM : (ϱ + 1 : ℝ) ≤ M) (hM₂ : 2 ≤ M) (hP : M ^ (9 * (ϱ + 1)) ≤ P)
    (hZ : ‖Z‖ ≤ M ^ 4) (hZ' : ‖Z'‖ ≤ M ^ 4) (hd : ‖Z' - Z‖ ≤ (P ^ 6)⁻¹) :
    |gramDisc 1 Z' - gramDisc 1 Z| ≤ M⁻¹ / 2 := by
  have hM₁ : 1 ≤ M := by linarith
  have hP₁ : 1 ≤ P := (one_le_pow₀ hM₁).trans hP
  have hscale : 8 * M ^ (8 * (ϱ + 1) + 2) ≤ P ^ 6 := by
    calc
      _ ≤ M ^ 3 * M ^ (8 * (ϱ + 1) + 2) := by
        gcongr
        exact (by norm_num : (8 : ℝ) = 2 ^ 3).le.trans (by gcongr)
      _ ≤ (M ^ (9 * (ϱ + 1))) ^ 6 := by
        rw [← pow_add, ← pow_mul]
        exact pow_le_pow_right₀ hM₁ (by omega)
      _ ≤ _ := by gcongr
  refine (abs_gramDisc_one_sub_le_of_one_le (one_le_pow₀ hM₁) hZ' hZ).trans ?_
  have hexp : 4 * (2 * (ϱ + 1)) = 8 * (ϱ + 1) := by omega
  rw [← pow_mul, hexp]
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_
  rw [← div_eq_mul_inv, ← one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity),
    one_mul]
  calc
    _ ≤ (4 * M * M ^ (8 * (ϱ + 1))) * (M * 2) := by gcongr
    _ = 8 * M ^ (8 * (ϱ + 1) + 2) := by rw [pow_add]; ring
    _ ≤ _ := hscale

/-- **Bounded in the cell near `Z`.** If the entries of `Z` have norm at most `M²`,
`g_1(Z) ≥ M⁻¹`, `M ≥ max 2 (ϱ + 1)` and `P ≥ M ^ (9 (ϱ + 1))`, then every `Z'` with
`‖Z' - Z‖ ≤ P⁻⁶` has `g_1(Z') ≥ g_1(Z) / 2` and is bounded in the cell by `P`. -/
theorem gramDisc_div_two_le_and_isBoundedInCell {Z Z' : Matrix (Fin (ϱ + 1)) (Fin (ϱ + 1)) 𝕜}
    {M P : ℝ} (hZ : ∀ i j, ‖Z i j‖ ≤ M ^ 2) (hg : M⁻¹ ≤ gramDisc 1 Z)
    (hM : (ϱ + 1 : ℝ) ≤ M) (hM₂ : 2 ≤ M)
    (hP : M ^ (9 * (ϱ + 1)) ≤ P) (hZ' : ‖Z' - Z‖ ≤ (P ^ 6)⁻¹) :
    gramDisc 1 Z / 2 ≤ gramDisc 1 Z' ∧ IsBoundedInCell P Z' := by
  have hM₁ : 1 ≤ M := by linarith
  have hP₁ : 1 ≤ P := (one_le_pow₀ hM₁).trans hP
  have hZ₃ := l2_opNorm_le_cube_of_norm_apply_le hM hZ
  have hZ₄ := hZ₃.trans (pow_le_pow_right₀ hM₁ (by decide : 3 ≤ 4))
  have hZ'₄ : ‖Z'‖ ≤ M ^ 4 := calc
    ‖Z'‖ ≤ ‖Z' - Z‖ + ‖Z‖ := by simpa only [sub_add_cancel] using norm_add_le (Z' - Z) Z
    _ ≤ 1 + M ^ 3 := add_le_add (hZ'.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hP₁))) hZ₃
    _ ≤ 2 * M ^ 3 := by linarith [one_le_pow₀ hM₁ (n := 3)]
    _ ≤ M ^ 4 := by rw [pow_succ' M 3]; gcongr
  have hdelta := gramDisc_perturbation_loss hM hM₂ hP hZ₄ hZ'₄ hZ'
  have hhalf : gramDisc 1 Z / 2 ≤ gramDisc 1 Z' := by
    linarith [(abs_le.mp hdelta).1]
  have hdisc : (M ^ 2)⁻¹ ≤ gramDisc 1 Z' := calc
    _ ≤ M⁻¹ / 2 := by
      rw [← one_div M, div_div, one_div]
      apply inv_anti₀ (by positivity)
      rw [pow_two]
      gcongr
    _ ≤ gramDisc 1 Z / 2 := by gcongr
    _ ≤ _ := hhalf
  have htarget : M ^ (8 * (ϱ + 1)) ≤ P := (pow_le_pow_right₀ hM₁ (by omega)).trans hP
  obtain ⟨hc, h₁, h₂, h₃⟩ := isBoundedInCell_of_norm_le hM₁ hZ'₄ hdisc
  exact ⟨hhalf, hc, h₁.trans htarget, h₂.trans htarget, h₃.trans htarget⟩

end Matrix
