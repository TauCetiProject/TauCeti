/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.LinearAlgebra.Matrix.PosDef.Basic
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Cauchy-Schwarz type inequalities for positive (semi)definite matrices

Mathlib's `Matrix.PosDef.star_dotProduct_mulVec_mul_le` is the Cauchy-Schwarz inequality
`star (x* A y) * (x* A y) ≤ (x* A x) * (y* A y)` for a positive definite matrix `A`. This file
proves that the inequality is strict when `x` and `y` are linearly independent, and that for a
positive semidefinite `B` the pulled-back form `Cᴴ * B * C` of a vector `ζ` is bounded by the form
`B` of every vector `v` whose `B`-pairings against the columns of `C` agree with those of `C ζ`.

For a positive definite `S` over an ordered field, such as `ℝ` or `ℚ`, applying the inequality
to `x` and `S⁻¹ *ᵥ y` bounds the squared dot product `(x ⬝ᵥ y) ^ 2` by
`(x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S⁻¹ *ᵥ y)`; when `y ≠ 0`, equality holds exactly on the multiples of
`S⁻¹ *ᵥ y`. This computes the largest value of the generalised Rayleigh
quotient `(x ⬝ᵥ y) ^ 2 / (x ⬝ᵥ S *ᵥ x)` of a rank-one form, as in Fisher's linear discriminant.

## Main statements

* `Matrix.PosDef.star_dotProduct_mulVec_mul_lt`: the strict Cauchy-Schwarz inequality for
  linearly independent vectors.
* `Matrix.PosDef.dotProduct_sq_le_mul_inv`: `(x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S⁻¹ *ᵥ y)`.
* `Matrix.PosDef.dotProduct_sq_eq_mul_inv_iff`: equality holds exactly when `x` is a multiple
  of `S⁻¹ *ᵥ y`, for `y ≠ 0`.
* `Matrix.PosSemidef.star_dotProduct_conjTranspose_mul_mul_mulVec_le`: if
  `Cᴴ *ᵥ (B *ᵥ v) = (Cᴴ * B * C) *ᵥ ζ`, then `ζ* (Cᴴ * B * C) ζ ≤ v* B v`.
* `Matrix.PosSemidef.norm_star_dotProduct_mulVec_le`: Cauchy–Schwarz for a positive semidefinite
  complex matrix, `‖x* A y‖ ≤ √(x* A x).re * √(y* A y).re`.
-/

public section

namespace Matrix.PosDef

section OrderedRing

variable {n R : Type*} [Fintype n] [CommRing R] [PartialOrder R] [StarRing R]
  [IsOrderedAddMonoid R] [PosMulReflectLT R] [Nontrivial R]

/-- The **strict Cauchy-Schwarz inequality** for a positive definite matrix: for linearly
independent `x` and `y`, `star (x* A y) * (x* A y) < (x* A x) * (y* A y)`. -/
theorem star_dotProduct_mulVec_mul_lt {A : Matrix n n R} (hA : A.PosDef) {x y : n → R}
    (hxy : LinearIndependent R ![x, y]) :
    star (star x ⬝ᵥ A *ᵥ y) * (star x ⬝ᵥ A *ᵥ y) <
      (star x ⬝ᵥ A *ᵥ x) * (star y ⬝ᵥ A *ᵥ y) := by
  -- `z = (y* A y) • x - star (x* A y) • y` is not zero by the linear independence, and
  -- `0 < z* A z = (y* A y) * ((x* A x) * (y* A y) - star (x* A y) * (x* A y))`
  have hy : y ≠ 0 := by simpa using hxy.ne_zero 1
  have hyy := hA.dotProduct_mulVec_pos hy
  have hz : (star y ⬝ᵥ A *ᵥ y) • x - star (star x ⬝ᵥ A *ᵥ y) • y ≠ 0 := fun h ↦
    hyy.ne' (LinearIndependent.pair_iff.1 hxy _ _ (by rwa [neg_smul, ← sub_eq_add_neg])).1
  refine lt_of_mul_lt_mul_left (sub_pos.mp ((hA.dotProduct_mulVec_pos hz).trans_eq ?_)) hyy.le
  simp only [hA.isHermitian.star_dotProduct_mulVec_comm, star_sub, star_smul, mulVec_sub,
    mulVec_smul, dotProduct_sub, dotProduct_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

end OrderedRing

section Field

variable {n K : Type*} [Fintype n] [DecidableEq n] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K] [StarRing K] {S : Matrix n n K}

/-- The **Cauchy-Schwarz inequality with the inverse matrix**: for a positive definite `S` over
an ordered field, `(x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S⁻¹ *ᵥ y)`. It is the Cauchy-Schwarz
inequality in the inner product given by `S`, applied to `x` and `S⁻¹ *ᵥ y`. -/
theorem dotProduct_sq_le_mul_inv (hS : S.PosDef) (x y : n → K) :
    (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S⁻¹ *ᵥ y) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · simp [dotProduct, Finset.univ_eq_empty]
  have := hS.trivialStar
  have h := hS.star_dotProduct_mulVec_mul_le x (S⁻¹ *ᵥ y)
  simp only [star_trivial,
    mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det S).mp hS.isUnit)] at h
  rwa [dotProduct_comm (S⁻¹ *ᵥ y) y, ← sq] at h

/-- **Equality in the Cauchy-Schwarz inequality with the inverse matrix**: for a positive
definite `S` over an ordered field and `y ≠ 0`,
`(x ⬝ᵥ y) ^ 2 = (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S⁻¹ *ᵥ y)` exactly when `x` is a multiple of `S⁻¹ *ᵥ y`. -/
theorem dotProduct_sq_eq_mul_inv_iff (hS : S.PosDef) (x : n → K) {y : n → K} (hy : y ≠ 0) :
    (x ⬝ᵥ y) ^ 2 = (x ⬝ᵥ S *ᵥ x) * (y ⬝ᵥ S⁻¹ *ᵥ y) ↔ ∃ c : K, x = c • (S⁻¹ *ᵥ y) := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact absurd (Subsingleton.elim y 0) hy
  have := hS.trivialStar
  have hSu := mulVec_nonsing_inv_mulVec ((isUnit_iff_isUnit_det S).mp hS.isUnit) y
  constructor
  · intro h
    by_contra hx
    simp only [not_exists] at hx
    have hu : S⁻¹ *ᵥ y ≠ 0 := fun h0 ↦ hy (by rw [← hSu, h0, mulVec_zero])
    have hind : LinearIndependent K ![x, S⁻¹ *ᵥ y] :=
      linearIndependent_fin2.mpr ⟨hu, fun a h ↦ hx a h.symm⟩
    have hlt := hS.star_dotProduct_mulVec_mul_lt hind
    simp only [star_trivial, hSu] at hlt
    rw [dotProduct_comm (S⁻¹ *ᵥ y) y, ← sq] at hlt
    exact hlt.ne h
  · rintro ⟨c, rfl⟩
    simp only [mulVec_smul, hSu, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm y]
    ring

end Field

end Matrix.PosDef

namespace Matrix.PosSemidef

/-- **The orthogonal projection does not increase a positive semidefinite form.** If `B` is
positive semidefinite and `Cᴴ *ᵥ (B *ᵥ v) = (Cᴴ * B * C) *ᵥ ζ`, i.e. `C ζ` is a `B`-orthogonal
projection of `v` onto the column space of `C`, then `ζ* (Cᴴ * B * C) ζ ≤ v* B v`. -/
theorem star_dotProduct_conjTranspose_mul_mul_mulVec_le {m n R : Type*} [Fintype m] [Fintype n]
    [Ring R] [PartialOrder R] [StarRing R] [IsOrderedAddMonoid R] {B : Matrix m m R}
    (hB : B.PosSemidef) (C : Matrix m n R) {v : m → R} {ζ : n → R}
    (h : Cᴴ *ᵥ (B *ᵥ v) = (Cᴴ * B * C) *ᵥ ζ) :
    star ζ ⬝ᵥ (Cᴴ * B * C) *ᵥ ζ ≤ star v ⬝ᵥ B *ᵥ v := by
  -- Expand `0 ≤ (v - C ζ)* B (v - C ζ)`: the three terms involving `C ζ` all equal
  -- `ζ* (Cᴴ * B * C) ζ`.
  have hcross : star (C *ᵥ ζ) ⬝ᵥ B *ᵥ v = star ζ ⬝ᵥ (Cᴴ * B * C) *ᵥ ζ := by
    rw [star_mulVec_dotProduct, h]
  have hcross' : star v ⬝ᵥ B *ᵥ (C *ᵥ ζ) = star ζ ⬝ᵥ (Cᴴ * B * C) *ᵥ ζ := by
    rw [← hB.isHermitian.star_dotProduct_mulVec_comm, hcross,
      (isHermitian_conjTranspose_mul_mul C hB.isHermitian).star_dotProduct_mulVec_comm]
  have hsq : star (C *ᵥ ζ) ⬝ᵥ B *ᵥ (C *ᵥ ζ) = star ζ ⬝ᵥ (Cᴴ * B * C) *ᵥ ζ :=
    (star_dotProduct_conjTranspose_mul_mul_mulVec C B C ζ ζ).symm
  have hnonneg := hB.dotProduct_mulVec_nonneg (v - C *ᵥ ζ)
  simpa only [star_sub, mulVec_sub, dotProduct_sub, sub_dotProduct, hcross, hcross', hsq, sub_self,
    sub_zero, sub_nonneg] using hnonneg

open scoped ComplexOrder in
/-- **Cauchy–Schwarz for a positive semidefinite complex matrix.** For a positive semidefinite
matrix `A : Matrix n n ℂ` and any vectors `x, y : n → ℂ`,
`‖star x ⬝ᵥ (A *ᵥ y)‖ ≤ √(star x ⬝ᵥ (A *ᵥ x)).re * √(star y ⬝ᵥ (A *ᵥ y)).re`. -/
theorem norm_star_dotProduct_mulVec_le {n : Type*} [Fintype n] {A : Matrix n n ℂ}
    (hA : A.PosSemidef) (x y : n → ℂ) :
    ‖star x ⬝ᵥ (A *ᵥ y)‖ ≤ √(star x ⬝ᵥ (A *ᵥ x)).re * √(star y ⬝ᵥ (A *ᵥ y)).re := by
  set a : ℝ := (star x ⬝ᵥ (A *ᵥ x)).re
  set b : ℝ := (star y ⬝ᵥ (A *ᵥ y)).re
  set z : ℂ := star x ⬝ᵥ (A *ᵥ y)
  have ha : 0 ≤ a := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg x)).1
  have hb : 0 ≤ b := (Complex.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg y)).1
  rw [← Real.sqrt_mul ha]
  refine Real.le_sqrt_of_sq_le ?_
  by_cases hz : z = 0
  · rw [hz, norm_zero, sq, zero_mul]
    exact mul_nonneg ha hb
  have hnorm_pos : (0 : ℝ) < ‖z‖ := norm_pos_iff.mpr hz
  let u : ℂ := z / (‖z‖ : ℂ)
  have hu_mul : star u * z = (‖z‖ : ℂ) := by
    simp only [u, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
      mul_comm ((starRingEnd ℂ) z) z, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp [hnorm_pos.ne']
  have hu_norm : u * star u = 1 := by
    simp only [u, star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    field_simp [hnorm_pos.ne']
  have hquad : ∀ t : ℝ, 0 ≤ a * (t * t) + (-2 * ‖z‖) * t + b := fun t ↦ by
    have hnonneg := (Complex.nonneg_iff.mp
      (hA.dotProduct_mulVec_nonneg ((t : ℂ) • x - star u • y))).1
    have hexpand :
        star ((t : ℂ) • x - star u • y) ⬝ᵥ (A *ᵥ ((t : ℂ) • x - star u • y)) =
          ((t : ℂ) * (t : ℂ)) * (star x ⬝ᵥ (A *ᵥ x)) -
            (t : ℂ) * (star u * z) - (t : ℂ) * star (star u * z) +
            (u * star u) * (star y ⬝ᵥ (A *ᵥ y)) := by
      have hcomm : star y ⬝ᵥ (A *ᵥ x) = star z :=
        (hA.isHermitian.star_dotProduct_mulVec_comm x y).symm
      have ht : star (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
      simp only [star_sub, star_smul, star_star, ht, Matrix.mulVec_sub, Matrix.mulVec_smul,
        sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, hcomm,
        star_mul']
      ring
    rw [hexpand, hu_mul, hu_norm, one_mul] at hnonneg
    have hstar_norm : star (‖z‖ : ℂ) = (‖z‖ : ℂ) := Complex.conj_ofReal ‖z‖
    rw [hstar_norm] at hnonneg
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero] at hnonneg
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc
  linarith

end Matrix.PosSemidef
