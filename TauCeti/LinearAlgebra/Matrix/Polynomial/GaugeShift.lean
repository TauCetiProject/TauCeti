/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# The right-factor gauge shift

Given a matrix polynomial factorization `A(z) = M(z) (z I - B)` over a field `K` (for example
`M(z) = L D(z)`), the normalized gauge `R(z) = I - z⁻¹ B` (`Matrix.rightFactorGauge` pointwise,
`Matrix.rightFactorGaugeRat` and `Matrix.rightFactorGaugeGL` over `K(X)`) satisfies
`R(q z) A(z) R(z)⁻¹ = (z I - q⁻¹ B) M(z)`.

At zero the shifted matrix specializes to `q⁻¹ B A(0) B⁻¹` when `B` is invertible.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. **160** (2004), Introduction (3q)–(7q) and Remark 4.14.
-/

public noncomputable section

open Polynomial TauCeti

namespace TauCeti

/-- A homomorphism preserving zero and one preserves each entry of the identity matrix. -/
theorem apply_one_apply {R S F n : Type*} [Zero R] [One R] [Zero S] [One S]
    [DecidableEq n] [FunLike F R S] [ZeroHomClass F R S] [OneHomClass F R S]
    (f : F) (i j : n) : f ((1 : Matrix n n R) i j) = (1 : Matrix n n S) i j := by
  simp only [Matrix.one_apply, apply_ite f, map_one, map_zero]
end TauCeti

namespace Matrix

section Pointwise

variable {K n : Type*} [Field K] [DecidableEq n]

/-- The normalized gauge `I - z⁻¹ B` attached to a constant matrix `B`. -/
def rightFactorGauge (z : K) (B : Matrix n n K) : Matrix n n K :=
  1 - z⁻¹ • B

/-- Unfolding lemma for `Matrix.rightFactorGauge`. -/
theorem rightFactorGauge_def (z : K) (B : Matrix n n K) :
    rightFactorGauge z B = 1 - z⁻¹ • B := (rfl)

/-- Entrywise formula for `Matrix.rightFactorGauge`. -/
@[simp] theorem rightFactorGauge_apply (z : K) (B : Matrix n n K) (i j : n) :
    rightFactorGauge z B i j = (1 : Matrix n n K) i j - z⁻¹ * B i j := by simp [rightFactorGauge]

/-- The gauge attached to the zero matrix is the identity. -/
@[simp] theorem rightFactorGauge_zero_right (z : K) :
    rightFactorGauge z (0 : Matrix n n K) = 1 := by
  simp [rightFactorGauge]

/-- On a diagonal matrix, the right-factor gauge is diagonal with entries `1 - z⁻¹ aᵢ`. -/
theorem rightFactorGauge_diagonal (z : K) (a : n → K) :
    rightFactorGauge z (diagonal a) = diagonal fun i ↦ 1 - z⁻¹ * a i := by
  ext i j; by_cases hij : i = j <;> simp [hij]

/-- Conjugating `B` conjugates `rightFactorGauge z B`. -/
theorem rightFactorGauge_conj [Fintype n] (z : K) (V : GL n K) (B : Matrix n n K) :
    rightFactorGauge z (V.val * B * V⁻¹.val) = V.val * rightFactorGauge z B * V⁻¹.val := by
  simp only [rightFactorGauge, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
    mul_smul_comm, smul_mul_assoc, Units.mul_inv]

/-- Pointwise horizontal equation for the right-factor gauge shift before cancellation. -/
theorem rightFactorGauge_horizontal [Fintype n] {q z : K} (hz : z ≠ 0)
    (M B : Matrix n n K) :
    rightFactorGauge (q * z) B * (M * (z • 1 - B)) =
      ((z • 1 - q⁻¹ • B) * M) * rightFactorGauge z B := by
  have h1 : z • 1 - B = z • rightFactorGauge z B := by
    simp [rightFactorGauge, smul_sub, smul_smul, hz]
  have h2 : z • rightFactorGauge (q * z) B = z • 1 - q⁻¹ • B := by
    simp [rightFactorGauge_def, smul_sub, smul_smul, hz]
  rw [h1, mul_smul_comm, mul_smul_comm, ← smul_mul_assoc, h2, Matrix.mul_assoc]

end Pointwise

section Rational

variable {K n : Type*} [Field K] [DecidableEq n]

/-- The rational right-factor gauge `I - X⁻¹ B` over `K(X)`. -/
def rightFactorGaugeRat (B : Matrix n n K) : Matrix n n (RatFunc K) :=
  rightFactorGauge RatFunc.X (B.map RatFunc.C)

/-- Unfolding lemma for `Matrix.rightFactorGaugeRat`. -/
theorem rightFactorGaugeRat_def (B : Matrix n n K) :
    rightFactorGaugeRat B = 1 - (RatFunc.X : RatFunc K)⁻¹ • B.map RatFunc.C := (rfl)

@[simp]
theorem rightFactorGaugeRat_apply (B : Matrix n n K) (i j : n) :
    rightFactorGaugeRat B i j =
      (1 : Matrix n n (RatFunc K)) i j - (RatFunc.X)⁻¹ * RatFunc.C (B i j) := by
  rw [rightFactorGaugeRat_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]

/-- `I - X⁻¹ B` equals `X⁻¹ (X I - B)`. -/
theorem rightFactorGaugeRat_eq_inv_X_smul_charmatrix [Fintype n] (B : Matrix n n K) :
    rightFactorGaugeRat B =
      (RatFunc.X : RatFunc K)⁻¹ • (charmatrix B).map (algebraMap K[X] (RatFunc K)) := by
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [rightFactorGaugeRat_def, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, charmatrix_apply_eq, map_sub, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, mul_sub]
    rw [inv_mul_cancel₀ (RatFunc.X_ne_zero (K := K))]
  · simp only [rightFactorGaugeRat_def, Matrix.sub_apply, Matrix.one_apply_ne hij,
      Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, charmatrix_apply_ne B i j hij, map_neg,
      RatFunc.algebraMap_C, zero_sub, mul_neg]

/-- Rescaling `X` by `q` transforms `I - X⁻¹ B` into `X⁻¹ (X I - q⁻¹ B)`. -/
theorem map_rescale_rightFactorGaugeRat [Fintype n] (q : Kˣ) (B : Matrix n n K) :
    (rightFactorGaugeRat B).map (TauCeti.RatFunc.rescale q) =
      (RatFunc.X : RatFunc K)⁻¹ •
        (charmatrix ((q : K)⁻¹ • B)).map (algebraMap K[X] (RatFunc K)) := by
  rw [← rightFactorGaugeRat_eq_inv_X_smul_charmatrix]
  ext i j
  simp only [Matrix.map_apply, rightFactorGaugeRat_def, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_mul, map_inv₀, TauCeti.RatFunc.rescale_X, TauCeti.RatFunc.rescale_C,
    mul_inv]
  rw [apply_one_apply]; ring

/-- The determinant of `I - X⁻¹ B` is `X^(-n) * B.charpoly`. -/
theorem det_rightFactorGaugeRat [Fintype n] (B : Matrix n n K) :
    (rightFactorGaugeRat B).det =
      (RatFunc.X : RatFunc K)⁻¹ ^ Fintype.card n *
        algebraMap K[X] (RatFunc K) B.charpoly := by
  rw [rightFactorGaugeRat_eq_inv_X_smul_charmatrix, det_smul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← Matrix.charpoly]

/-- The rational gauge `I - X⁻¹ B` has nonzero determinant. -/
theorem det_rightFactorGaugeRat_ne_zero [Fintype n] (B : Matrix n n K) :
    (rightFactorGaugeRat B).det ≠ 0 := by
  rw [det_rightFactorGaugeRat]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
    (RatFunc.algebraMap_ne_zero B.charpoly_monic.ne_zero)

/-- Left multiplication by a characteristic matrix preserves a nonzero determinant over K(X). -/
theorem det_map_charmatrix_mul_ne_zero [Fintype n] (B : Matrix n n K) {M : Matrix n n K[X]}
    (hM : M.det ≠ 0) :
    ((charmatrix B * M).map (algebraMap K[X] (RatFunc K))).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_mul, ← Matrix.charpoly]
  exact RatFunc.algebraMap_ne_zero (mul_ne_zero B.charpoly_monic.ne_zero hM)

/-- Right multiplication by a characteristic matrix preserves a nonzero determinant over K(X). -/
theorem det_map_mul_charmatrix_ne_zero [Fintype n] (B : Matrix n n K) {M : Matrix n n K[X]}
    (hM : M.det ≠ 0) :
    ((M * charmatrix B).map (algebraMap K[X] (RatFunc K))).det ≠ 0 := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_mul, ← Matrix.charpoly]
  exact RatFunc.algebraMap_ne_zero (mul_ne_zero hM B.charpoly_monic.ne_zero)

/-- The rational characteristic matrix `X I - B` is invertible over `K(X)`. -/
theorem isUnit_charmatrix_map_ratFunc [Fintype n] (B : Matrix n n K) :
    IsUnit ((charmatrix B).map (algebraMap K[X] (RatFunc K))) := by
  rw [isUnit_iff_isUnit_det, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (RatFunc.algebraMap_ne_zero B.charpoly_monic.ne_zero).isUnit

/-- The rational gauge `I - X⁻¹ B` is invertible over `K(X)`. -/
theorem isUnit_rightFactorGaugeRat [Fintype n] (B : Matrix n n K) :
    IsUnit (rightFactorGaugeRat B) :=
  (isUnit_iff_isUnit_det _).mpr (det_rightFactorGaugeRat_ne_zero B).isUnit

/-- The rational right-factor gauge `I - X⁻¹ B` as an element of `GL n (RatFunc K)`. -/
def rightFactorGaugeGL [Fintype n] (B : Matrix n n K) : GL n (RatFunc K) :=
  (isUnit_rightFactorGaugeRat B).unit

/-- The underlying matrix of `rightFactorGaugeGL B` is `rightFactorGaugeRat B`. -/
@[simp] theorem coe_rightFactorGaugeGL [Fintype n] (B : Matrix n n K) :
    (rightFactorGaugeGL B : Matrix n n (RatFunc K)) = rightFactorGaugeRat B := (rfl)

/-- The inverse of `I - X⁻¹ B` is `X (X I - B)⁻¹`. -/
theorem inv_rightFactorGaugeRat [Fintype n] (B : Matrix n n K) :
    (rightFactorGaugeRat B)⁻¹ =
      (RatFunc.X : RatFunc K) • ((charmatrix B).map (algebraMap K[X] (RatFunc K)))⁻¹ := by
  rw [rightFactorGaugeRat_eq_inv_X_smul_charmatrix, Matrix.nonsing_inv_smul, inv_inv]

/-- The inverse of `rightFactorGaugeGL B` has underlying matrix `X (X I - B)⁻¹`. -/
theorem coe_inv_rightFactorGaugeGL [Fintype n] (B : Matrix n n K) :
    (((rightFactorGaugeGL B)⁻¹ : GL n (RatFunc K)) : Matrix n n (RatFunc K)) =
      (RatFunc.X : RatFunc K) • ((charmatrix B).map (algebraMap K[X] (RatFunc K)))⁻¹ := by
  rw [Matrix.coe_units_inv, coe_rightFactorGaugeGL, inv_rightFactorGaugeRat]

/-- Rational horizontal equation for the right-factor gauge shift before cancellation. -/
theorem rightFactorGaugeRat_rescale_mul_eq [Fintype n] (q : Kˣ) (M : Matrix n n K[X])
    (B : Matrix n n K) :
    (rightFactorGaugeRat B).map (TauCeti.RatFunc.rescale q) *
        (M * charmatrix B).map (algebraMap K[X] (RatFunc K)) =
      (charmatrix ((q : K)⁻¹ • B) * M).map (algebraMap K[X] (RatFunc K)) *
        rightFactorGaugeRat B := by
  rw [map_rescale_rightFactorGaugeRat, rightFactorGaugeRat_eq_inv_X_smul_charmatrix,
    Matrix.map_mul, Matrix.map_mul, smul_mul_assoc, mul_smul_comm, ← Matrix.mul_assoc]

/-- Gauge transformation formula `R(q X) (M(X) (X I - B)) R(X)⁻¹ = (X I - q⁻¹ B) M(X)`. -/
theorem map_rescale_rightFactorGaugeRat_mul_mul_inv [Fintype n] (q : Kˣ) (M : Matrix n n K[X])
    (B : Matrix n n K) :
    (rightFactorGaugeRat B).map (TauCeti.RatFunc.rescale q) *
        (M * charmatrix B).map (algebraMap K[X] (RatFunc K)) *
        (rightFactorGaugeRat B)⁻¹ =
      (charmatrix ((q : K)⁻¹ • B) * M).map (algebraMap K[X] (RatFunc K)) := by
  rw [rightFactorGaugeRat_rescale_mul_eq, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (det_rightFactorGaugeRat_ne_zero B).isUnit, Matrix.mul_one]

end Rational

section

variable {K n : Type*} [CommRing K] [DecidableEq n]

/-- Evaluation at `z = 0` satisfies `A'(0) B = c B A(0)`. -/
theorem eval_zero_charmatrix_smul_mul_mul [Fintype n] (c : K) (M : Matrix n n K[X])
    (B : Matrix n n K) :
    (charmatrix (c • B) * M).map (eval 0) * B =
      c • (B * (M * charmatrix B).map (eval 0)) := by
  rw [← coe_evalRingHom 0, Matrix.map_mul, Matrix.map_mul, coe_evalRingHom,
    Matrix.map_eval_charmatrix, Matrix.map_eval_charmatrix]
  simp [Matrix.mul_assoc]

/-- When `B` is invertible, evaluation at `z = 0` gives `A'(0) = c B A(0) B⁻¹`. -/
theorem eval_zero_charmatrix_smul_mul [Fintype n] (c : K) (M : Matrix n n K[X])
    {B : Matrix n n K} (hB : IsUnit B) :
    (charmatrix (c • B) * M).map (eval 0) =
      c • (B * (M * charmatrix B).map (eval 0) * B⁻¹) := by
  have h := congrArg (· * B⁻¹) (eval_zero_charmatrix_smul_mul_mul c M B)
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB),
    Matrix.mul_one, smul_mul_assoc] using h

end

end Matrix
