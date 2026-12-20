/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.LinearAlgebra.Matrix.Charpoly.RatFunc
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# The right-factor gauge shift

Given a matrix polynomial factorization `A(z) = M(z) (z I - B)` over a field `K`,
the normalized gauge `R(z) = I - z⁻¹ B` (`Matrix.rightFactorGauge` pointwise,
`Matrix.rightFactorGaugeRatFunc` and `Matrix.rightFactorGaugeGL` over `K(X)`) satisfies
`R(q X) A(X) R(X)⁻¹ = (X I - q⁻¹ B) M(X)` over `K(X)` for `q ∈ Kˣ`.
Pointwise, for `z ≠ 0`, we have `R(q z) A(z) = (z I - q⁻¹ B) M(z) R(z)` without cancellation.

At zero, `Matrix.eval_zero_charmatrix_smul_mul_mul` gives the identity before cancellation.
For invertible `B`, `Matrix.eval_zero_charmatrix_smul_mul` gives the shifted value
`q⁻¹ B A(0) B⁻¹`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. **160** (2004), Introduction (3q)–(7q) and Remark 4.14.
-/

public noncomputable section

open Polynomial TauCeti

namespace Matrix

section

variable {K n : Type*} [CommRing K] [DecidableEq n]

/-- At zero, the value of `charmatrix (c • B) * M` times `B` equals `c • B` times the
value of `M * charmatrix B`. -/
theorem eval_zero_charmatrix_smul_mul_mul [Fintype n] (c : K) (M : Matrix n n K[X])
    (B : Matrix n n K) :
    (charmatrix (c • B) * M).map (eval 0) * B =
      c • (B * (M * charmatrix B).map (eval 0)) := by
  rw [← coe_evalRingHom 0, Matrix.map_mul, Matrix.map_mul, coe_evalRingHom,
    Matrix.map_eval_charmatrix, Matrix.map_eval_charmatrix]
  simp [Matrix.mul_assoc]

/-- For invertible `B`, evaluating `charmatrix (c • B) * M` at zero gives `c` times the
conjugate by `B` of the value of `M * charmatrix B` at zero. -/
theorem eval_zero_charmatrix_smul_mul [Fintype n] (c : K) (M : Matrix n n K[X])
    {B : Matrix n n K} (hB : IsUnit B) :
    (charmatrix (c • B) * M).map (eval 0) =
      c • (B * (M * charmatrix B).map (eval 0) * B⁻¹) := by
  have h := congrArg (· * B⁻¹) (eval_zero_charmatrix_smul_mul_mul c M B)
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB),
    Matrix.mul_one, smul_mul_assoc] using h

end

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
theorem rightFactorGauge_mul_mul_eq [Fintype n] {q z : K} (hz : z ≠ 0)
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
def rightFactorGaugeRatFunc (B : Matrix n n K) : Matrix n n (RatFunc K) :=
  rightFactorGauge RatFunc.X (B.map RatFunc.C)

/-- Unfolding lemma for `Matrix.rightFactorGaugeRatFunc`. -/
theorem rightFactorGaugeRatFunc_def (B : Matrix n n K) :
    rightFactorGaugeRatFunc B = 1 - (RatFunc.X : RatFunc K)⁻¹ • B.map RatFunc.C := (rfl)

@[simp]
theorem rightFactorGaugeRatFunc_apply (B : Matrix n n K) (i j : n) :
    rightFactorGaugeRatFunc B i j =
      (1 : Matrix n n (RatFunc K)) i j - (RatFunc.X)⁻¹ * RatFunc.C (B i j) := by
  rw [rightFactorGaugeRatFunc_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.map_apply]

/-- `I - X⁻¹ B` equals `X⁻¹ (X I - B)`. -/
theorem rightFactorGaugeRatFunc_eq_inv_X_smul_charmatrix [Fintype n] (B : Matrix n n K) :
    rightFactorGaugeRatFunc B =
      (RatFunc.X : RatFunc K)⁻¹ • (charmatrix B).map (algebraMap K[X] (RatFunc K)) := by
  ext i j; by_cases hij : i = j
  · subst hij
    simp only [rightFactorGaugeRatFunc_def, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.smul_apply,
      smul_eq_mul, Matrix.map_apply, charmatrix_apply_eq, map_sub, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C, mul_sub]
    rw [inv_mul_cancel₀ (RatFunc.X_ne_zero (K := K))]
  · simp only [rightFactorGaugeRatFunc_def, Matrix.sub_apply, Matrix.one_apply_ne hij,
      Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, charmatrix_apply_ne B i j hij, map_neg,
      RatFunc.algebraMap_C, zero_sub, mul_neg]

/-- Rescaling `X` by `q` transforms `I - X⁻¹ B` into `X⁻¹ (X I - q⁻¹ B)`. -/
theorem map_rescale_rightFactorGaugeRatFunc [Fintype n] (q : Kˣ) (B : Matrix n n K) :
    (rightFactorGaugeRatFunc B).map (TauCeti.RatFunc.rescale q) =
      (RatFunc.X : RatFunc K)⁻¹ •
        (charmatrix ((q : K)⁻¹ • B)).map (algebraMap K[X] (RatFunc K)) := by
  rw [← rightFactorGaugeRatFunc_eq_inv_X_smul_charmatrix]
  ext i j
  simp only [Matrix.map_apply, rightFactorGaugeRatFunc_def, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_mul, map_inv₀, TauCeti.RatFunc.rescale_X, TauCeti.RatFunc.rescale_C,
    mul_inv]
  simp only [Matrix.one_apply, apply_ite, map_one, map_zero]; ring

/-- The determinant of `I - X⁻¹ B` is `X^(-n) * B.charpoly`. -/
theorem det_rightFactorGaugeRatFunc [Fintype n] (B : Matrix n n K) :
    (rightFactorGaugeRatFunc B).det =
      (RatFunc.X : RatFunc K)⁻¹ ^ Fintype.card n *
        algebraMap K[X] (RatFunc K) B.charpoly := by
  rw [rightFactorGaugeRatFunc_eq_inv_X_smul_charmatrix, det_smul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← Matrix.charpoly]

/-- The rational gauge `I - X⁻¹ B` has nonzero determinant. -/
theorem det_rightFactorGaugeRatFunc_ne_zero [Fintype n] (B : Matrix n n K) :
    (rightFactorGaugeRatFunc B).det ≠ 0 := by
  rw [det_rightFactorGaugeRatFunc]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
    (RatFunc.algebraMap_ne_zero B.charpoly_monic.ne_zero)

/-- The rational gauge `I - X⁻¹ B` is invertible over `K(X)`. -/
theorem isUnit_rightFactorGaugeRatFunc [Fintype n] (B : Matrix n n K) :
    IsUnit (rightFactorGaugeRatFunc B) :=
  (isUnit_iff_isUnit_det _).mpr (det_rightFactorGaugeRatFunc_ne_zero B).isUnit

/-- The rational right-factor gauge `I - X⁻¹ B` as an element of `GL n (RatFunc K)`. -/
def rightFactorGaugeGL [Fintype n] (B : Matrix n n K) : GL n (RatFunc K) :=
  (isUnit_rightFactorGaugeRatFunc B).unit

/-- The underlying matrix of `rightFactorGaugeGL B` is `rightFactorGaugeRatFunc B`. -/
@[simp] theorem coe_rightFactorGaugeGL [Fintype n] (B : Matrix n n K) :
    (rightFactorGaugeGL B : Matrix n n (RatFunc K)) = rightFactorGaugeRatFunc B :=
  (isUnit_rightFactorGaugeRatFunc B).unit_spec

/-- The inverse of `I - X⁻¹ B` is `X (X I - B)⁻¹`. -/
theorem inv_rightFactorGaugeRatFunc [Fintype n] (B : Matrix n n K) :
    (rightFactorGaugeRatFunc B)⁻¹ =
      (RatFunc.X : RatFunc K) • ((charmatrix B).map (algebraMap K[X] (RatFunc K)))⁻¹ := by
  rw [rightFactorGaugeRatFunc_eq_inv_X_smul_charmatrix, Matrix.nonsing_inv_smul, inv_inv]

/-- Rational horizontal equation for the right-factor gauge shift before cancellation. -/
theorem map_rescale_rightFactorGaugeRatFunc_mul [Fintype n] (q : Kˣ) (M : Matrix n n K[X])
    (B : Matrix n n K) :
    (rightFactorGaugeRatFunc B).map (TauCeti.RatFunc.rescale q) *
        (M * charmatrix B).map (algebraMap K[X] (RatFunc K)) =
      (charmatrix ((q : K)⁻¹ • B) * M).map (algebraMap K[X] (RatFunc K)) *
        rightFactorGaugeRatFunc B := by
  rw [map_rescale_rightFactorGaugeRatFunc, rightFactorGaugeRatFunc_eq_inv_X_smul_charmatrix,
    Matrix.map_mul, Matrix.map_mul, smul_mul_assoc, mul_smul_comm, ← Matrix.mul_assoc]

/-- Gauge transformation formula `R(q X) (M(X) (X I - B)) R(X)⁻¹ = (X I - q⁻¹ B) M(X)`. -/
theorem map_rescale_rightFactorGaugeRatFunc_mul_mul_inv [Fintype n] (q : Kˣ) (M : Matrix n n K[X])
    (B : Matrix n n K) :
    (rightFactorGaugeRatFunc B).map (TauCeti.RatFunc.rescale q) *
        (M * charmatrix B).map (algebraMap K[X] (RatFunc K)) *
        (rightFactorGaugeRatFunc B)⁻¹ =
      (charmatrix ((q : K)⁻¹ • B) * M).map (algebraMap K[X] (RatFunc K)) := by
  rw [map_rescale_rightFactorGaugeRatFunc_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (det_rightFactorGaugeRatFunc_ne_zero B).isUnit, Matrix.mul_one]

end Rational

end Matrix
