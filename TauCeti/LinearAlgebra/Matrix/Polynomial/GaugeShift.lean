/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Category
public import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
public import TauCeti.FieldTheory.RatFunc.Mobius
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Cartan.Exponents
public import TauCeti.LinearAlgebra.Matrix.Polynomial.RightFactor
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The right-factor gauge shift and its divisor and local Smith types

Given a matrix polynomial factorization `A(z) = M(z) (z I - B)` over a field `K` (for example
`M(z) = L D(z)`), the normalized gauge `R(z) = I - z⁻¹ B` (`Matrix.rightFactorGauge` pointwise,
`Matrix.rightFactorGaugeRat` and `Matrix.rightFactorGaugeGL` over `K(X)`) satisfies
`R(q z) A(z) R(z)⁻¹ = (z I - q⁻¹ B) M(z)`.

This shift preserves the degree and leading coefficient of the polynomial matrix, scales the
characteristic roots of the moved factor by `q⁻¹`, conjugates `A(0)` to `q⁻¹ B A(0) B⁻¹` when `B`
is invertible, and evaluates to the identity at `∞`. Its determinant divisor is
`(∑ j, [aⱼ]) - n [0]`, and its local Cartan/Smith exponents are `(-1, …, -1)` at `0` (when `B` is
invertible), `(0, …, 0, 1)` at each simple nonzero characteristic root of `B`, and `(0, …, 0)` at
`∞` and at every other finite place.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*,
  Ann. of Math. **160** (2004), Introduction (3q)–(7q) and Remark 4.14.
-/

public noncomputable section

open Polynomial TauCeti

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
  have h1 : TauCeti.RatFunc.rescale q ((1 : Matrix n n (RatFunc K)) i j) =
      (1 : Matrix n n (RatFunc K)) i j := by
    by_cases hij : i = j
    · subst hij; rw [Matrix.one_apply_eq, map_one]
    · rw [Matrix.one_apply_ne hij, map_zero]
  rw [h1]; ring

/-- The determinant of `I - X⁻¹ B` is `X^(-n) * B.charpoly`. -/
theorem det_rightFactorGaugeRat [Fintype n] (B : Matrix n n K) :
    (rightFactorGaugeRat B).det =
      (RatFunc.X : RatFunc K)⁻¹ ^ Fintype.card n *
        algebraMap K[X] (RatFunc K) B.charpoly := by
  rw [rightFactorGaugeRat_eq_inv_X_smul_charmatrix, det_smul, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det]
  rfl

/-- The rational gauge `I - X⁻¹ B` has nonzero determinant. -/
theorem det_rightFactorGaugeRat_ne_zero [Fintype n] (B : Matrix n n K) :
    (rightFactorGaugeRat B).det ≠ 0 := by
  rw [det_rightFactorGaugeRat]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
    (RatFunc.algebraMap_ne_zero B.charpoly_monic.ne_zero)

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
  have hdet : IsUnit ((charmatrix B).map (algebraMap K[X] (RatFunc K))).det :=
    (isUnit_iff_isUnit_det _).mp (isUnit_charmatrix_map_ratFunc B)
  refine Matrix.inv_eq_right_inv (n := n) (α := RatFunc K) ?_
  rw [rightFactorGaugeRat_eq_inv_X_smul_charmatrix, smul_mul_smul_comm,
    inv_mul_cancel₀ RatFunc.X_ne_zero, one_smul, Matrix.mul_nonsing_inv _ hdet]

/-- The inverse of `rightFactorGaugeGL B` has underlying matrix `X (X I - B)⁻¹`. -/
theorem coe_inv_rightFactorGaugeGL [Fintype n] (B : Matrix n n K) :
    (((rightFactorGaugeGL B)⁻¹ : GL n (RatFunc K)) : Matrix n n (RatFunc K)) =
      (RatFunc.X : RatFunc K) • ((charmatrix B).map (algebraMap K[X] (RatFunc K)))⁻¹ := by
  rw [← inv_rightFactorGaugeRat, ← coe_rightFactorGaugeGL]
  exact (Matrix.inv_eq_right_inv (n := n) (α := RatFunc K) (rightFactorGaugeGL B).mul_inv).symm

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
theorem rightFactorGaugeRat_gauge_eq [Fintype n] (q : Kˣ) (M : Matrix n n K[X])
    (B : Matrix n n K) :
    (rightFactorGaugeRat B).map (TauCeti.RatFunc.rescale q) *
        (M * charmatrix B).map (algebraMap K[X] (RatFunc K)) *
        (rightFactorGaugeRat B)⁻¹ =
      (charmatrix ((q : K)⁻¹ • B) * M).map (algebraMap K[X] (RatFunc K)) := by
  rw [rightFactorGaugeRat_rescale_mul_eq, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (det_rightFactorGaugeRat_ne_zero B).isUnit, Matrix.mul_one]

/-- Effect of `rightFactorGaugeGL B` on a `MatrixDifferenceSystem` whose matrix is
`M(X) (X I - B)`. -/
theorem gauge_rightFactorGaugeGL {m : ℕ} (q : Kˣ) (M : Matrix (Fin m) (Fin m) K[X])
    (B : Matrix (Fin m) (Fin m) K) (A : GL (Fin m) (RatFunc K))
    (hA : (A : Matrix (Fin m) (Fin m) (RatFunc K)) =
      (M * charmatrix B).map (algebraMap K[X] (RatFunc K))) :
    (((TauCeti.MatrixDifferenceSystem.mk (σ := (TauCeti.RatFunc.rescale q).toRingHom) m A).gauge
      (rightFactorGaugeGL B)).matrix.val : Matrix (Fin m) (Fin m) (RatFunc K)) =
      (charmatrix ((q : K)⁻¹ • B) * M).map (algebraMap K[X] (RatFunc K)) := by
  have hinv : (((rightFactorGaugeGL B)⁻¹ : GL (Fin m) (RatFunc K)) :
      Matrix (Fin m) (Fin m) (RatFunc K)) = (rightFactorGaugeRat B)⁻¹ :=
    (coe_inv_rightFactorGaugeGL B).trans (inv_rightFactorGaugeRat B).symm
  rw [MatrixDifferenceSystem.gauge_matrix, Units.val_mul, Units.val_mul,
    Matrix.GeneralLinearGroup.val_map_apply, coe_rightFactorGaugeGL, hinv, hA]
  exact rightFactorGaugeRat_gauge_eq q M B

end Rational

section DegreeAndEndpoints

/-- Moving a monic linear factor from right to left preserves the matrix-polynomial degree. -/
theorem natDegree_matPolyEquiv_charmatrix_mul_eq {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R[X]) (B₁ B₂ : Matrix n n R) :
    (matPolyEquiv (charmatrix B₁ * M)).natDegree =
      (matPolyEquiv (M * charmatrix B₂)).natDegree := by
  rw [map_mul, map_mul, matPolyEquiv_charmatrix, matPolyEquiv_charmatrix]
  by_cases hM : matPolyEquiv M = 0
  · simp [hM]
  · have hnt : Nontrivial (Matrix n n R) :=
      ⟨⟨(matPolyEquiv M).leadingCoeff, 0, leadingCoeff_ne_zero.mpr hM⟩⟩
    rw [(monic_X_sub_C B₁).natDegree_mul' hM,
      ((monic_X_sub_C B₂).natDegree_mul_comm (matPolyEquiv M)).symm,
      (monic_X_sub_C B₂).natDegree_mul' hM, natDegree_X_sub_C, natDegree_X_sub_C]

/-- Moving a monic linear factor from right to left preserves the matrix-polynomial leading
coefficient. -/
theorem leadingCoeff_matPolyEquiv_charmatrix_mul_eq {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R[X]) (B₁ B₂ : Matrix n n R) :
    (matPolyEquiv (charmatrix B₁ * M)).leadingCoeff =
      (matPolyEquiv (M * charmatrix B₂)).leadingCoeff := by
  rw [map_mul, map_mul, matPolyEquiv_charmatrix, matPolyEquiv_charmatrix,
    leadingCoeff_monic_mul (monic_X_sub_C B₁), leadingCoeff_mul_monic (monic_X_sub_C B₂)]

variable {K n : Type*} [Field K] [DecidableEq n]

/-- The determinant of the shifted polynomial `(X I - q⁻¹ B) M(X)` scales the roots of `B` by
`q⁻¹` and leaves `M.det` unchanged. -/
theorem det_charmatrix_smul_mul [Fintype n] (q : Kˣ) (M : Matrix n n K[X]) (B : Matrix n n K)
    {a : n → K} (hB : B.charpoly = ∏ j, (X - C (a j))) :
    (charmatrix ((q : K)⁻¹ • B) * M).det =
      (∏ j, (X - C ((q : K)⁻¹ * a j))) * M.det := by
  rw [det_mul]
  exact congrArg (· * M.det) (charpoly_smul_eq_prod_X_sub_C hB (q : K)⁻¹)

/-- Evaluation at `z = 0` satisfies `A'(0) B = q⁻¹ B A(0)`. -/
theorem eval_zero_charmatrix_smul_mul_mul [Fintype n] (q : Kˣ) (M : Matrix n n K[X])
    (B : Matrix n n K) :
    (charmatrix ((q : K)⁻¹ • B) * M).map (eval 0) * B =
      (q : K)⁻¹ • (B * (M * charmatrix B).map (eval 0)) := by
  have hc (A : Matrix n n K) : (charmatrix A).map (eval 0) = -A := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [← coe_evalRingHom 0, Matrix.map_mul, Matrix.map_mul, coe_evalRingHom, hc, hc]
  simp [Matrix.mul_assoc]

/-- When `B` is invertible, evaluation at `z = 0` gives `A'(0) = q⁻¹ B A(0) B⁻¹`. -/
theorem eval_zero_charmatrix_smul_mul [Fintype n] (q : Kˣ) (M : Matrix n n K[X])
    {B : Matrix n n K} (hB : IsUnit B) :
    (charmatrix ((q : K)⁻¹ • B) * M).map (eval 0) =
      (q : K)⁻¹ • (B * (M * charmatrix B).map (eval 0) * B⁻¹) := by
  have h := congrArg (· * B⁻¹) (eval_zero_charmatrix_smul_mul_mul q M B)
  simpa only [Matrix.mul_assoc, Matrix.mul_nonsing_inv B ((isUnit_iff_isUnit_det B).mp hB),
    Matrix.mul_one, smul_mul_assoc] using h

private theorem one_apply_mem_integers (P : Place K (RatFunc K)) (i j : n) :
    (1 : Matrix n n (RatFunc K)) i j ∈ P.integers := by
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq]; exact one_mem _
  · rw [Matrix.one_apply_ne hij]; exact zero_mem _

private theorem rightFactorGaugeRat_mem_integers_of_inv_X_mem (P : Place K (RatFunc K))
    (hinv : (RatFunc.X : RatFunc K)⁻¹ ∈ P.integers) (B : Matrix n n K) (i j : n) :
    rightFactorGaugeRat B i j ∈ P.integers := by
  rw [rightFactorGaugeRat_def, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  exact sub_mem (one_apply_mem_integers P i j) (mul_mem hinv (P.algebraMap_mem_integers _))

/-- Every entry of `rightFactorGaugeRat B` is regular at `∞`. -/
theorem rightFactorGaugeRat_mem_integers_infty (B : Matrix n n K) (i j : n) :
    rightFactorGaugeRat B i j ∈ (Place.infty K).integers :=
  rightFactorGaugeRat_mem_integers_of_inv_X_mem (Place.infty K)
    ((Place.infty K).mem_integers_iff_ord_nonneg.mpr
      (by rw [Place.ord_infty_inv_X]; exact zero_le_one))
    B i j

/-- At `z = ∞`, every entry of `rightFactorGaugeRat B` evaluates to the identity matrix in the
residue field. -/
theorem eval_infty_rightFactorGaugeRat (B : Matrix n n K) (i j : n) :
    (Place.infty K).eval ⟨rightFactorGaugeRat B i j, rightFactorGaugeRat_mem_integers_infty B i j⟩ =
      (1 : Matrix n n (Place.infty K).ResidueField) i j := by
  have h1 := (Place.infty K).mem_integers_iff_ord_nonneg.mpr
    (by rw [Place.ord_infty_inv_X]; exact zero_le_one)
  have hinv_eval : (Place.infty K).eval ⟨(RatFunc.X : RatFunc K)⁻¹, h1⟩ = 0 := by
    rw [Place.eval_apply, IsLocalRing.residue_eq_zero_iff,
      (Place.infty K).mem_maximalIdeal_iff_ord_pos (inv_ne_zero RatFunc.X_ne_zero),
      Place.ord_infty_inv_X]; exact one_pos
  have hsub : (⟨rightFactorGaugeRat B i j, rightFactorGaugeRat_mem_integers_infty B i j⟩ :
      (Place.infty K).integers) =
      ⟨(1 : Matrix n n (RatFunc K)) i j, one_apply_mem_integers _ i j⟩ -
        ⟨(RatFunc.X : RatFunc K)⁻¹, h1⟩ *
          ⟨RatFunc.C (B i j), (Place.infty K).algebraMap_mem_integers _⟩ :=
    Subtype.ext (by simp [rightFactorGaugeRat_def])
  rw [hsub, map_sub, map_mul, hinv_eval, zero_mul, sub_zero]
  by_cases hij : i = j
  · subst hij
    have hone : (⟨(1 : Matrix n n (RatFunc K)) i i, one_apply_mem_integers _ i i⟩ :
        (Place.infty K).integers) = 1 := Subtype.ext (Matrix.one_apply_eq i)
    rw [hone, map_one, Matrix.one_apply_eq]
  · have hzero : (⟨(1 : Matrix n n (RatFunc K)) i j, one_apply_mem_integers _ i j⟩ :
        (Place.infty K).integers) = 0 := Subtype.ext (Matrix.one_apply_ne hij)
    rw [hzero, map_zero, Matrix.one_apply_ne hij]

/-- Under the canonical identification of the residue field at `∞` with `K`, `rightFactorGaugeRat B`
evaluates to the identity matrix. -/
theorem inftyResidue_rightFactorGaugeRat (B : Matrix n n K) (i j : n) :
    (Place.inftyResidueFieldEquiv K).symm
      ((Place.infty K).eval
        ⟨rightFactorGaugeRat B i j, rightFactorGaugeRat_mem_integers_infty B i j⟩) =
      (1 : Matrix n n K) i j := by
  rw [eval_infty_rightFactorGaugeRat]
  by_cases hij : i = j
  · subst hij; rw [Matrix.one_apply_eq, Matrix.one_apply_eq, map_one]
  · rw [Matrix.one_apply_ne hij, Matrix.one_apply_ne hij, map_zero]

end DegreeAndEndpoints

section Divisor

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The determinant of `I - X⁻¹ B` has order `0` at `∞`. -/
theorem ord_infty_det_rightFactorGaugeRat (B : Matrix n n K) :
    (Place.infty K).ord (rightFactorGaugeRat B).det = 0 := by
  rw [det_rightFactorGaugeRat,
    (Place.infty K).ord_mul (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
      (RatFunc.algebraMap_ne_zero B.charpoly_monic.ne_zero),
    (Place.infty K).ord_pow, Place.ord_infty_inv_X, mul_one, Place.ord_infty,
    RatFunc.intDegree_polynomial, B.charpoly_natDegree_eq_dim]
  simp

private theorem not_X_dvd_charpoly_of_isUnit {B : Matrix n n K} (hB : IsUnit B) :
    ¬ (X : K[X]) ∣ B.charpoly := by
  rw [X_dvd_iff]; intro h0
  have hdet := Matrix.det_eq_sign_charpoly_coeff B
  rw [h0, mul_zero] at hdet
  exact ((isUnit_iff_isUnit_det B).mp hB).ne_zero hdet

/-- When `B` is invertible, `det (I - X⁻¹ B)` has order `-n` at `0`. -/
theorem ord_zero_det_rightFactorGaugeRat {B : Matrix n n K} (hB : IsUnit B) :
    (Place.adicOfIrreducible (irreducible_X (R := K))).ord (rightFactorGaugeRat B).det =
      -(Fintype.card n : ℤ) := by
  let P₀ := Place.adicOfIrreducible (irreducible_X (R := K))
  rw [det_rightFactorGaugeRat, P₀.ord_mul (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
      (RatFunc.algebraMap_ne_zero B.charpoly_monic.ne_zero),
    P₀.ord_pow, P₀.ord_inv, Place.ord_adicOfIrreducible_X_self,
    Place.ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd _ (not_X_dvd_charpoly_of_isUnit hB)]
  omega

/-- At a finite place other than `0`, the order of `det (I - X⁻¹ B)` is the multiplicity of its
irreducible polynomial in `B.charpoly`. -/
theorem ord_adicOfIrreducible_det_rightFactorGaugeRat (B : Matrix n n K) {p : K[X]}
    (hp : Irreducible p) (hX : ¬ Associated p X) :
    (Place.adicOfIrreducible hp).ord (rightFactorGaugeRat B).det =
      multiplicity p B.charpoly := by
  let P := Place.adicOfIrreducible hp
  rw [det_rightFactorGaugeRat, P.ord_mul (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))
      (RatFunc.algebraMap_ne_zero B.charpoly_monic.ne_zero),
    P.ord_pow, P.ord_inv, Place.ord_adicOfIrreducible_X_of_not_associated hp hX,
    Place.ord_adicOfIrreducible_algebraMap hp]; simp

private theorem not_associated_X_sub_C_X {c : K} (hc : c ≠ 0) : ¬ Associated (X - C c) X := by
  intro h; have hr := dvd_iff_isRoot.mp h.dvd; simp [IsRoot.def, hc] at hr

/-- At a nonzero rational point `c`, the order of `det (I - X⁻¹ B)` is
`B.charpoly.rootMultiplicity c`. -/
theorem ord_adicOfIrreducible_X_sub_C_det_rightFactorGaugeRat (B : Matrix n n K) {c : K}
    (hc : c ≠ 0) :
    (Place.adicOfIrreducible (irreducible_X_sub_C c)).ord (rightFactorGaugeRat B).det =
      (B.charpoly.rootMultiplicity c : ℤ) := by
  classical
  rw [ord_adicOfIrreducible_det_rightFactorGaugeRat B (irreducible_X_sub_C c)
      (not_associated_X_sub_C_X hc),
    Polynomial.rootMultiplicity_eq_multiplicity, ite_eq_right B.charpoly_monic.ne_zero]

/-- The principal divisor of `det (I - X⁻¹ B)` when `B.charpoly = ∏ j, (X - C (a j))`. -/
theorem principal_det_rightFactorGaugeRat (B : Matrix n n K) {a : n → K}
    (hB : B.charpoly = ∏ j, (X - C (a j))) :
    Divisor.principal (IsFunctionField.ratFunc K)
        (Units.mk0 (rightFactorGaugeRat B).det (det_rightFactorGaugeRat_ne_zero B)) =
      (∑ j : n, AlgebraicGeometry.WeilDivisor.ofPoint
          (Place.adicOfIrreducible (irreducible_X_sub_C (a j)))) -
        (Fintype.card n : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint
          (Place.adicOfIrreducible (irreducible_X (R := K))) := by
  let f (j : n) : (RatFunc K)ˣ := Units.mk0 (algebraMap K[X] (RatFunc K) (X - C (a j)))
    (RatFunc.algebraMap_ne_zero (irreducible_X_sub_C (a j)).ne_zero)
  have hunit : Units.mk0 (rightFactorGaugeRat B).det (det_rightFactorGaugeRat_ne_zero B) =
      (Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero) ^ (-(Fintype.card n : ℤ)) *
        ∏ j : n, f j := by
    apply Units.ext
    rw [Units.val_mk0, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, _root_.zpow_neg,
      zpow_natCast, det_rightFactorGaugeRat, hB, map_prod, inv_pow]
    congr 1; simp [f, Units.val_mk0]
  have hprod : Divisor.principal (IsFunctionField.ratFunc K) (∏ j : n, f j) =
      ∑ j : n, Divisor.principal (IsFunctionField.ratFunc K) (f j) := by
    rw [← Divisor.principalHom_ofMul, ofMul_prod, map_sum]
    simp_rw [Divisor.principalHom_ofMul]
  have hsum : ∑ j : n, Divisor.principal (IsFunctionField.ratFunc K) (f j) =
      (∑ j : n, AlgebraicGeometry.WeilDivisor.ofPoint
          (Place.adicOfIrreducible (irreducible_X_sub_C (a j)))) -
        (Fintype.card n : ℤ) • AlgebraicGeometry.WeilDivisor.ofPoint (Place.infty K) := by
    simp_rw [f, Divisor.principal_irreducible (irreducible_X_sub_C _), natDegree_X_sub_C,
      one_nsmul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← natCast_zsmul]
  rw [hunit, Divisor.principal_mul, Divisor.principal_zpow, hprod, hsum,
    Divisor.principal_X, neg_smul, smul_sub]
  abel

/-- The principal divisor of `det (A' / A)` under a right-factor gauge shift is
`∑ j, ([q⁻¹ aⱼ] - [aⱼ])`. -/
theorem principal_det_gauge_shift_div (q : Kˣ) (M : Matrix n n K[X]) (B : Matrix n n K)
    {a : n → K} (hB : B.charpoly = ∏ j, (X - C (a j))) (hM : M.det ≠ 0) :
    let u₁ : (RatFunc K)ˣ := Units.mk0
      ((charmatrix ((q : K)⁻¹ • B) * M).map (algebraMap K[X] (RatFunc K))).det
      (by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        refine RatFunc.algebraMap_ne_zero ?_
        rw [det_charmatrix_smul_mul q M B hB]
        exact mul_ne_zero
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (irreducible_X_sub_C _).ne_zero) hM)
    let u₀ : (RatFunc K)ˣ := Units.mk0
      ((M * charmatrix B).map (algebraMap K[X] (RatFunc K))).det
      (by
        rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
        refine RatFunc.algebraMap_ne_zero ?_
        rw [det_mul, ← Matrix.charpoly, hB]
        exact mul_ne_zero hM
          (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (irreducible_X_sub_C _).ne_zero))
    Divisor.principal (IsFunctionField.ratFunc K) (u₁ / u₀) =
      ∑ j : n, (AlgebraicGeometry.WeilDivisor.ofPoint
          (Place.adicOfIrreducible (irreducible_X_sub_C ((q : K)⁻¹ * a j))) -
        AlgebraicGeometry.WeilDivisor.ofPoint
          (Place.adicOfIrreducible (irreducible_X_sub_C (a j)))) := by
  intro u₁ u₀
  have hratio : u₁ / u₀ =
      Units.mk0 (rightFactorGaugeRat ((q : K)⁻¹ • B)).det (det_rightFactorGaugeRat_ne_zero _) /
        Units.mk0 (rightFactorGaugeRat B).det (det_rightFactorGaugeRat_ne_zero B) := by
    apply Units.ext
    rw [Units.val_div_eq_div_val, Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0,
      Units.val_mk0, Units.val_mk0, ← RingHom.mapMatrix_apply, ← RingHom.map_det,
      ← RingHom.mapMatrix_apply, ← RingHom.map_det, det_mul, det_mul, map_mul, map_mul,
      det_rightFactorGaugeRat, det_rightFactorGaugeRat,
      mul_comm (algebraMap K[X] (RatFunc K) M.det),
      mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hM),
      mul_div_mul_left _ _ (pow_ne_zero _ (inv_ne_zero RatFunc.X_ne_zero))]
    rfl
  rw [hratio, div_eq_mul_inv, Divisor.principal_mul, Divisor.principal_inv,
    principal_det_rightFactorGaugeRat _ (charpoly_smul_eq_prod_X_sub_C hB (q : K)⁻¹),
    principal_det_rightFactorGaugeRat B hB, Finset.sum_sub_distrib]
  abel

end Divisor

section SmithTypes

variable {K : Type*} [Field K] {n : ℕ}

private theorem sum_cartanExponents_place (P : Place K (RatFunc K)) (g : GL (Fin n) (RatFunc K)) :
    ∑ i, g.cartanExponents P.integers i = P.ord (g : Matrix (Fin n) (Fin n) (RatFunc K)).det := by
  obtain ⟨t, ht⟩ := P.exists_isUniformizer
  have ht1 : P.ord t = 1 := P.isUniformizer_iff_ord_eq_one.mp ht
  have ht0 : t ≠ 0 := fun h ↦ by simp [h] at ht1
  have ht_mem : t ∈ P.integers := P.mem_integers_iff_ord_nonneg.mpr (by omega)
  let ϖ : P.integers := ⟨t, ht_mem⟩
  let π : (RatFunc K)ˣ := Units.mk0 t ht0
  have hπ : algebraMap P.integers (RatFunc K) ϖ = π := (Units.val_mk0 ht0).symm
  obtain ⟨u, hu⟩ :=
    Matrix.GeneralLinearGroup.exists_unit_det_eq_mul_zpow_sum_cartanExponents (R := P.integers)
      (ϖ := ϖ) (π := π) (P.irreducible_of_isUniformizer ht) hπ g
  have hu_ne : ((u : P.integers) : RatFunc K) ≠ 0 := fun h ↦ u.ne_zero (Subtype.ext h)
  have hu0 : P.ord ((u : P.integers) : RatFunc K) = 0 :=
    (P.isUnit_iff_ord_eq_zero hu_ne).mp u.isUnit
  have hu_eq : algebraMap P.integers (RatFunc K) u = ((u : P.integers) : RatFunc K) := rfl
  rw [hu, hu_eq, Units.val_mk0, P.ord_mul hu_ne (zpow_ne_zero _ ht0), hu0, zero_add, P.ord_zpow,
    ht1, mul_one]

private theorem cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero
    (P : Place K (RatFunc K)) (g : GL (Fin n) (RatFunc K))
    (hmem : ∀ i j, (g : Matrix (Fin n) (Fin n) (RatFunc K)) i j ∈ P.integers)
    (hord : P.ord (g : Matrix (Fin n) (Fin n) (RatFunc K)).det = 0) :
    g.cartanExponents P.integers = 0 := by
  rw [Matrix.GeneralLinearGroup.cartanExponents_eq_zero_iff]
  let A : Matrix (Fin n) (Fin n) P.integers := Matrix.of fun i j ↦ ⟨g.val i j, hmem i j⟩
  have hAmap : A.map (algebraMap P.integers (RatFunc K)) = g.val := by ext i j; rfl
  have hAdet_eq : (A.det : RatFunc K) = g.val.det := by
    rw [← hAmap, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  have hAdet : IsUnit A.det :=
    (P.isUnit_iff_ord_eq_zero
      (by rw [hAdet_eq]; exact ((isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero)).mpr
      (by rw [hAdet_eq, hord])
  exact ⟨((isUnit_iff_isUnit_det A).mpr hAdet).unit,
    Units.ext (by simpa [Matrix.GeneralLinearGroup.val_map_apply] using hAmap)⟩

/-- At `z = ∞`, the Smith exponents of `rightFactorGaugeGL B` are all `0`. -/
theorem cartanExponents_infty_rightFactorGaugeGL (B : Matrix (Fin n) (Fin n) K) :
    (rightFactorGaugeGL B).cartanExponents (Place.infty K).integers = 0 :=
  cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero (Place.infty K)
    (rightFactorGaugeGL B) (rightFactorGaugeRat_mem_integers_infty B)
    (ord_infty_det_rightFactorGaugeRat B)

/-- At `z = 0`, when `B` is invertible, the Smith exponents of `rightFactorGaugeGL B` are all
`-1`. -/
theorem cartanExponents_zero_rightFactorGaugeGL {B : Matrix (Fin n) (Fin n) K} (hB : IsUnit B) :
    (rightFactorGaugeGL B).cartanExponents
        (Place.adicOfIrreducible (irreducible_X (R := K))).integers = fun _ ↦ -1 := by
  let P₀ : Place K (RatFunc K) := Place.adicOfIrreducible (irreducible_X (R := K))
  have hX_unif : P₀.valuation.IsUniformizer (RatFunc.X : RatFunc K) :=
    P₀.isUniformizer_iff_ord_eq_one.mpr Place.ord_adicOfIrreducible_X_self
  have hX_mem : (RatFunc.X : RatFunc K) ∈ P₀.integers :=
    P₀.mem_integers_iff_ord_nonneg.mpr
      (by rw [Place.ord_adicOfIrreducible_X_self]; exact zero_le_one)
  let ϖ : P₀.integers := ⟨RatFunc.X, hX_mem⟩
  let π : (RatFunc K)ˣ := Units.mk0 (RatFunc.X : RatFunc K) RatFunc.X_ne_zero
  have hπ : algebraMap P₀.integers (RatFunc K) ϖ = π := (Units.val_mk0 RatFunc.X_ne_zero).symm
  let C : GL (Fin n) (RatFunc K) := (isUnit_charmatrix_map_ratFunc B).unit
  have hC_zero : C.cartanExponents P₀.integers = 0 := by
    refine cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero P₀ C (fun i j ↦ ?_) ?_
    · rw [IsUnit.unit_spec, Matrix.map_apply]
      by_cases hij : i = j
      · subst hij; rw [charmatrix_apply_eq, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
        exact sub_mem hX_mem (P₀.algebraMap_mem_integers _)
      · rw [charmatrix_apply_ne B i j hij, map_neg, RatFunc.algebraMap_C]
        exact neg_mem (P₀.algebraMap_mem_integers _)
    · rw [IsUnit.unit_spec, ← RingHom.mapMatrix_apply, ← RingHom.map_det, ← Matrix.charpoly]
      exact Place.ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd _
        (not_X_dvd_charpoly_of_isUnit hB)
  have hfac : rightFactorGaugeGL B =
      Matrix.GeneralLinearGroup.scalar (Fin n) (π ^ (-1 : ℤ)) * C := by
    ext i j
    rw [coe_rightFactorGaugeGL, rightFactorGaugeRat_eq_inv_X_smul_charmatrix, Units.val_mul,
      Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul,
      Units.val_zpow_eq_zpow_val, _root_.zpow_neg_one, Units.val_mk0, Matrix.smul_apply,
      smul_eq_mul, IsUnit.unit_spec]
  funext i
  rw [hfac, Matrix.GeneralLinearGroup.cartanExponents_scalar_zpow_mul (R := P₀.integers)
    (P₀.irreducible_of_isUniformizer hX_unif) hπ (-1) C i, hC_zero]
  simp

private theorem rightFactorGaugeRat_mem_integers_of_ne_zero (B : Matrix (Fin n) (Fin n) K)
    {p : K[X]} (hp : Irreducible p) (hX : ¬ Associated p X) (i j : Fin n) :
    rightFactorGaugeRat B i j ∈ (Place.adicOfIrreducible hp).integers :=
  rightFactorGaugeRat_mem_integers_of_inv_X_mem (Place.adicOfIrreducible hp)
    ((Place.adicOfIrreducible hp).mem_integers_iff_ord_nonneg.mpr (by
      rw [(Place.adicOfIrreducible hp).ord_inv,
        Place.ord_adicOfIrreducible_X_of_not_associated hp hX, neg_zero])) B i j

/-- At a simple nonzero characteristic root `c` of `B`, the Smith exponents of
`rightFactorGaugeGL B` are `(0, …, 0, 1)`. -/
theorem cartanExponents_adicOfIrreducible_X_sub_C_rightFactorGaugeGL_of_rootMultiplicity_eq_one
    (B : Matrix (Fin n) (Fin n) K) {c : K} (hc : c ≠ 0)
    (hmult : B.charpoly.rootMultiplicity c = 1) :
    (rightFactorGaugeGL B).cartanExponents
        (Place.adicOfIrreducible (irreducible_X_sub_C c)).integers =
      fun i ↦ if i.val + 1 = n then 1 else 0 := by
  let P := Place.adicOfIrreducible (irreducible_X_sub_C c)
  have hnn : ∀ i, 0 ≤ (rightFactorGaugeGL B).cartanExponents P.integers i :=
    (Matrix.GeneralLinearGroup.cartanExponents_nonneg_iff (R := P.integers) _).mpr
      fun i j ↦ ⟨⟨rightFactorGaugeRat B i j,
        rightFactorGaugeRat_mem_integers_of_ne_zero B (irreducible_X_sub_C c)
          (not_associated_X_sub_C_X hc) i j⟩, rfl⟩
  have hsum : ∑ i, (rightFactorGaugeGL B).cartanExponents P.integers i = 1 := by
    rw [sum_cartanExponents_place P, coe_rightFactorGaugeGL,
      ord_adicOfIrreducible_X_sub_C_det_rightFactorGaugeRat B hc, hmult]
    simp
  exact Matrix.GeneralLinearGroup.cartanExponents_eq_single_last_of_nonneg_of_sum_eq_one hnn hsum

/-- At any finite place other than `0` whose irreducible polynomial does not divide `B.charpoly`,
the Smith exponents of `rightFactorGaugeGL B` are all `0`. -/
theorem cartanExponents_adicOfIrreducible_rightFactorGaugeGL_of_not_dvd
    (B : Matrix (Fin n) (Fin n) K) {p : K[X]} (hp : Irreducible p) (hX : ¬ Associated p X)
    (hdvd : ¬ p ∣ B.charpoly) :
    (rightFactorGaugeGL B).cartanExponents (Place.adicOfIrreducible hp).integers = 0 :=
  cartanExponents_eq_zero_of_mem_integers_of_ord_det_eq_zero (Place.adicOfIrreducible hp)
    (rightFactorGaugeGL B) (rightFactorGaugeRat_mem_integers_of_ne_zero B hp hX) (by
      rw [coe_rightFactorGaugeGL, ord_adicOfIrreducible_det_rightFactorGaugeRat B hp hX,
        multiplicity_eq_zero_of_not_dvd hdvd, Nat.cast_zero])

open scoped Classical in
/-- Complete classification of the local Smith exponents of `rightFactorGaugeGL B` across all
places of `K(X)` when `B` has distinct nonzero eigenvalues `a : Fin n → K`. -/
theorem cartanExponents_rightFactorGaugeGL_of_charpoly_eq_prod {B : Matrix (Fin n) (Fin n) K}
    {a : Fin n → K} (hB : B.charpoly = ∏ j, (X - C (a j)))
    (hinj : Function.Injective a) (ha : ∀ j, a j ≠ 0) (P : Place K (RatFunc K)) :
    (rightFactorGaugeGL B).cartanExponents P.integers =
      if P = Place.adicOfIrreducible (irreducible_X (R := K)) then fun _ ↦ -1
      else if ∃ j, P = Place.adicOfIrreducible (irreducible_X_sub_C (a j)) then
        fun i : Fin n ↦ if i.val + 1 = n then 1 else 0
      else 0 := by
  have hBunit : IsUnit B := by
    rw [isUnit_iff_isUnit_det]
    have hdet := Matrix.det_eq_sign_charpoly_coeff B
    rw [coeff_zero_eq_eval_zero, hB, eval_prod] at hdet; rw [hdet]
    exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by simpa using ha j)).isUnit
  by_cases hP0 : P = Place.adicOfIrreducible (irreducible_X (R := K))
  · subst hP0; simpa using cartanExponents_zero_rightFactorGaugeGL hBunit
  · rw [ite_eq_right hP0]
    by_cases hPa : ∃ j, P = Place.adicOfIrreducible (irreducible_X_sub_C (a j))
    · obtain ⟨j, rfl⟩ := hPa
      rw [ite_eq_left ⟨j, rfl⟩]
      have hfilt : ({i ∈ Finset.univ | a i = a j} : Finset (Fin n)) = {j} := by
        ext k; simp [hinj.eq_iff]
      have hmult : B.charpoly.rootMultiplicity (a j) = 1 := by
        rw [hB, Polynomial.rootMultiplicity_prod_X_sub_C_map, hfilt, Finset.card_singleton]
      exact cartanExponents_adicOfIrreducible_X_sub_C_rightFactorGaugeGL_of_rootMultiplicity_eq_one
        B (ha j) hmult
    · rw [ite_eq_right hPa]
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨p, hp, rfl⟩
      · exact cartanExponents_infty_rightFactorGaugeGL B
      · have hX : ¬ Associated p X := fun h ↦
          hP0 ((Place.adicOfIrreducible_eq_adicOfIrreducible_iff hp irreducible_X).mpr h)
        have hndvd : ¬ p ∣ B.charpoly := fun hdvd ↦ by
          obtain ⟨j, -, hj⟩ := (irreducible_iff_prime.mp hp).exists_mem_finset_dvd (hB ▸ hdvd)
          exact hPa ⟨j, (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hp
            (irreducible_X_sub_C (a j))).mpr (hp.associated_of_dvd (irreducible_X_sub_C _) hj)⟩
        exact cartanExponents_adicOfIrreducible_rightFactorGaugeGL_of_not_dvd B hp hX hndvd

end SmithTypes

end Matrix
