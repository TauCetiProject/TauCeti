/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Cubic.BinaryForm
public import TauCeti.LinearAlgebra.Matrix.MaximalMinor
public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
public import TauCeti.LinearAlgebra.QuadraticForm.Matrix
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Pairs of ternary quadratic forms

A pair of ternary quadratic forms is the coordinate data of the quadratic map in a cubic
resolvent of a quartic ring. Changes of the three input coordinates act by simultaneous
congruence, and changes of the two output coordinates mix the forms. The binary cubic
resolvent form of a pair `(A, B)` is the half-discriminant of the pencil `x A - y B`. Its
binary cubic discriminant is the discriminant of the pair. The construction works over
any commutative ring, including in characteristic two and on the zero-discriminant locus.

For the action and determinant invariant, see M. Bhargava, *Higher composition laws III:
The parametrization of quartic rings*, Ann. of Math. **159** (2004), §3.1, pp. 1339–1340.
The pencil uses the minus sign of M. Bhargava and A. Shankar, *Binary quartic forms having
bounded invariants, and the boundedness of the average rank of elliptic curves*, §2.6.
-/

public section

open Matrix MvPolynomial
open scoped Matrix

namespace TauCeti

/-- A pair of ternary quadratic forms over `R`, ordered as the first and second forms of a
quadratic pencil. Its entries are Mathlib quadratic forms, so cross terms require no division. -/
@[ext]
structure TernaryQuadraticPair (R : Type*) [CommRing R] where
  /-- The member of the pair at the given index. -/
  form : Fin 2 → QuadraticForm R (Fin 3 → R)

namespace TernaryQuadraticPair

variable {R : Type*} [CommRing R]

/-- Simultaneous change of the three input variables by the transpose of `M`. -/
def congr (P : TernaryQuadraticPair R) (M : Matrix (Fin 3) (Fin 3) R) : TernaryQuadraticPair R :=
  ⟨fun i ↦ (P.form i).comp Mᵀ.mulVecLin⟩

/-- The forms of the transformed pair are obtained by precomposition. -/
@[simp]
theorem congr_form (P : TernaryQuadraticPair R) (M : Matrix (Fin 3) (Fin 3) R) (i : Fin 2) :
    (P.congr M).form i = (P.form i).comp Mᵀ.mulVecLin := (rfl)

/-- Linear combinations of the two forms, with coefficients given by the rows of `N`. -/
def mix (P : TernaryQuadraticPair R) (N : Matrix (Fin 2) (Fin 2) R) : TernaryQuadraticPair R :=
  ⟨fun i ↦ N i 0 • P.form 0 + N i 1 • P.form 1⟩

/-- The form at row `i` of a mixed pair is the corresponding linear combination. -/
@[simp]
theorem mix_form (P : TernaryQuadraticPair R) (N : Matrix (Fin 2) (Fin 2) R) (i : Fin 2) :
    (P.mix N).form i = N i 0 • P.form 0 + N i 1 • P.form 1 := (rfl)

/-- The identity coordinate change fixes the pair. -/
@[simp]
theorem congr_one (P : TernaryQuadraticPair R) :
    P.congr (1 : Matrix (Fin 3) (Fin 3) R) = P := by
  ext i x
  simp [QuadraticMap.comp_apply]

/-- Successive congruences compose by matrix multiplication. -/
theorem congr_congr (P : TernaryQuadraticPair R) (M N : Matrix (Fin 3) (Fin 3) R) :
    (P.congr N).congr M = P.congr (M * N) := by
  ext i x
  simp [QuadraticMap.comp_apply, transpose_mul]

/-- The identity mixing matrix fixes the pair. -/
@[simp]
theorem mix_one (P : TernaryQuadraticPair R) :
    P.mix (1 : Matrix (Fin 2) (Fin 2) R) = P := by
  ext i x
  fin_cases i <;> simp

/-- Successive mixings compose by matrix multiplication. -/
theorem mix_mix (P : TernaryQuadraticPair R) (M N : Matrix (Fin 2) (Fin 2) R) :
    (P.mix N).mix M = P.mix (M * N) := by
  ext i x
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Mixing the forms commutes with simultaneous congruence. -/
theorem mix_congr (P : TernaryQuadraticPair R) (M : Matrix (Fin 3) (Fin 3) R)
    (N : Matrix (Fin 2) (Fin 2) R) : (P.congr M).mix N = (P.mix N).congr M := by
  ext i x
  simp [QuadraticMap.comp_apply]

/-- The change-of-coordinates action on ternary pairs. -/
instance : MulAction (GL (Fin 3) R × GL (Fin 2) R) (TernaryQuadraticPair R) where
  smul g P := (P.congr g.1).mix g.2
  one_smul P := by
    -- The action's simp API is available after this instance is constructed.
    change (P.congr (1 : Matrix (Fin 3) (Fin 3) R)).mix 1 = P
    simp
  mul_smul g h P := by
    -- Expose the two operations defining the action while constructing the instance.
    change (P.congr ((g * h).1 : Matrix (Fin 3) (Fin 3) R)).mix (g * h).2 =
      (((P.congr h.1).mix h.2).congr g.1).mix g.2
    rw [← mix_congr, congr_congr, mix_mix]
    rfl

/-- The two factors act by congruence and by mixing, respectively. -/
theorem smul_eq_mix_congr (g : GL (Fin 3) R × GL (Fin 2) R) (P : TernaryQuadraticPair R) :
    g • P = (P.congr g.1).mix g.2 := (rfl)

noncomputable section

/-- The two rows of coefficients in the order `x₀², x₀x₁, x₀x₂, x₁², x₁x₂, x₂²`. -/
def coefficientRows (P : TernaryQuadraticPair R) : Matrix (Fin 2) (Fin 6) R :=
  of fun i ↦
    let A := (P.form i).coefficientMatrix (Pi.basisFun R (Fin 3))
    ![A 0 0, A 0 1, A 0 2, A 1 1, A 1 2, A 2 2]

/-- Construct a pair from two rows of coefficients in the order of `coefficientRows`. -/
def ofCoefficientRows (A : Matrix (Fin 2) (Fin 6) R) : TernaryQuadraticPair R :=
  ⟨fun i ↦ (!![A i 0, A i 1, A i 2; 0, A i 3, A i 4; 0, 0, A i 5]).toQuadraticForm'⟩

/-- Each row gives the six coefficients of the corresponding quadratic form. -/
@[simp]
theorem ofCoefficientRows_form_apply (A : Matrix (Fin 2) (Fin 6) R) (i : Fin 2) (x : Fin 3 → R) :
    (ofCoefficientRows A).form i x =
      A i 0 * x 0 ^ 2 + A i 1 * x 0 * x 1 + A i 2 * x 0 * x 2 +
      A i 3 * x 1 ^ 2 + A i 4 * x 1 * x 2 + A i 5 * x 2 ^ 2 := by
  simp [ofCoefficientRows, toQuadraticForm'_apply_eq_sum_sum, Fin.sum_univ_three]
  ring

/-- Reading the coefficient rows after constructing the pair recovers the original rows. -/
@[simp]
theorem coefficientRows_ofCoefficientRows (A : Matrix (Fin 2) (Fin 6) R) :
    (ofCoefficientRows A).coefficientRows = A := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases j <;>
    simp [coefficientRows, QuadraticForm.coefficientMatrix_apply, QuadraticMap.polar] <;> ring

/-- The coefficient rows determine the pair. -/
@[simp]
theorem ofCoefficientRows_coefficientRows (P : TernaryQuadraticPair R) :
    ofCoefficientRows P.coefficientRows = P := by
  ext i x
  have h := QuadraticForm.baseChangeForm_apply (P.form i) R x
  simp only [QuadraticForm.baseChangeForm_self, Algebra.algebraMap_self, RingHom.coe_id,
    Matrix.map_id] at h
  rw [ofCoefficientRows_form_apply, h]
  have below (a b : Fin 3) (hab : b < a) :
      (P.form i).coefficientMatrix (Pi.basisFun R (Fin 3)) a b = 0 := by
    simp [QuadraticForm.coefficientMatrix_apply, ne_of_gt hab, not_lt_of_gt hab]
  simp [coefficientRows, dotProduct, mulVec, Fin.sum_univ_three,
    below 1 0 (by decide), below 2 0 (by decide), below 2 1 (by decide)]
  ring

private theorem coefficientMatrix_mix_form (P : TernaryQuadraticPair R)
    (N : Matrix (Fin 2) (Fin 2) R) (t : Fin 2) (j k : Fin 3) :
    ((P.mix N).form t).coefficientMatrix (Pi.basisFun R (Fin 3)) j k =
      N t 0 * (P.form 0).coefficientMatrix (Pi.basisFun R (Fin 3)) j k +
        N t 1 * (P.form 1).coefficientMatrix (Pi.basisFun R (Fin 3)) j k := by
  simp only [mix_form, QuadraticForm.coefficientMatrix_apply]
  split_ifs <;> simp [QuadraticMap.polar_add, QuadraticMap.polar_smul]

/-- Mixing the forms acts on the coefficient rows by left multiplication. -/
theorem coefficientRows_mix (P : TernaryQuadraticPair R) (N : Matrix (Fin 2) (Fin 2) R) :
    (P.mix N).coefficientRows = N * P.coefficientRows := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases j <;>
    simp only [coefficientRows, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two,
      coefficientMatrix_mix_form] <;> rfl

/-- The content of an integral pair is the nonnegative gcd of the maximal minors of its
coefficient rows. -/
def content (P : TernaryQuadraticPair ℤ) : ℤ := P.coefficientRows.minorGcd

/-- The content is the maximal-minor gcd in the six monomial coordinates. -/
theorem content_def (P : TernaryQuadraticPair ℤ) : P.content = P.coefficientRows.minorGcd := (rfl)

/-- Invertible mixing preserves the content of an integral pair. -/
@[simp]
theorem content_mix (P : TernaryQuadraticPair ℤ) (g : GL (Fin 2) ℤ) :
    (P.mix g).content = P.content := by
  rw [content_def, coefficientRows_mix, minorGcd_unit_mul, content_def]

/-- Each ordered maximal minor of the coefficient rows has determinant weight one under mixing. -/
theorem plucker_coefficientRows_mix (P : TernaryQuadraticPair R) (N : Matrix (Fin 2) (Fin 2) R)
    (s : Set.powersetCard (Fin 6) 2) :
    plucker (P.mix N).coefficientRows.row s = N.det * plucker P.coefficientRows.row s := by
  rw [coefficientRows_mix]
  have h : (N * P.coefficientRows).row = fun i ↦ ∑ j, N i j • P.coefficientRows.row j := by
    funext i k
    simp [Matrix.mul_apply, Finset.sum_apply]
  rw [h, plucker_sum_smul]

/-- An integral matrix representative of the pencil `x A - y B` over the binary polynomial ring. -/
private def pencilMatrix (P : TernaryQuadraticPair R) : Matrix (Fin 3) (Fin 3)
    (MvPolynomial (Fin 2) R) :=
  (X 0 : MvPolynomial (Fin 2) R) • ((P.form 0).coefficientMatrix (Pi.basisFun R _)).map C -
    (X 1 : MvPolynomial (Fin 2) R) • ((P.form 1).coefficientMatrix (Pi.basisFun R _)).map C

private theorem isHomogeneous_halfDet_pencilMatrix (P : TernaryQuadraticPair R) :
    P.pencilMatrix.halfDet.IsHomogeneous 3 := by
  have entry (i j : Fin 3) : (P.pencilMatrix i j).IsHomogeneous 1 := by
    simp only [pencilMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [mul_comm (X 0), mul_comm (X 1)]
    exact (isHomogeneous_C_mul_X _ (0 : Fin 2)).sub (isHomogeneous_C_mul_X _ (1 : Fin 2))
  have off (i j : Fin 3) : (P.pencilMatrix i j + P.pencilMatrix j i).IsHomogeneous 1 :=
    (entry i j).add (entry j i)
  rw [halfDet_fin_three]
  have diagonal := ((((entry 0 0).C_mul 4).mul (entry 1 1)).mul (entry 2 2))
  have cross := ((off 0 1).mul (off 0 2)).mul (off 1 2)
  exact (((diagonal.add cross).sub ((entry 0 0).mul ((off 1 2).pow 2))).sub
    ((entry 1 1).mul ((off 0 2).pow 2))).sub ((entry 2 2).mul ((off 0 1).pow 2))

/-- The binary cubic form obtained from the half-discriminant of the pencil `x A - y B`.
When `2` is invertible, this is four times the determinant of the pencil of Gram matrices. -/
def resolventForm (P : TernaryQuadraticPair R) : Cubic R :=
  (Cubic.isHomogeneous_iff_exists_homogenize_toPoly.mp
    P.isHomogeneous_halfDet_pencilMatrix).choose

private theorem homogenize_resolventForm_eq_halfDet (P : TernaryQuadraticPair R) :
    P.resolventForm.toPoly.homogenize 3 = P.pencilMatrix.halfDet :=
  (Cubic.isHomogeneous_iff_exists_homogenize_toPoly.mp
    P.isHomogeneous_halfDet_pencilMatrix).choose_spec

private theorem toQuadraticForm'_pencilMatrix (P : TernaryQuadraticPair R) :
    P.pencilMatrix.toQuadraticForm' =
      (X 0 : MvPolynomial (Fin 2) R) •
          QuadraticForm.baseChangeForm (P.form 0) (MvPolynomial (Fin 2) R) -
        (X 1 : MvPolynomial (Fin 2) R) •
          QuadraticForm.baseChangeForm (P.form 1) (MvPolynomial (Fin 2) R) := by
  refine QuadraticMap.ext fun x ↦ ?_
  simp only [pencilMatrix, sub_eq_add_neg, toQuadraticForm'_add, toQuadraticForm'_neg,
    toQuadraticForm'_smul, add_apply, neg_apply, smul_apply, QuadraticForm.baseChangeForm_apply,
    toQuadraticForm'_apply, MvPolynomial.algebraMap_eq]

/-- The resolvent as a homogeneous polynomial is the half-discriminant of the signed pencil,
in the standard basis over the binary polynomial ring. -/
theorem homogenize_resolventForm (P : TernaryQuadraticPair R) :
    P.resolventForm.toPoly.homogenize 3 =
      ((X 0 : MvPolynomial (Fin 2) R) •
          QuadraticForm.baseChangeForm (P.form 0) (MvPolynomial (Fin 2) R) -
        (X 1 : MvPolynomial (Fin 2) R) •
          QuadraticForm.baseChangeForm (P.form 1) (MvPolynomial (Fin 2) R)).halfDiscr
            (Pi.basisFun _ (Fin 3)) := by
  rw [homogenize_resolventForm_eq_halfDet, ← toQuadraticForm'_pencilMatrix]
  rw [QuadraticForm.halfDiscr_eq_halfDet _ (q := P.pencilMatrix.toQuadraticForm') rfl]
  simp [LinearMap.BilinForm.toMatrix, LinearMap.toMatrix₂_basisFun]

private theorem pencilMatrix_mix (P : TernaryQuadraticPair R) (N : Matrix (Fin 2) (Fin 2) R) :
    (P.mix N).pencilMatrix =
      P.pencilMatrix.map (TauCeti.polynomialAction !![N 0 0, -N 0 1; -N 1 0, N 1 1]) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [pencilMatrix, Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    map_sub, map_mul, TauCeti.polynomialAction_X, Fin.sum_univ_two, of_apply, Fin.isValue,
    cons_val_zero, cons_val_one, coefficientMatrix_mix_form,
    algHom_C, algebraMap_eq, map_neg, map_add]
  ring

/-- Mixing the two forms substitutes `(N₀₀ x - N₁₀ y, -N₀₁ x + N₁₁ y)` in the resolvent. -/
theorem resolventForm_mix (P : TernaryQuadraticPair R) (N : Matrix (Fin 2) (Fin 2) R) :
    (P.mix N).resolventForm =
      P.resolventForm.polynomialAction !![N 0 0, -N 0 1; -N 1 0, N 1 1] := by
  apply Cubic.homogenize_toPoly_injective
  dsimp only
  rw [homogenize_resolventForm_eq_halfDet, Cubic.homogenize_toPoly_polynomialAction,
    homogenize_resolventForm_eq_halfDet, pencilMatrix_mix]
  exact (map_halfDet (TauCeti.polynomialAction !![N 0 0, -N 0 1; -N 1 0, N 1 1]).toRingHom
    P.pencilMatrix).symm

private theorem toQuadraticForm'_pencilMatrix_congr (P : TernaryQuadraticPair R)
    (M : Matrix (Fin 3) (Fin 3) R) :
    (P.congr M).pencilMatrix.toQuadraticForm' =
      ((M.map C) * P.pencilMatrix * (M.map C)ᵀ).toQuadraticForm' := by
  refine QuadraticMap.ext fun x ↦ ?_
  have h (i : Fin 2) := QuadraticForm.baseChangeForm_map_mulVec
    (q := (P.congr M).form i) (q' := P.form i) (P := Mᵀ)
    (fun _ ↦ rfl) (MvPolynomial (Fin 2) R) x
  rw [toQuadraticForm'_pencilMatrix, toQuadraticForm'_apply]
  have hmul := Matrix.dotProduct_transpose_mul_mul_mulVec (M.map C)ᵀ P.pencilMatrix
    (M.map C)ᵀ x x
  rw [transpose_transpose] at hmul
  rw [hmul, ← toQuadraticForm'_apply, toQuadraticForm'_pencilMatrix]
  simp only [sub_apply, smul_apply]
  simp only [transpose_map, algebraMap_eq] at h
  rw [h 0, h 1]

/-- Simultaneous congruence multiplies the resolvent polynomial by the square of the determinant. -/
theorem homogenize_resolventForm_congr (P : TernaryQuadraticPair R)
    (M : Matrix (Fin 3) (Fin 3) R) :
    (P.congr M).resolventForm.toPoly.homogenize 3 =
      C (M.det ^ 2) * P.resolventForm.toPoly.homogenize 3 := by
  rw [homogenize_resolventForm_eq_halfDet, homogenize_resolventForm_eq_halfDet]
  have h (A : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin 2) R)) :
      A.toQuadraticForm'.halfDiscr (Pi.basisFun _ (Fin 3)) = A.halfDet := by
    rw [QuadraticForm.halfDiscr_eq_halfDet _ (q := A.toQuadraticForm') rfl]
    simp [LinearMap.BilinForm.toMatrix, LinearMap.toMatrix₂_basisFun]
  rw [← h, toQuadraticForm'_pencilMatrix_congr, h]
  simpa [RingHom.map_det, ← map_pow] using
    halfDet_transpose_mul_mul P.pencilMatrix (M.map C)ᵀ

/-- Simultaneous congruence multiplies each resolvent coefficient by `det(M)^2`. -/
theorem resolventForm_congr (P : TernaryQuadraticPair R) (M : Matrix (Fin 3) (Fin 3) R) :
    (P.congr M).resolventForm =
      ⟨M.det ^ 2 * P.resolventForm.a, M.det ^ 2 * P.resolventForm.b,
        M.det ^ 2 * P.resolventForm.c, M.det ^ 2 * P.resolventForm.d⟩ := by
  apply Cubic.homogenize_toPoly_injective
  dsimp only
  rw [homogenize_resolventForm_congr]
  simp only [Cubic.homogenize_toPoly, map_mul]
  ring

/-- Evaluation of the binary resolvent at `(x, y) gives the half-discriminant of `x A - y B`
in the original coefficient ring. -/
theorem eval_resolventForm (P : TernaryQuadraticPair R) (x : Fin 2 → R) :
    MvPolynomial.eval x (P.resolventForm.toPoly.homogenize 3) =
      (x 0 • P.form 0 - x 1 • P.form 1).halfDiscr (Pi.basisFun R (Fin 3)) := by
  rw [homogenize_resolventForm_eq_halfDet, map_halfDet]
  have h : (P.pencilMatrix.map (MvPolynomial.eval x)).toQuadraticForm' =
      x 0 • P.form 0 - x 1 • P.form 1 := by
    have hmap : P.pencilMatrix.map (MvPolynomial.eval x) =
        x 0 • (P.form 0).coefficientMatrix (Pi.basisFun R (Fin 3)) -
          x 1 • (P.form 1).coefficientMatrix (Pi.basisFun R (Fin 3)) := by
      refine Matrix.ext fun i j ↦ ?_
      simp [pencilMatrix]
    rw [hmap, sub_eq_add_neg, toQuadraticForm'_add, toQuadraticForm'_neg,
      toQuadraticForm'_smul, toQuadraticForm'_smul]
    refine QuadraticMap.ext fun v ↦ ?_
    have hcoeff (i : Fin 2) := QuadraticForm.baseChangeForm_apply (P.form i) R v
    simp only [QuadraticForm.baseChangeForm_self, Algebra.algebraMap_self, RingHom.coe_id,
      Matrix.map_id] at hcoeff
    simp only [add_apply, neg_apply, smul_apply, toQuadraticForm'_apply, ← hcoeff, sub_eq_add_neg]
  rw [← h, QuadraticForm.halfDiscr_eq_halfDet _ (q :=
    (P.pencilMatrix.map (MvPolynomial.eval x)).toQuadraticForm') rfl]
  simp [LinearMap.BilinForm.toMatrix, LinearMap.toMatrix₂_basisFun]

/-- Where `2` is invertible, the resolvent evaluates to four times the Gram determinant. -/
theorem eval_resolventForm_eq_four_mul_discr' [Invertible (2 : R)]
    (P : TernaryQuadraticPair R) (x : Fin 2 → R) :
    MvPolynomial.eval x (P.resolventForm.toPoly.homogenize 3) =
      4 * (x 0 • P.form 0 - x 1 • P.form 1).discr' := by
  rw [eval_resolventForm]
  have h := QuadraticForm.two_mul_halfDiscr (by decide : Odd (Fintype.card (Fin 3)))
    (x 0 • P.form 0 - x 1 • P.form 1) (Pi.basisFun R (Fin 3))
  rw [QuadraticForm.polarDiscr_def, QuadraticForm.det_toMatrix_polarBilin,
    QuadraticForm.discr_eq_discr'] at h
  apply (isUnit_of_invertible (2 : R)).mul_left_cancel
  rw [h, Fintype.card_fin]
  ring

/-- The leading coefficient is the half-discriminant of the first form in the standard basis. -/
@[simp]
theorem resolventForm_a (P : TernaryQuadraticPair R) :
    P.resolventForm.a = (P.form 0).halfDiscr (Pi.basisFun R (Fin 3)) := by
  simpa [Cubic.homogenize_toPoly] using P.eval_resolventForm ![1, 0]

/-- The discriminant of a ternary quadratic pair, computed on its binary cubic resolvent form. -/
def discr (P : TernaryQuadraticPair R) : R := P.resolventForm.discr

/-- The pair discriminant is the discriminant of its cubic resolvent form. -/
theorem discr_def (P : TernaryQuadraticPair R) : P.discr = P.resolventForm.discr := (rfl)

/-- Mixing the pair multiplies the discriminant by the sixth power of the determinant. -/
theorem discr_mix (P : TernaryQuadraticPair R) (N : Matrix (Fin 2) (Fin 2) R) :
    (P.mix N).discr = N.det ^ 6 * P.discr := by
  rw [discr_def, resolventForm_mix, Cubic.discr_polynomialAction, discr_def]
  simp [det_fin_two]

/-- Simultaneous congruence multiplies the discriminant by the eighth power of the determinant. -/
theorem discr_congr (P : TernaryQuadraticPair R) (M : Matrix (Fin 3) (Fin 3) R) :
    (P.congr M).discr = M.det ^ 8 * P.discr := by
  simp only [discr_def, resolventForm_congr, Cubic.discr]
  ring

/-- The discriminant is a relative invariant of weights `8` and `6` for the two group factors. -/
theorem discr_smul (g : GL (Fin 3) R × GL (Fin 2) R) (P : TernaryQuadraticPair R) :
    (g • P).discr = (g.1 : Matrix (Fin 3) (Fin 3) R).det ^ 8 *
      (g.2 : Matrix (Fin 2) (Fin 2) R).det ^ 6 * P.discr := by
  rw [smul_eq_mix_congr, discr_mix, discr_congr]
  ring

/-- The Veronese form `x₀x₂ - x₁²` paired with the five coefficients of a binary quartic
gives its signed monic cubic resolvent. -/
example (a b c d e : R) :
    (ofCoefficientRows !![0, 0, 1, -1, 0, 0; a, b, 0, c, d, e]).resolventForm =
      ⟨1, c, b * d - 4 * a * e, a * d ^ 2 + b ^ 2 * e - 4 * a * c * e⟩ := by
  apply Cubic.homogenize_toPoly_injective
  dsimp only
  rw [homogenize_resolventForm_eq_halfDet, Matrix.halfDet_fin_three, Cubic.homogenize_toPoly]
  norm_num [pencilMatrix, QuadraticForm.coefficientMatrix_apply, QuadraticMap.polar, map_ofNat]
  ring

end

end TernaryQuadraticPair
end TauCeti
