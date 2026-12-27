/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basis
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.QuadraticForm.IsometryEquiv
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Determinant
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.Data.Matrix.DotProduct
import TauCeti.LinearAlgebra.Matrix.BilinearForm
import TauCeti.LinearAlgebra.Matrix.Alternating.ModIdeal
import TauCeti.LinearAlgebra.QuadraticForm.Basic
import TauCeti.LinearAlgebra.QuadraticForm.Standard

/-!
# Full polarization and the matrix of a quadratic form

The matrix `Q.toMatrix b` uses the half-polarization, so its diagonal coefficients are the
quadratic coefficients. The matrix of the full polarization is twice this matrix. Its determinant
therefore differs from the quadratic discriminant by `2` to the dimension, including dimension
zero. These formulas make the convention explicit when changing between bilinear and quadratic
Gram determinants.

Without `2` invertible, a quadratic form `q` is still `x ↦ xᵀ M x` in the coordinates of a basis
`b` indexed by a linearly ordered type, for its upper triangular *coefficient matrix* `M`
(`QuadraticForm.coefficientMatrix`): the diagonal entries are the values `q(bᵢ)`, the entries above
the diagonal are the polar values `q(bᵢ + bⱼ) - q(bᵢ) - q(bⱼ)`, and the entries below it are `0`
(`QuadraticForm.coefficientMatrix_apply`). The matrix of the full polarization is then `M + Mᵀ`
(`QuadraticForm.toMatrix_polarBilin_eq_coefficientMatrix_add_transpose`). For a form on `R^ι`,
reading `M` in an `R`-algebra `A` gives the form `q_A` on `A^ι` with the same coefficients
(`QuadraticForm.baseChangeForm`). Mathlib's `QuadraticForm.baseChange` instead lives on
`A ⊗[R] R^ι` and assumes `2` invertible.
A matrix `P` with `q'(P x) = q(x)` over `R` satisfies `q'_A(P x) = q_A(x)` over every `A`
(`QuadraticForm.baseChangeForm_map_mulVec`): the matrix `Pᵀ M' P - M` has vanishing quadratic
expression, so it is alternating (`Matrix.isAltMod_bot_iff`) and stays alternating over `A`. This
holds in characteristic two, where `q` is not determined by its polar form.

## Main declarations

* `QuadraticForm.toMatrix_polarBilin` and `QuadraticForm.det_toMatrix_polarBilin`: the full
  polar matrix and its determinant.
* `QuadraticForm.coefficientMatrix` and `QuadraticForm.coefficientMatrix_apply`: the upper
  triangular coefficient matrix of a quadratic form in an ordered basis.
* `QuadraticForm.toMatrix_polarBilin_eq_coefficientMatrix_add_transpose`: the full polar matrix is
  `M + Mᵀ`, with no assumption on `2`.
* `QuadraticForm.baseChangeForm`, `QuadraticForm.baseChangeForm_apply` and
  `QuadraticForm.baseChangeForm_self`: the form with the same coefficients over an `R`-algebra.
* `QuadraticForm.baseChangeForm_fin_two_apply`: `q_A` of a binary form in terms of the
  coefficients of `q`.
* `QuadraticForm.baseChangeForm_algebraMap_comp`,
  `QuadraticForm.polar_baseChangeForm_algebraMap_comp`: `q_A` and its polar form restrict to `q` and
  its polar form on vectors with coordinates in `R`.
* `QuadraticForm.baseChangeForm_algHom_comp`, `QuadraticForm.polar_baseChangeForm_algHom_comp`:
  `q_A` and its polar form are natural in the `R`-algebra `A`.
* `QuadraticForm.det_polar_comp_eq_map_det`: a map which carries polar values along a ring map `φ`
  carries Gram determinants along `φ`.
* `QuadraticForm.baseChangeForm_map_mulVec`: a matrix carrying `q` to `q'` over `R` carries `q_A`
  to `q'_A` over every `R`-algebra `A`.
* `QuadraticForm.baseChangeForm_map_mulVec_of_algHom`: a matrix carrying `q_A` to `q'_A` over `A`
  carries `q_B` to `q'_B` after mapping along `A →ₐ[R] B`.
* `QuadraticForm.eq_baseChangeForm_of_coefficientMatrix_map`: `q_A` is the form whose coefficients
  are the images of those of `q`.
* `QuadraticForm.baseChangeForm_zero`, `QuadraticForm.baseChangeForm_add`,
  `QuadraticForm.baseChangeForm_sum` and `QuadraticForm.baseChangeForm_proj`: `q ↦ q_A` is
  additive and sends the coordinate product `xᵢ xⱼ` to `xᵢ xⱼ`.
* `QuadraticForm.coefficientMatrix_baseChangeForm`: the coefficient matrix of `q_A` is that of `q`
  read in `A`.
* `Matrix.toMatrix_polarBilin_toQuadraticForm'`: the full polar matrix of `x ↦ xᵀ M x` is
  `M + Mᵀ`, with no assumption on `2`.
* `QuadraticMap.map_add_inv_toMatrix'_mulVec`: completing the square,
  `Q (x + A⁻¹ y) = Q x + x ⬝ᵥ y + Q (A⁻¹ y)` for `A` the Gram matrix of the polar form of `Q`.
* `QuadraticMap.map_inv_toMatrix'_mulVec_eq_sum`: in coordinates `x = U x'` diagonalizing `Q` as
  `∑ wᵢ x'ᵢ²`, `Q (A⁻¹ y) = ∑ (Uᵀ y)ᵢ² / (4 wᵢ)`.
* `QuadraticMap.det_toMatrix'_polarBilin_smul_proj_zero_zero`: the one-variable form `x ↦ a x₀²`
  has polar determinant `2a`.
* `QuadraticMap.toMatrix'_polarBilin_weightedSumSquares` and
  `QuadraticMap.det_toMatrix'_polarBilin_weightedSumSquares`: the diagonal form `∑ aᵢ xᵢ²` has
  polar Gram matrix `diagonal (2 a)`, of determinant `∏ 2 aᵢ`.
* `QuadraticMap.det_toMatrix'_polarBilin_smul`: scaling a form by `t` multiplies its polar
  determinant by `t ^ card ι`.
* `QuadraticMap.pow_finrank_mul_det_sq_eq_one_of_isometryEquiv_smul`: an isometry `e` from `Q` to
  `t Q`, for `Q` with nondegenerate polar form, satisfies `t ^ finrank * (det e) ^ 2 = 1`.
* `QuadraticMap.toMatrix'_polarBilin_comp_mulVecLin`: the polar Gram matrix of `Q ∘ M` is
  `Mᵀ A M`, for any rectangular matrix `M`.
* `QuadraticMap.isHermitian_toMatrix'_polarBilin`: the polar Gram matrix is symmetric.
* `QuadraticMap.isometryEquivCompMulVecLin`: for an orthogonal matrix `U`, the change of variables
  `x ↦ U x` as an isometric equivalence `Q ∘ U ≃ Q`, with inverse `x ↦ Uᵀ x`.
* `QuadraticMap.polar_eq_dotProduct_toMatrix'_mulVec`: `B_Q (x, y) = x ⬝ᵥ A y`.
-/

public section

namespace QuadraticForm

variable {R V ι : Type*} [CommRing R] [Invertible (2 : R)]
  [AddCommGroup V] [Module R V] [Fintype ι] [DecidableEq ι]

/-- The full polar matrix is twice the quadratic Gram matrix. -/
theorem toMatrix_polarBilin (Q : QuadraticForm R V) (b : Module.Basis ι R V) :
    LinearMap.BilinForm.toMatrix b Q.polarBilin = (2 : R) • Q.toMatrix b := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply, Matrix.smul_apply, QuadraticForm.toMatrix,
    LinearMap.toMatrix₂_apply]
  have h := congrArg (fun B : LinearMap.BilinForm R V => B (b i) (b j))
    (QuadraticMap.two_nsmul_associated R Q)
  simpa only [LinearMap.add_apply, two_nsmul, Matrix.smul_apply, smul_eq_mul, two_mul] using h.symm

/-- The determinant of the full polar matrix is `2^dim` times the quadratic discriminant. -/
theorem det_toMatrix_polarBilin (Q : QuadraticForm R V) (b : Module.Basis ι R V) :
    (LinearMap.BilinForm.toMatrix b Q.polarBilin).det =
      (2 : R) ^ Fintype.card ι * Q.discr b := by
  rw [toMatrix_polarBilin, Matrix.det_smul, QuadraticForm.discr]

end QuadraticForm

open scoped Matrix

namespace QuadraticForm

section Coefficients

variable {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V] [Fintype ι] [LinearOrder ι]

/-- The **coefficient matrix** of a quadratic form `q` in a basis `b` indexed by a linearly ordered
type: the upper triangular matrix `M` with `q(Σ xᵢ bᵢ) = xᵀ M x`, from Mathlib's
`QuadraticMap.toBilin`. -/
noncomputable def coefficientMatrix (q : QuadraticForm R V) (b : Module.Basis ι R V) :
    Matrix ι ι R :=
  LinearMap.toMatrix₂ b b (q.toBilin b)

/-- The entries of the coefficient matrix: `q(bᵢ)` on the diagonal, the polar value
`q(bᵢ + bⱼ) - q(bᵢ) - q(bⱼ)` above it and `0` below it. -/
theorem coefficientMatrix_apply (q : QuadraticForm R V) (b : Module.Basis ι R V) (i j : ι) :
    coefficientMatrix q b i j =
      if i = j then q (b i) else if i < j then QuadraticMap.polar q (b i) (b j) else 0 := by
  rw [coefficientMatrix, LinearMap.toMatrix₂_apply, QuadraticMap.toBilin_apply]

/-- The coefficient matrix is additive in the form. -/
@[simp]
theorem coefficientMatrix_add (q q' : QuadraticForm R V) (b : Module.Basis ι R V) :
    coefficientMatrix (q + q') b = coefficientMatrix q b + coefficientMatrix q' b := by
  ext k l
  simp only [coefficientMatrix_apply, Matrix.add_apply]
  split_ifs <;> simp [QuadraticMap.polar_add]

/-- The coefficient matrix of the coordinate product `xᵢ xⱼ` has a single entry `1`, in position
`(min i j, max i j)`. -/
@[simp]
theorem coefficientMatrix_proj (i j : ι) :
    coefficientMatrix (QuadraticMap.proj (R := R) i j) (Pi.basisFun R ι) =
      Matrix.single (min i j) (max i j) 1 := by
  ext k l
  simp only [coefficientMatrix_apply, QuadraticMap.polar, QuadraticMap.proj_apply,
    Pi.basisFun_apply, Pi.add_apply, Pi.single_apply, Matrix.single_apply]
  rcases le_total i j with h | h <;> simp only [min_eq_left, min_eq_right, max_eq_left,
    max_eq_right, h] <;> split_ifs <;> grind

/-- Without any assumption on `2`, the matrix of the full polarization of `q` is `M + Mᵀ`, for `M`
the coefficient matrix of `q`. -/
theorem toMatrix_polarBilin_eq_coefficientMatrix_add_transpose (q : QuadraticForm R V)
    (b : Module.Basis ι R V) :
    LinearMap.BilinForm.toMatrix b q.polarBilin =
      coefficientMatrix q b + (coefficientMatrix q b)ᵀ := by
  conv_lhs => rw [← QuadraticMap.toQuadraticMap_toBilin q b]
  ext i j
  simp only [LinearMap.BilinMap.polarBilin_toQuadraticMap, LinearMap.BilinForm.toMatrix_apply,
    Matrix.add_apply, Matrix.transpose_apply, coefficientMatrix, LinearMap.toMatrix₂_apply,
    LinearMap.add_apply, LinearMap.flip_apply]

/-- The form `q_A` on `A^ι` with the same coefficients as a form `q` on `R^ι`: `x ↦ xᵀ M x` for
the coefficient matrix `M` of `q` in the standard basis, read in `A`. -/
noncomputable def baseChangeForm (q : QuadraticForm R (ι → R)) (A : Type*) [CommRing A]
    [Algebra R A] : QuadraticForm A (ι → A) :=
  Matrix.toQuadraticForm' ((coefficientMatrix q (Pi.basisFun R ι)).map (algebraMap R A))

/-- The form `q_A` evaluates as `xᵀ M x`. -/
@[simp]
theorem baseChangeForm_apply (q : QuadraticForm R (ι → R)) (A : Type*) [CommRing A]
    [Algebra R A] (x : ι → A) :
    baseChangeForm q A x =
      x ⬝ᵥ ((coefficientMatrix q (Pi.basisFun R ι)).map (algebraMap R A) *ᵥ x) := by
  rw [baseChangeForm, Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply']

/-- Over `R` itself, the form with the coefficients of `q` is `q`. -/
@[simp]
theorem baseChangeForm_self (q : QuadraticForm R (ι → R)) : baseChangeForm q R = q := by
  simp only [baseChangeForm, coefficientMatrix, Algebra.algebraMap_self, RingHom.coe_id,
    Matrix.map_id, Matrix.toQuadraticForm', LinearMap.toMatrix₂_basisFun,
    Matrix.toLinearMap₂'_toMatrix', QuadraticMap.toQuadraticMap_toBilin]

/-- **The form `q_A` of a binary form `q`**, in terms of the coefficients of `q`: for
`q(x) = a x₀² + b x₀ x₁ + c x₁²`, the form `q_A` is `a x₀² + b x₀ x₁ + c x₁²` with `a`, `b`, `c`
read in `A`. -/
theorem baseChangeForm_fin_two_apply (q : QuadraticForm R (Fin 2 → R)) (A : Type*) [CommRing A]
    [Algebra R A] (x : Fin 2 → A) :
    baseChangeForm q A x = algebraMap R A (q (Pi.single 0 1)) * x 0 ^ 2 +
      algebraMap R A (QuadraticMap.polar q (Pi.single 0 1) (Pi.single 1 1)) * (x 0 * x 1) +
        algebraMap R A (q (Pi.single 1 1)) * x 1 ^ 2 := by
  simp only [baseChangeForm_apply, dotProduct, Matrix.mulVec, Matrix.map_apply,
    coefficientMatrix_apply, Pi.basisFun_apply, Fin.sum_univ_two, Fin.isValue, not_lt_zero,
    ↓reduceIte, Fin.lt_one_iff, zero_ne_one, one_ne_zero, map_zero, zero_mul, zero_add]
  ring

/-- **The form `q_A` restricts to `q`**: on a vector with coordinates in `R`, `q_A` takes the value
of `q`. -/
theorem baseChangeForm_algebraMap_comp (q : QuadraticForm R (ι → R)) (A : Type*) [CommRing A]
    [Algebra R A] (x : ι → R) :
    baseChangeForm q A (algebraMap R A ∘ x) = algebraMap R A (q x) := by
  conv_rhs => rw [← baseChangeForm_self q]
  simp only [baseChangeForm_apply, RingHom.map_dotProduct_mulVec, Algebra.algebraMap_self,
    RingHom.coe_id, Matrix.map_id]

/-- On vectors with coordinates in `R`, the polar form of `q_A` takes the values of the polar form
of `q`. -/
theorem polar_baseChangeForm_algebraMap_comp (q : QuadraticForm R (ι → R)) (A : Type*)
    [CommRing A] [Algebra R A] (x y : ι → R) :
    QuadraticMap.polar (baseChangeForm q A) (algebraMap R A ∘ x) (algebraMap R A ∘ y) =
      algebraMap R A (QuadraticMap.polar q x y) := by
  have h : algebraMap R A ∘ x + algebraMap R A ∘ y = algebraMap R A ∘ (x + y) :=
    funext fun i ↦ (map_add (algebraMap R A) (x i) (y i)).symm
  simp only [QuadraticMap.polar, h, baseChangeForm_algebraMap_comp, map_sub]

/-- **The forms `q_A` are natural in the algebra**: for an algebra map `φ : A →ₐ[R] B`, the form
`q_B` takes the value `φ (q_A x)` on the image of `x`. -/
theorem baseChangeForm_algHom_comp (q : QuadraticForm R (ι → R)) {A B : Type*} [CommRing A]
    [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (x : ι → A) :
    baseChangeForm q B (φ ∘ x) = φ (baseChangeForm q A x) := by
  have h : (coefficientMatrix q (Pi.basisFun R ι)).map (algebraMap R B) =
      ((coefficientMatrix q (Pi.basisFun R ι)).map (algebraMap R A)).map (φ : A →+* B) := by
    ext i j
    simp
  rw [baseChangeForm_apply, baseChangeForm_apply, h]
  exact ((φ : A →+* B).map_dotProduct_mulVec _ _ _).symm

/-- The polar forms of the forms `q_A` are natural in the algebra. -/
theorem polar_baseChangeForm_algHom_comp (q : QuadraticForm R (ι → R)) {A B : Type*} [CommRing A]
    [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) (x y : ι → A) :
    QuadraticMap.polar (baseChangeForm q B) (φ ∘ x) (φ ∘ y) =
      φ (QuadraticMap.polar (baseChangeForm q A) x y) := by
  have h : φ ∘ x + φ ∘ y = φ ∘ (x + y) := funext fun i ↦ (map_add φ (x i) (y i)).symm
  simp only [QuadraticMap.polar, h, baseChangeForm_algHom_comp, map_sub]

/-- **Gram determinants of polar forms along a ring map.** If `g` carries the polar values of `Q` to
those of `Q'` along a ring map `φ`, it carries the Gram determinant of a family `v` for `Q` to that
of `g ∘ v` for `Q'`. -/
theorem det_polar_comp_eq_map_det {A B M N F κ : Type*} [CommRing A] [CommRing B]
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module B N] [FunLike F A B]
    [RingHomClass F A B] [Fintype κ] [DecidableEq κ] {Q : QuadraticForm A M}
    {Q' : QuadraticForm B N} (φ : F) {g : M → N}
    (h : ∀ x y, QuadraticMap.polar Q' (g x) (g y) = φ (QuadraticMap.polar Q x y)) (v : κ → M) :
    (Matrix.of fun i j ↦ QuadraticMap.polar Q' (g (v i)) (g (v j))).det =
      φ (Matrix.of fun i j ↦ QuadraticMap.polar Q (v i) (v j)).det := by
  rw [← RingHom.coe_coe φ, RingHom.map_det]
  congr 1
  ext i j
  simp [h]

/-- **A matrix carrying `q` to `q'` over `R` does so over every `R`-algebra.** If `q'(P x) = q(x)`
for every `x ∈ R^ι`, then `q'_A(P x) = q_A(x)` for every `x ∈ A^ι`, with `P` read in `A`. -/
theorem baseChangeForm_map_mulVec {κ : Type*} [Fintype κ] [LinearOrder κ]
    {q : QuadraticForm R (ι → R)} {q' : QuadraticForm R (κ → R)} {P : Matrix κ ι R}
    (hP : ∀ x, q' (P *ᵥ x) = q x) (A : Type*) [CommRing A] [Algebra R A] (x : ι → A) :
    baseChangeForm q' A (P.map (algebraMap R A) *ᵥ x) = baseChangeForm q A x := by
  set M := coefficientMatrix q (Pi.basisFun R ι)
  set M' := coefficientMatrix q' (Pi.basisFun R κ)
  have hR : Matrix.IsAltMod ⊥ (Pᵀ * M' * P - M) := by
    rw [Matrix.isAltMod_bot_iff]
    intro y
    have h1 := hP y
    rw [← baseChangeForm_self q', ← baseChangeForm_self q, baseChangeForm_apply,
      baseChangeForm_apply] at h1
    simp only [Algebra.algebraMap_self, RingHom.coe_id, Matrix.map_id] at h1
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.dotProduct_transpose_mul_mul_mulVec, h1,
      sub_self]
  have hA := (Matrix.isAltMod_bot_iff _).mp
    (hR.map (algebraMap R A) (by rw [Ideal.map_bot])) x
  rw [Matrix.map_sub _ (map_sub (algebraMap R A)), Matrix.map_mul, Matrix.map_mul,
    Matrix.transpose_map, Matrix.sub_mulVec, dotProduct_sub,
    Matrix.dotProduct_transpose_mul_mul_mulVec, sub_eq_zero] at hA
  rw [baseChangeForm_apply, baseChangeForm_apply]
  exact hA

/-- The form with the coefficients of `q + q'` is the sum of the forms with the coefficients of
`q` and of `q'`. -/
@[simp]
theorem baseChangeForm_add (q q' : QuadraticForm R (ι → R)) (A : Type*) [CommRing A]
    [Algebra R A] : baseChangeForm (q + q') A = baseChangeForm q A + baseChangeForm q' A := by
  ext x
  simp [Matrix.map_add, Matrix.add_mulVec]

/-- The form with the coefficients of `0` is `0`. -/
@[simp]
theorem baseChangeForm_zero (A : Type*) [CommRing A] [Algebra R A] :
    baseChangeForm (0 : QuadraticForm R (ι → R)) A = 0 := by
  have h : coefficientMatrix (0 : QuadraticForm R (ι → R)) (Pi.basisFun R ι) = 0 := by
    ext i j
    simp [coefficientMatrix_apply, QuadraticMap.polar]
  ext x
  simp [h]

/-- The form with the coefficients of a finite sum `Σ qᵢ` is the sum of the forms with the
coefficients of the `qᵢ`. -/
@[simp]
theorem baseChangeForm_sum {κ : Type*} (s : Finset κ) (q : κ → QuadraticForm R (ι → R))
    (A : Type*) [CommRing A] [Algebra R A] :
    baseChangeForm (∑ k ∈ s, q k) A = ∑ k ∈ s, baseChangeForm (q k) A := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, baseChangeForm_zero]
  | cons k s hk ih => rw [Finset.sum_cons, Finset.sum_cons, baseChangeForm_add, ih]

/-- The form with the coefficients of the coordinate product `xᵢ xⱼ` is again `xᵢ xⱼ`. -/
@[simp]
theorem baseChangeForm_proj (i j : ι) (A : Type*) [CommRing A] [Algebra R A] :
    baseChangeForm (QuadraticMap.proj (R := R) i j) A = QuadraticMap.proj (R := A) i j := by
  ext x
  rcases le_total i j with h | h <;>
    simp [h, Matrix.single_mulVec, dotProduct, Function.update_apply, mul_comm]

/-- **The coefficients of `q_A` are those of `q`.** The coefficient matrix of the form `q_A` on
`A^ι` with the coefficients of `q` is the coefficient matrix of `q` read in `A`, since the
coefficient matrix is upper triangular. -/
@[simp]
theorem coefficientMatrix_baseChangeForm (q : QuadraticForm R (ι → R)) (A : Type*) [CommRing A]
    [Algebra R A] :
    coefficientMatrix (baseChangeForm q A) (Pi.basisFun A ι) =
      (coefficientMatrix q (Pi.basisFun R ι)).map (algebraMap R A) := by
  classical
  have hlow : ∀ i j, j < i → coefficientMatrix q (Pi.basisFun R ι) i j = 0 :=
    fun i j hji ↦ by simp [coefficientMatrix_apply, ne_of_gt hji, not_lt.mpr hji.le]
  have hsingle (i j : ι) : (Pi.single i 1 : ι → A) ⬝ᵥ
      ((coefficientMatrix q (Pi.basisFun R ι)).map (algebraMap R A) *ᵥ Pi.single j 1) =
        algebraMap R A (coefficientMatrix q (Pi.basisFun R ι) i j) := by
    simp
  ext i j
  rw [coefficientMatrix_apply]
  split_ifs with hij hlt
  · subst hij
    rw [Pi.basisFun_apply, baseChangeForm_apply, hsingle, Matrix.map_apply]
  · simp only [QuadraticMap.polar, Pi.basisFun_apply, baseChangeForm_apply, Matrix.mulVec_add,
      dotProduct_add, add_dotProduct, hsingle, hlow j i hlt, map_zero, Matrix.map_apply]
    ring
  · rw [Matrix.map_apply, hlow i j (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)), map_zero]

/-- **Base change of forms is transitive**: for a tower `R → A → B`, the form on `B^ι` with the
coefficients of `q_A` is the form with the coefficients of `q`. -/
@[simp]
theorem baseChangeForm_baseChangeForm (q : QuadraticForm R (ι → R)) (A B : Type*) [CommRing A]
    [CommRing B] [Algebra R A] [Algebra A B] [Algebra R B] [IsScalarTower R A B] :
    baseChangeForm (baseChangeForm q A) B = baseChangeForm q B := by
  ext x
  rw [baseChangeForm_apply, baseChangeForm_apply, coefficientMatrix_baseChangeForm, Matrix.map_map,
    ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]

/-- A form over `A` whose coefficients are the images of those of `q` is `q_A`. -/
theorem eq_baseChangeForm_of_coefficientMatrix_map {q : QuadraticForm R (ι → R)} {A : Type*}
    [CommRing A] [Algebra R A] {q' : QuadraticForm A (ι → A)}
    (h : (coefficientMatrix q (Pi.basisFun R ι)).map (algebraMap R A) =
      coefficientMatrix q' (Pi.basisFun A ι)) : q' = baseChangeForm q A := by
  ext x
  rw [baseChangeForm_apply, h, ← baseChangeForm_self q', baseChangeForm_apply, baseChangeForm_self,
    Algebra.algebraMap_self]
  simp only [RingHom.coe_id, Matrix.map_id]

/-- **An isometry over `A` stays one along an algebra map.** If `Q` over `A` carries `q_A` to
`q'_A`, `q'_A(Q x) = q_A(x)`, then its image along `φ : A →ₐ[R] B` carries `q_B` to `q'_B`. -/
theorem baseChangeForm_map_mulVec_of_algHom {κ : Type*} [Fintype κ] [LinearOrder κ]
    {q : QuadraticForm R (ι → R)} {q' : QuadraticForm R (κ → R)} {A B : Type*} [CommRing A]
    [Algebra R A] [CommRing B] [Algebra R B] (φ : A →ₐ[R] B) {Q : Matrix κ ι A}
    (hQ : ∀ x, baseChangeForm q' A (Q *ᵥ x) = baseChangeForm q A x) (x : ι → B) :
    baseChangeForm q' B (Q.map φ *ᵥ x) = baseChangeForm q B x := by
  let _ : Algebra A B := φ.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun r ↦ (φ.commutes r).symm
  have h := baseChangeForm_map_mulVec hQ B x
  rwa [baseChangeForm_baseChangeForm, baseChangeForm_baseChangeForm] at h

end Coefficients

end QuadraticForm

namespace QuadraticMap

section OneVariable

variable {R : Type*} [CommRing R]

/-- The Gram matrix of the polar form of the one-variable form `x ↦ a x₀²` has determinant `2a`. -/
theorem det_toMatrix'_polarBilin_smul_proj_zero_zero (a : R) :
    (LinearMap.BilinForm.toMatrix' (polarBilin (a • proj (R := R) (A := R) (0 : Fin 1) 0))).det =
      2 * a := by
  simp only [Matrix.det_fin_one, LinearMap.BilinForm.toMatrix'_apply, polarBilin_apply_apply, polar,
    smul_apply, proj_apply, Pi.add_apply, Pi.single_eq_same, smul_eq_mul]
  ring

end OneVariable

section GramMatrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- The Gram matrix of the polar form of the diagonal form `∑ aᵢ xᵢ²` is `diagonal (2 a)`. -/
@[simp]
theorem toMatrix'_polarBilin_weightedSumSquares (a : ι → R) :
    LinearMap.BilinForm.toMatrix' (polarBilin (weightedSumSquares R a)) =
      Matrix.diagonal fun i ↦ 2 * a i := by
  rw [TauCeti.QuadraticForm.polarBilin_weightedSumSquares, map_nsmul]
  -- `LinearMap.BilinForm.toMatrix'` is `LinearMap.toMatrix₂' R` by definition.
  rw [show LinearMap.BilinForm.toMatrix' (Matrix.toLinearMap₂' R (Matrix.diagonal a)) =
    Matrix.diagonal a from LinearMap.toMatrix'_toLinearMap₂' _, two_nsmul, Matrix.diagonal_add]
  simp only [two_mul]

/-- The Gram matrix of the polar form of `∑ aᵢ xᵢ²` has determinant `∏ 2 aᵢ`. -/
theorem det_toMatrix'_polarBilin_weightedSumSquares (a : ι → R) :
    (LinearMap.BilinForm.toMatrix' (polarBilin (weightedSumSquares R a))).det = ∏ i, 2 * a i := by
  rw [toMatrix'_polarBilin_weightedSumSquares, Matrix.det_diagonal]

/-- Scaling a quadratic form by `t` multiplies the determinant of its polar Gram matrix by
`t ^ card ι`. -/
theorem det_toMatrix'_polarBilin_smul (t : R) (Q : QuadraticMap R (ι → R) R) :
    (LinearMap.BilinForm.toMatrix' (polarBilin (t • Q))).det =
      t ^ Fintype.card ι * (LinearMap.BilinForm.toMatrix' (polarBilin Q)).det := by
  rw [polarBilin_smul, map_smul, Matrix.det_smul]

/-- The Gram matrix of the polar form of `Q ∘ M` is `Mᵀ A M`, for `A` that of `Q`. -/
theorem toMatrix'_polarBilin_comp_mulVecLin {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q : QuadraticMap R (ι → R) R) (M : Matrix ι κ R) :
    LinearMap.BilinForm.toMatrix' (polarBilin (Q.comp M.mulVecLin)) =
      Mᵀ * LinearMap.BilinForm.toMatrix' (polarBilin Q) * M := by
  rw [polarBilin_comp, ← LinearMap.BilinForm.comp, LinearMap.BilinForm.toMatrix'_comp,
    Matrix.toMatrix'_mulVecLin]

/-- The polar form of `Q` evaluated through its Gram matrix: `B_Q (x, y) = x ⬝ᵥ A y`. -/
theorem polar_eq_dotProduct_toMatrix'_mulVec (Q : QuadraticMap R (ι → R) R) (x y : ι → R) :
    polar Q x y = x ⬝ᵥ (LinearMap.BilinForm.toMatrix' (polarBilin Q) *ᵥ y) := by
  rw [← polarBilin_apply_apply, ← Matrix.toBilin'_apply', Matrix.toBilin'_toMatrix']

/-- The Gram matrix of the polar form of a quadratic form is symmetric, hence Hermitian for a
trivial star operation. -/
theorem isHermitian_toMatrix'_polarBilin [StarRing R] [TrivialStar R]
    (Q : QuadraticMap R (ι → R) R) :
    (LinearMap.BilinForm.toMatrix' (polarBilin Q)).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr
    (LinearMap.BilinForm.isSymm_toMatrix'_iff_isSymm.mpr (isSymm_polarBilin Q))

end GramMatrix

section Similitude

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- If the polar form of `Q` is nondegenerate, then an isometry `e` from `Q` to `t Q`, that is a
similitude of `Q` with factor `t⁻¹`, satisfies `t ^ finrank K V * (det e) ^ 2 = 1`. -/
theorem pow_finrank_mul_det_sq_eq_one_of_isometryEquiv_smul {Q : QuadraticForm K V}
    (hQ : (polarBilin Q).Nondegenerate) {t : K} (e : Q.IsometryEquiv (t • Q)) :
    t ^ Module.finrank K V * LinearMap.det (e.toLinearEquiv : V →ₗ[K] V) ^ 2 = 1 := by
  have h : (polarBilin Q).compl₁₂ (t • (e.toLinearEquiv : V →ₗ[K] V))
      (e.toLinearEquiv : V →ₗ[K] V) = (1 : K) • polarBilin Q := by
    refine LinearMap.ext₂ fun x y ↦ ?_
    have he (z : V) : t * Q (e z) = Q z := by
      simpa only [smul_apply, smul_eq_mul] using e.map_app z
    simp [polar, ← map_add, mul_sub, he]
  have hdet := LinearMap.det_mul_det_eq_of_compl₁₂_eq_smul (polarBilin Q)
    (LinearMap.BilinForm.toDual _ (LinearMap.flip_nondegenerate.mpr hQ)).bijective h
  rwa [LinearMap.det_smul, one_pow, mul_assoc, ← pow_two] at hdet

end Similitude

section OrthogonalChange

variable {ι R N : Type*} [Fintype ι] [DecidableEq ι] [CommRing R] [AddCommGroup N] [Module R N]

/-- For an orthogonal matrix `U`, the change of variables `x ↦ U x` is an isometric equivalence
from `Q ∘ U` to `Q`; its inverse is `x ↦ Uᵀ x`. -/
def isometryEquivCompMulVecLin (Q : QuadraticMap R (ι → R) N) {U : Matrix ι ι R}
    (hU : U ∈ Matrix.orthogonalGroup ι R) : (Q.comp U.mulVecLin).IsometryEquiv Q :=
  -- `Matrix.orthogonalGroup` is the unitary group for the trivial star `starRingOfComm`.
  letI := starRingOfComm (R := R)
  (Q.isometryEquivOfCompLinearEquiv (Matrix.UnitaryGroup.toLinearEquiv ⟨U, hU⟩)).symm

/-- The isometry `isometryEquivCompMulVecLin Q hU` acts by `x ↦ U x`. -/
@[simp]
theorem isometryEquivCompMulVecLin_apply (Q : QuadraticMap R (ι → R) N) {U : Matrix ι ι R}
    (hU : U ∈ Matrix.orthogonalGroup ι R) (x : ι → R) :
    isometryEquivCompMulVecLin Q hU x = U *ᵥ x :=
  -- The forward map is `Matrix.UnitaryGroup.toLinearEquiv ⟨U, hU⟩`, which is `Matrix.toLin' U`,
  -- and `Matrix.toLin' U x` is `U *ᵥ x`, all by definition. The parentheses keep this an
  -- ordinary proof inside this module, where the body of the definition is visible.
  (rfl)

/-- The inverse of the isometry `isometryEquivCompMulVecLin Q hU` acts by `x ↦ Uᵀ x`. -/
@[simp]
theorem isometryEquivCompMulVecLin_symm_apply (Q : QuadraticMap R (ι → R) N) {U : Matrix ι ι R}
    (hU : U ∈ Matrix.orthogonalGroup ι R) (x : ι → R) :
    (isometryEquivCompMulVecLin Q hU).symm x = Uᵀ *ᵥ x :=
  -- The inverse map is `Matrix.toLin'` of the unitary-group inverse `star U`, which for the
  -- trivial star `starRingOfComm` is `Uᵀ`, all by definition, as for
  -- `isometryEquivCompMulVecLin_apply`.
  (rfl)

/-- For an orthogonal matrix `U`, the quadratic maps `Q ∘ U` and `Q` are equivalent. -/
theorem equivalent_comp_mulVecLin (Q : QuadraticMap R (ι → R) N) {U : Matrix ι ι R}
    (hU : U ∈ Matrix.orthogonalGroup ι R) : (Q.comp U.mulVecLin).Equivalent Q :=
  ⟨isometryEquivCompMulVecLin Q hU⟩

end OrthogonalChange

open LinearMap.BilinForm Matrix

/-- **Completing the square.** If the Gram matrix `A` of the polar form of a quadratic map `Q` on
`n → R` has unit determinant, then `Q (x + A⁻¹ y) = Q x + x ⬝ᵥ y + Q (A⁻¹ y)`. -/
theorem map_add_inv_toMatrix'_mulVec {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    {Q : QuadraticMap R (n → R) R} (hQ : IsUnit (toMatrix' (polarBilin Q)).det) (x y : n → R) :
    Q (x + (toMatrix' (polarBilin Q))⁻¹ *ᵥ y) =
      Q x + x ⬝ᵥ y + Q ((toMatrix' (polarBilin Q))⁻¹ *ᵥ y) := by
  rw [QuadraticMap.map_add Q, ← polarBilin_apply_apply, apply_inv_toMatrix'_mulVec hQ]
  ring

/-- **Completing the square in diagonal coordinates.** If `Q (U x) = ∑ wᵢ xᵢ²` with no `wᵢ` zero,
over a field in which `2 ≠ 0`, then `Q (A⁻¹ y) = ∑ (Uᵀ y)ᵢ² / (4 wᵢ)`, where `A` is the Gram
matrix of the polar form of `Q`. -/
theorem map_inv_toMatrix'_mulVec_eq_sum {K n : Type*} [Field K] [NeZero (2 : K)] [Fintype n]
    [DecidableEq n] {Q : QuadraticMap K (n → K) K} {U : Matrix n n K} {w : n → K}
    (hw : ∀ i, w i ≠ 0) (hQw : Q.comp U.mulVecLin = weightedSumSquares K w) (y : n → K) :
    Q ((toMatrix' (polarBilin Q))⁻¹ *ᵥ y) = ∑ i, (Uᵀ *ᵥ y) i ^ 2 / (4 * w i) := by
  set A := toMatrix' (polarBilin Q)
  -- The Gram matrix `diagonal (2 w)` of `Q ∘ U` is `Uᵀ A U`, which is invertible.
  have hD : Uᵀ * A * U = diagonal fun i ↦ 2 * w i := by
    rw [← toMatrix'_polarBilin_comp_mulVecLin, hQw, toMatrix'_polarBilin_weightedSumSquares]
  have hdet : (Uᵀ * A * U).det ≠ 0 := by
    rw [hD, det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero two_ne_zero (hw i)
  rw [det_mul, det_mul, det_transpose] at hdet
  have hUt : IsUnit Uᵀ.det := by
    rw [det_transpose]
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (left_ne_zero_of_mul hdet))
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul (left_ne_zero_of_mul hdet))
  -- `A⁻¹ y = U x` for `xᵢ = (Uᵀ y)ᵢ / (2 wᵢ)`, since `Uᵀ A U x = Uᵀ y` and `Uᵀ` is invertible.
  set x : n → K := fun i ↦ (Uᵀ *ᵥ y) i / (2 * w i)
  have hx : Uᵀ *ᵥ (A *ᵥ (U *ᵥ x)) = Uᵀ *ᵥ y := by
    rw [mulVec_mulVec, mulVec_mulVec, hD]
    ext i
    simp only [mulVec_diagonal, x]
    field_simp [hw i, two_ne_zero (α := K)]
  have hAUx : A *ᵥ (U *ᵥ x) = y := by
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, nonsing_inv_mul _ hUt, Matrix.one_mul,
      one_mulVec] using congrArg (Uᵀ⁻¹ *ᵥ ·) hx
  have hz : A⁻¹ *ᵥ y = U *ᵥ x := by rw [← hAUx, mulVec_mulVec, nonsing_inv_mul _ hA, one_mulVec]
  rw [hz, ← mulVecLin_apply, ← comp_apply, hQw, weightedSumSquares_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [smul_eq_mul, x]
  rw [show (4 : K) = 2 * 2 by norm_num]
  field_simp [hw i, two_ne_zero (α := K)]

end QuadraticMap

namespace Matrix

/-- The full polar matrix of the quadratic form `x ↦ xᵀ M x` of a matrix `M` is `M + Mᵀ`, with
no assumption on `2`. -/
theorem toMatrix_polarBilin_toQuadraticForm' {R n : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] (M : Matrix n n R) :
    LinearMap.BilinForm.toMatrix (Pi.basisFun R n) M.toQuadraticForm'.polarBilin = M + Mᵀ := by
  ext i j
  simp [toQuadraticForm', LinearMap.BilinMap.polarBilin_toQuadraticMap,
    LinearMap.BilinForm.toMatrix_apply, toLinearMap₂'_apply']

end Matrix
