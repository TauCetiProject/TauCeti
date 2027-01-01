/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.RingTheory.Etale.JacobianOpen
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Clearing the powers in the Nahm equations

For a rational matrix `A`, the Nahm equations `1 - xᵢ = εᵢ ∏ⱼ xⱼ ^ Aᵢⱼ` involve rational powers.
Choosing a positive integer `d` with `M = d A` integral and substituting `xᵢ = yᵢ ^ d` turns them
into the *coherent* equations `1 - yᵢ ^ d = εᵢ ∏ⱼ yⱼ ^ Mᵢⱼ` with integer exponents, for a tuple
`y` of units. Multiplying the `i`-th equation by `∏ⱼ yⱼ ^ max(-Mᵢⱼ, 0)` clears the negative powers
and gives the polynomial equation `Pᵢ(y) = 0`, where

`Pᵢ(Y) = (1 - Yᵢ ^ d) ∏ⱼ Yⱼ ^ max(-Mᵢⱼ, 0) - εᵢ ∏ⱼ Yⱼ ^ max(Mᵢⱼ, 0)`

is `TauCeti.nahmClearingPolynomial M d ε i`. On tuples of units the two systems have the same
solutions (`TauCeti.aeval_nahmClearingPolynomial_eq_zero_iff`); off the torus the polynomial
system can have extra zeros, for instance the origin when every row of `M` has a positive and a
negative entry.

At a zero `y`, write `x = yᵈ`. The Jacobian matrix of the clearing polynomials is
`-diag(∏ⱼ yⱼ ^ max(-Mᵢⱼ, 0)) · Bₘ · diag(y⁻¹)`, where `Bₘ = diag(1 - x) M + d diag(x)` is
`TauCeti.nahmClearedMatrix M d y`; so the Jacobian determinant is
`(-1) ^ N (∏ᵢ ∏ⱼ yⱼ ^ max(-Mᵢⱼ, 0)) (∏ᵢ yᵢ⁻¹) det Bₘ`
(`TauCeti.aeval_jacobian_nahmClearingPolynomial`). When every `1 - xᵢ` is invertible,
`Bₘ = diag(1 - x) (M + d diag(x / (1 - x)))`, and at the positive solution of a positive definite
`A` the second factor is `d` times the positive definite matrix `A + diag(x / (1 - x))`.

The Jacobian criterion (`TauCeti.isSeparable_of_aeval_jacobian_mem_nonZeroDivisors`) then shows that
every coordinate of a coherent solution with `det Bₘ` a unit is integral over the field of
definition of the signs, and that over a field the coordinates generate a finite extension
(`TauCeti.finiteDimensional_adjoin_range_of_det_nahmClearedMatrix_ne_zero`). This is how the
coordinates of the solutions of the Nahm equations of a rational matrix are shown to be algebraic
numbers. Multiplying the denominator `d` by `e` and replacing `y` by a tuple of `e`-th roots
transforms the clearing polynomials compatibly (`TauCeti.aeval_nahmClearingPolynomial_smul`).

## Main definitions

* `TauCeti.nahmClearingPolynomial M d ε i`: the `i`-th clearing polynomial.
* `TauCeti.nahmClearedMatrix M d y`: the matrix `diag(1 - yᵈ) M + d diag(yᵈ)`.

## Main results

* `TauCeti.aeval_nahmClearingPolynomial_eq_zero_iff`: on units, the clearing polynomials vanish
  exactly at the solutions of the coherent equations.
* `TauCeti.map_nahmClearingPolynomial`: compatibility with change of coefficients.
* `TauCeti.aeval_nahmClearingPolynomial_smul`: compatibility with multiplying the denominator.
* `TauCeti.aeval_pderiv_nahmClearingPolynomial`: the cleared Jacobian matrix at a zero.
* `TauCeti.nahmClearedMatrix_eq_smul`: for `M = d A` the cleared matrix is
  `d (diag(1 - yᵈ) A + diag(yᵈ))`.
* `TauCeti.coord_ne_zero_of_det_nahmClearedMatrix_ne_zero`: a field solution of the equations
  with total integer powers and nonsingular cleared matrix has no zero coordinates.
* `TauCeti.aeval_jacobian_nahmClearingPolynomial`: the cleared Jacobian determinant, with its
  sign `(-1) ^ N`.
* `TauCeti.isIntegral_of_isUnit_det_nahmClearedMatrix`: the coordinates of a coherent solution
  with `det Bₘ` a unit are integral.
* `TauCeti.finiteDimensional_adjoin_range_of_det_nahmClearedMatrix_ne_zero`: over a field they
  generate a finite extension.

## References

* D. Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and Geometry
  II*, Springer (2007), Chapter II, §3A, equation (25).
* F. Calegari, S. Garoufalidis and D. Zagier, *Bloch groups, algebraic K-theory, units, and
  Nahm's conjecture*, arXiv:1712.04887, §7.1.
* S. Garoufalidis, P. Scholze, C. Wheeler and D. Zagier, *The Habiro ring of a number field*,
  arXiv:2412.04241, equation (36).
-/

public section

open MvPolynomial Matrix

namespace TauCeti

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S] [Algebra R S]

/-! ### The clearing polynomials -/

/-- The `i`-th *clearing polynomial* of the coherent Nahm equations with integral exponent matrix
`M`, denominator `d` and signs `ε`:
`(1 - Yᵢ ^ d) ∏ⱼ Yⱼ ^ max(-Mᵢⱼ, 0) - εᵢ ∏ⱼ Yⱼ ^ max(Mᵢⱼ, 0)`.
On a tuple `y` of units it vanishes exactly when `1 - yᵢ ^ d = εᵢ ∏ⱼ yⱼ ^ Mᵢⱼ`
(`TauCeti.aeval_nahmClearingPolynomial_eq_zero_iff`). -/
noncomputable def nahmClearingPolynomial (M : Matrix ι ι ℤ) (d : ℕ) (ε : ι → R) (i : ι) :
    MvPolynomial ι R :=
  (1 - X i ^ d) * ∏ j, X j ^ (-M i j).toNat - C (ε i) * ∏ j, X j ^ (M i j).toNat

variable (M : Matrix ι ι ℤ) (d : ℕ) (ε : ι → R)

theorem nahmClearingPolynomial_def (i : ι) :
    nahmClearingPolynomial M d ε i =
      (1 - X i ^ d) * ∏ j, X j ^ (-M i j).toNat - C (ε i) * ∏ j, X j ^ (M i j).toNat :=
  (rfl)

@[simp]
theorem aeval_nahmClearingPolynomial (y : ι → S) (i : ι) :
    aeval y (nahmClearingPolynomial M d ε i) =
      (1 - y i ^ d) * ∏ j, y j ^ (-M i j).toNat -
        algebraMap R S (ε i) * ∏ j, y j ^ (M i j).toNat := by
  simp [nahmClearingPolynomial_def]

/-- The clearing polynomials commute with change of coefficients, which acts on the signs. -/
@[simp]
theorem map_nahmClearingPolynomial {R' : Type*} [CommRing R'] (f : R →+* R') (i : ι) :
    map f (nahmClearingPolynomial M d ε i) = nahmClearingPolynomial M d (f ∘ ε) i := by
  simp [nahmClearingPolynomial_def]

/-- On a tuple of units, the `i`-th clearing polynomial is the defect of the `i`-th coherent
equation times the unit `∏ⱼ yⱼ ^ max(-Mᵢⱼ, 0)`. -/
theorem aeval_nahmClearingPolynomial_units (y : ι → Sˣ) (i : ι) :
    aeval (fun j ↦ (y j : S)) (nahmClearingPolynomial M d ε i) =
      (1 - (y i : S) ^ d - algebraMap R S (ε i) * ↑(∏ j, y j ^ M i j)) *
        ↑(∏ j, y j ^ (-M i j).toNat) := by
  have h : ∀ j, y j ^ (M i j).toNat = y j ^ M i j * y j ^ (-M i j).toNat := fun j ↦ by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add]
    congr 1
    have := Int.toNat_sub_toNat_neg (M i j)
    omega
  have hprod : (∏ j, (y j : S) ^ (M i j).toNat) =
      ↑(∏ j, y j ^ M i j) * ↑(∏ j, y j ^ (-M i j).toNat) := by
    rw [← Units.val_mul, ← Finset.prod_mul_distrib, Units.coe_prod]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [← h, Units.val_pow_eq_pow_val]
  rw [aeval_nahmClearingPolynomial, hprod]
  simp only [Units.coe_prod, Units.val_pow_eq_pow_val]
  ring

/-- **The clearing polynomials encode the coherent equations on the torus.** For a tuple `y` of
units, the `i`-th clearing polynomial vanishes at `y` exactly when
`1 - yᵢ ^ d = εᵢ ∏ⱼ yⱼ ^ Mᵢⱼ`, with integer powers of units. -/
theorem aeval_nahmClearingPolynomial_eq_zero_iff (y : ι → Sˣ) (i : ι) :
    aeval (fun j ↦ (y j : S)) (nahmClearingPolynomial M d ε i) = 0 ↔
      1 - (y i : S) ^ d = algebraMap R S (ε i) * ↑(∏ j, y j ^ M i j) := by
  rw [aeval_nahmClearingPolynomial_units, Units.mul_left_eq_zero, sub_eq_zero]

/-- **Multiplying the denominator.** Replacing `M` and `d` by `e • M` and `e * d` and evaluating
at `y` is the same as evaluating the original clearing polynomial at `y ^ e`. In particular,
if `z` is a tuple of `e`-th roots of a solution `y`, then `z` solves the system with denominator
`e * d`. -/
theorem aeval_nahmClearingPolynomial_smul (e : ℕ) (y : ι → S) (i : ι) :
    aeval y (nahmClearingPolynomial (e • M) (e * d) ε i) =
      aeval (fun j ↦ y j ^ e) (nahmClearingPolynomial M d ε i) := by
  have h (m : ℤ) : ((e : ℤ) * m).toNat = e * m.toNat := by
    rcases le_total 0 m with hm | hm
    · rw [Int.toNat_mul (Int.natCast_nonneg e) hm, Int.toNat_natCast]
    · rw [Int.toNat_of_nonpos hm, Int.toNat_of_nonpos (Int.mul_nonpos_of_nonneg_of_nonpos
        (Int.natCast_nonneg e) hm), mul_zero]
  simp only [aeval_nahmClearingPolynomial, Matrix.smul_apply, nsmul_eq_mul, ← mul_neg, h, pow_mul]

/-! ### The cleared Jacobian -/

variable [DecidableEq ι]

omit [Fintype ι] in
/-- The matrix `Bₘ = diag(1 - yᵈ) M + d diag(yᵈ)` attached to the integral exponent matrix `M`,
the denominator `d` and a tuple `y`. Up to the units `-∏ⱼ yⱼ ^ max(-Mᵢⱼ, 0)` on the rows and
`yⱼ⁻¹` on the columns, it is the Jacobian matrix of the clearing polynomials at a zero `y`
(`TauCeti.aeval_pderiv_nahmClearingPolynomial`). For `x = yᵈ` and `M = d A` it is
`d (diag(1 - x) A + diag(x))`. -/
noncomputable def nahmClearedMatrix (y : ι → S) : Matrix ι ι S :=
  Matrix.of fun i j ↦ (1 - y i ^ d) * M i j + if i = j then d * y i ^ d else 0

omit [Fintype ι] in
@[simp]
theorem nahmClearedMatrix_apply (y : ι → S) (i j : ι) :
    nahmClearedMatrix M d y i j = (1 - y i ^ d) * M i j + if i = j then d * y i ^ d else 0 :=
  (rfl)

/-- The cleared matrix is `diag(1 - yᵈ) M + d diag(yᵈ)`. -/
theorem nahmClearedMatrix_eq (y : ι → S) :
    nahmClearedMatrix M d y =
      diagonal (fun i ↦ 1 - y i ^ d) * M.map (Int.cast) + (d : S) • diagonal (fun i ↦ y i ^ d) := by
  ext i j
  rcases eq_or_ne i j with rfl | hij <;> simp [diagonal_mul, *]

/-- If `M = d A`, the cleared matrix is `d (diag(1 - yᵈ) A + diag(yᵈ))`. -/
theorem nahmClearedMatrix_eq_smul {A : Matrix ι ι S} (hM : M.map (Int.cast) = (d : S) • A)
    (y : ι → S) :
    nahmClearedMatrix M d y =
      (d : S) • (diagonal (fun i ↦ 1 - y i ^ d) * A + diagonal fun i ↦ y i ^ d) := by
  rw [nahmClearedMatrix_eq, hM, Matrix.mul_smul, smul_add]

omit [Fintype ι] in
/-- The cleared matrix commutes with ring homomorphisms. -/
@[simp]
theorem map_nahmClearedMatrix {T F : Type*} [CommRing T] [FunLike F S T] [RingHomClass F S T]
    (f : F) (y : ι → S) :
    (nahmClearedMatrix M d y).map f = nahmClearedMatrix M d (f ∘ y) := by
  ext i j
  simp [apply_ite f]

/-- The determinant of the cleared matrix commutes with ring homomorphisms. -/
theorem map_det_nahmClearedMatrix {T F : Type*} [CommRing T] [FunLike F S T]
    [RingHomClass F S T] (f : F) (y : ι → S) :
    f (nahmClearedMatrix M d y).det = (nahmClearedMatrix M d (f ∘ y)).det := by
  rw [← map_nahmClearedMatrix, ← RingHom.coe_coe f, RingHom.map_det, RingHom.mapMatrix_apply]

/-- For equations with total integer powers and arbitrary coefficients, a nonsingular
cleared matrix forces all coordinates to be nonzero. A zero coordinate kills every
monomial in which it occurs, so the corresponding matrix column vanishes. -/
theorem coord_ne_zero_of_det_nahmClearedMatrix_ne_zero {K : Type*} [Field K]
    {A : Matrix ι ι ℤ} {d : ℕ} {z : ι → K} {c : ι → K}
    (he : ∀ i, 1 - z i ^ d = c i * ∏ j, z j ^ A i j)
    (hd : (nahmClearedMatrix A d z).det ≠ 0) (j : ι) : z j ≠ 0 := by
  intro hj
  apply hd
  apply det_eq_zero_of_column_eq_zero j
  intro i
  have h : (1 - z i ^ d) * (A i j : K) = 0 := by
    by_cases ha : A i j = 0
    · simp [ha]
    · have hp : ∏ k, z k ^ A i k = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ j) ((zpow_eq_zero_iff ha).mpr hj)
      rw [he, hp, mul_zero, zero_mul]
  rw [nahmClearedMatrix_apply, h, zero_add]
  split
  · subst i
    cases d <;> simp [hj]
  · rfl

/-- Evaluating the determinant of the cleared matrix of the variables at `y` gives the determinant
of the cleared matrix of `y`. -/
@[simp]
theorem aeval_det_nahmClearedMatrix_X (y : ι → S) :
    aeval y (nahmClearedMatrix M d (X : ι → MvPolynomial ι R)).det =
      (nahmClearedMatrix M d y).det := by
  rw [map_det_nahmClearedMatrix, Function.comp_def]
  simp

/-- `Xⱼ ∂Pᵢ/∂Xⱼ` as a polynomial identity: the Euler operator applied to the clearing polynomial
`Pᵢ`. -/
private theorem X_mul_pderiv_nahmClearingPolynomial (i j : ι) :
    X j * pderiv j (nahmClearingPolynomial M d ε i) =
      (1 - X i ^ d) * (((-M i j).toNat : MvPolynomial ι R) * ∏ k, X k ^ (-M i k).toNat) -
        (if i = j then (d : MvPolynomial ι R) * X i ^ d else 0) * ∏ k, X k ^ (-M i k).toNat -
          C (ε i) * (((M i j).toNat : MvPolynomial ι R) * ∏ k, X k ^ (M i k).toNat) := by
  have hX : X j * pderiv j (X i ^ d : MvPolynomial ι R) =
      if i = j then (d : MvPolynomial ι R) * X i ^ d else 0 := by
    simpa [Pi.single_apply, eq_comm] using X_mul_pderiv_prod_X_pow (R := R) (Pi.single i d) j
  have hN := X_mul_pderiv_prod_X_pow (R := R) (fun k ↦ (-M i k).toNat) j
  have hP := X_mul_pderiv_prod_X_pow (R := R) (fun k ↦ (M i k).toNat) j
  simp only [nahmClearingPolynomial_def, map_sub, Derivation.leibniz, pderiv_C, pderiv_one,
    smul_eq_mul] at hN hP ⊢
  linear_combination (-∏ k, X k ^ (-M i k).toNat) * hX + (1 - X i ^ d) * hN - C (ε i) * hP

/-- **The cleared Jacobian matrix.** At a zero `y` of the `i`-th clearing polynomial,
`yⱼ ∂Pᵢ/∂Yⱼ (y) = -(∏ₖ yₖ ^ max(-Mᵢₖ, 0)) (Bₘ)ᵢⱼ`, where `Bₘ = diag(1 - yᵈ) M + d diag(yᵈ)`. -/
theorem mul_aeval_pderiv_nahmClearingPolynomial {y : ι → S} {i : ι}
    (hy : aeval y (nahmClearingPolynomial M d ε i) = 0) (j : ι) :
    y j * aeval y (pderiv j (nahmClearingPolynomial M d ε i)) =
      -((∏ k, y k ^ (-M i k).toNat) * nahmClearedMatrix M d y i j) := by
  have h := congrArg (aeval y) (X_mul_pderiv_nahmClearingPolynomial M d ε i j)
  rw [aeval_nahmClearingPolynomial, sub_eq_zero] at hy
  simp only [map_mul, map_sub, map_prod, map_pow, aeval_X, map_natCast, aeval_C, map_one] at h
  have hM : (M i j : S) = (M i j).toNat - (-M i j).toNat := by
    have := congrArg (Int.cast : ℤ → S) (Int.toNat_sub_toNat_neg (M i j))
    push_cast at this
    exact this.symm
  rw [h, nahmClearedMatrix_apply, hM]
  split_ifs <;> simp only [map_mul, map_natCast, map_pow, aeval_X, map_zero] <;>
    linear_combination (M i j).toNat * hy

/-- **The cleared Jacobian matrix on the torus.** At a common zero `y` of the clearing
polynomials with unit coordinates, the Jacobian matrix of the clearing polynomials is
`-diag(∏ₖ yₖ ^ max(-Mᵢₖ, 0)) · Bₘ · diag(y⁻¹)`. -/
theorem aeval_pderiv_nahmClearingPolynomial {y : ι → Sˣ}
    (hy : ∀ i, aeval (fun j ↦ (y j : S)) (nahmClearingPolynomial M d ε i) = 0) :
    (Matrix.of fun i j ↦ aeval (fun k ↦ (y k : S)) (pderiv j (nahmClearingPolynomial M d ε i))) =
      -(diagonal (fun i ↦ ∏ k, (y k : S) ^ (-M i k).toNat) *
        nahmClearedMatrix M d (fun k ↦ (y k : S)) * diagonal (fun j ↦ ((y j)⁻¹ : Sˣ).val)) := by
  ext i j
  have h := mul_aeval_pderiv_nahmClearingPolynomial M d ε (hy i) j
  simp only [Matrix.of_apply, Matrix.neg_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [← neg_mul, Units.eq_mul_inv_iff_mul_eq, mul_comm, h]

/-- **The cleared Jacobian determinant.** At a common zero `y` of the clearing polynomials with
unit coordinates, the Jacobian determinant is
`(-1) ^ N (∏ᵢ ∏ₖ yₖ ^ max(-Mᵢₖ, 0)) (∏ᵢ yᵢ⁻¹) det Bₘ`, where `N` is the number of coordinates. -/
theorem aeval_jacobian_nahmClearingPolynomial {y : ι → Sˣ}
    (hy : ∀ i, aeval (fun j ↦ (y j : S)) (nahmClearingPolynomial M d ε i) = 0) :
    aeval (fun k ↦ (y k : S)) (jacobian (nahmClearingPolynomial M d ε)) =
      (-1) ^ Fintype.card ι * ↑(∏ i, ∏ k, y k ^ (-M i k).toNat) * ↑(∏ i, (y i)⁻¹) *
        (nahmClearedMatrix M d fun k ↦ (y k : S)).det := by
  rw [aeval_jacobian, aeval_pderiv_nahmClearingPolynomial M d ε hy, det_neg, det_mul, det_mul,
    det_diagonal, det_diagonal]
  simp only [Units.coe_prod, Units.val_pow_eq_pow_val]
  ring

/-- At a common zero with unit coordinates, the Jacobian determinant of the clearing polynomials
is a unit exactly when `det Bₘ` is. -/
theorem isUnit_aeval_jacobian_nahmClearingPolynomial_iff {y : ι → Sˣ}
    (hy : ∀ i, aeval (fun j ↦ (y j : S)) (nahmClearingPolynomial M d ε i) = 0) :
    IsUnit (aeval (fun k ↦ (y k : S)) (jacobian (nahmClearingPolynomial M d ε))) ↔
      IsUnit (nahmClearedMatrix M d fun k ↦ (y k : S)).det := by
  rw [aeval_jacobian_nahmClearingPolynomial M d ε hy, IsUnit.mul_iff, and_iff_right]
  exact ((isUnit_neg_one.pow _).mul (Units.isUnit _)).mul (Units.isUnit _)

/-! ### Algebraicity of coherent solutions -/

/-- **Coherent solutions with nondegenerate cleared matrix are integral.** Let `K` be a field,
`ε` signs in `K` and `y` a tuple of units of a `K`-algebra solving the coherent equations
`1 - yᵢ ^ d = εᵢ ∏ⱼ yⱼ ^ Mᵢⱼ`. If `det Bₘ` is a unit, every coordinate of `y` is integral over
`K`. -/
theorem isIntegral_of_isUnit_det_nahmClearedMatrix {K : Type*} [Field K] [Algebra K S]
    (ε : ι → K) {y : ι → Sˣ}
    (hy : ∀ i, 1 - (y i : S) ^ d = algebraMap K S (ε i) * ↑(∏ j, y j ^ M i j))
    (hB : IsUnit (nahmClearedMatrix M d fun k ↦ (y k : S)).det) (i : ι) :
    IsIntegral K (y i : S) := by
  have hy' i := (aeval_nahmClearingPolynomial_eq_zero_iff M d ε y i).mpr (hy i)
  have hJ := (isUnit_aeval_jacobian_nahmClearingPolynomial_iff M d ε hy').mpr hB
  exact (isSeparable_of_aeval_jacobian_mem_nonZeroDivisors hy' hJ.mem_nonZeroDivisors i).isIntegral

/-- **Coherent solutions with nondegenerate cleared matrix generate finite extensions.** Over a
field `L` containing `K`, the coordinates of a solution of the coherent equations with
`det Bₘ ≠ 0` generate a finite extension of `K`. -/
theorem finiteDimensional_adjoin_range_of_det_nahmClearedMatrix_ne_zero {K L : Type*} [Field K]
    [Field L] [Algebra K L] (ε : ι → K) {y : ι → Lˣ}
    (hy : ∀ i, 1 - (y i : L) ^ d = algebraMap K L (ε i) * ↑(∏ j, y j ^ M i j))
    (hB : (nahmClearedMatrix M d fun k ↦ (y k : L)).det ≠ 0) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range fun k ↦ (y k : L))) :=
  IntermediateField.finiteDimensional_adjoin <| by
    rintro _ ⟨i, rfl⟩
    exact isIntegral_of_isUnit_det_nahmClearedMatrix M d ε hy hB.isUnit i

end TauCeti
