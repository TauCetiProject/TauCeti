/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Block
public import TauCeti.LinearAlgebra.Matrix.MvPolynomial.LeadingMinor.Basic
import TauCeti.Order.Fin.Basic

/-!
# Leading-minor weight vectors on rectangular matrices

An exponent vector `e : Fin (min m n) → ℕ` gives the product
`TauCeti.rectangularLeadingMinorProd R e` of the leading minors of the generic `m × n` matrix,
the minor on the first `a + 1` rows and columns appearing with exponent `e a`. Its associated
partition is `TauCeti.leadingMinorWeight e`, with `j`-th part `∑_{a ≥ j} e a`; conversely
`TauCeti.leadingMinorExponent` recovers the exponents from an antitone partition. The product is
a nonzero polynomial over a nontrivial coefficient ring, homogeneous of degree the sum of the
parts of `leadingMinorWeight e`. Under the substitution `X ↦ gᵀ * X * h` with upper triangular
`g` and `h`, it is multiplied by the diagonal characters of `g` and `h` with exponents
`leadingMinorWeight e`, the characters ignoring the diagonal entries beyond `min m n`. So it is a
joint Borel weight vector, fixed by both upper unitriangular groups. Its value at the rectangular
identity `Matrix.rectangularIdentity m n R` is `1`.

Over a field of characteristic zero these products span the highest weight lines of the Cauchy
decomposition of the polynomial functions on `m × n` matrices: the joint Borel weight space is the
line spanned by the product (`TauCeti.mem_span_rectangularLeadingMinorProd_iff`), and the product
lies in the Cauchy summand of its weight (`TauCeti.cauchyHighestMinor_mem_cauchySummand`).

The weight calculation is the leading-minor construction of R. Howe, *Perspectives on
invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1. We use the square weight calculation
on the largest common leading block.
-/

public section

open Finset Matrix MvPolynomial

namespace TauCeti

variable {m n : ℕ} {R S : Type*} [CommRing R]

/-- The product of leading minors of a generic `m × n` matrix. For `a : Fin (min m n)`,
`e a` is the exponent of the minor on the first `a + 1` rows and columns. -/
noncomputable def rectangularLeadingMinorProd (R : Type*) [CommRing R]
    (e : Fin (min m n) → ℕ) : MvPolynomial (Fin m × Fin n) R :=
  rename (Prod.map (Fin.castLE (min_le_left m n)) (Fin.castLE (min_le_right m n)))
    (leadingMinorProd R e)

/-- The rectangular product is the square product on the largest common leading block, renamed
into the variables of the `m × n` matrix. -/
theorem rectangularLeadingMinorProd_def (e : Fin (min m n) → ℕ) :
    rectangularLeadingMinorProd R e =
      rename (Prod.map (Fin.castLE (min_le_left m n)) (Fin.castLE (min_le_right m n)))
        (leadingMinorProd R e) := (rfl)

/-- The rectangular product as a product of powers of the generic minors on the common initial
segments of the rows and columns. -/
theorem rectangularLeadingMinorProd_eq_prod (e : Fin (min m n) → ℕ) :
    rectangularLeadingMinorProd R e = ∏ a, (mvPolynomialMinor R
      (fun j : {j : Fin (min m n) // j ≤ a} ↦ Fin.castLE (min_le_left m n) j.val)
      (fun j : {j : Fin (min m n) // j ≤ a} ↦ Fin.castLE (min_le_right m n) j.val)) ^ e a := by
  rw [rectangularLeadingMinorProd_def, leadingMinorProd_def, map_prod]
  refine prod_congr rfl fun a _ ↦ ?_
  rw [map_pow]
  congr 1
  simp only [mvPolynomialMinor_eq_det_submatrix, AlgHom.map_det]
  congr 1
  ext i j
  simp [Prod.map_apply]

/-- A product of rectangular leading minors has value `1` on the rectangular identity, since each
leading minor of the rectangular identity is the determinant of an identity matrix. -/
@[simp]
theorem eval_rectangularLeadingMinorProd_rectangularIdentity (e : Fin (min m n) → ℕ) :
    eval (fun ij : Fin m × Fin n ↦ rectangularIdentity m n R ij.1 ij.2)
      (rectangularLeadingMinorProd R e) = 1 := by
  classical
  rw [← aeval_eq_eval, rectangularLeadingMinorProd_eq_prod, map_prod]
  refine prod_eq_one fun a _ ↦ ?_
  rw [map_pow, aeval_mvPolynomialMinor, rectangularIdentity_submatrix_eq_one
    (f := fun j : {j // j ≤ a} ↦ Fin.castLE (min_le_left m n) j.val)
    (g := fun j : {j // j ≤ a} ↦ Fin.castLE (min_le_right m n) j.val)
    (fun _ _ h ↦ Subtype.ext (Fin.castLE_injective _ h)) fun _ ↦ rfl, det_one, one_pow]

/-- With all exponents zero the rectangular product is `1`. -/
@[simp]
theorem rectangularLeadingMinorProd_zero :
    rectangularLeadingMinorProd R (0 : Fin (min m n) → ℕ) = 1 := by
  simp [rectangularLeadingMinorProd_def]

/-- Adding the exponent vectors multiplies the rectangular products. -/
theorem rectangularLeadingMinorProd_add (e f : Fin (min m n) → ℕ) :
    rectangularLeadingMinorProd R (e + f) =
      rectangularLeadingMinorProd R e * rectangularLeadingMinorProd R f := by
  simp [rectangularLeadingMinorProd_def, leadingMinorProd_add]

/-- The rectangular product is homogeneous of degree the sum of the parts of the associated
partition `leadingMinorWeight e`. -/
theorem isHomogeneous_rectangularLeadingMinorProd (e : Fin (min m n) → ℕ) :
    (rectangularLeadingMinorProd R e).IsHomogeneous (∑ j, leadingMinorWeight e j) := by
  rw [rectangularLeadingMinorProd_def]
  exact (isHomogeneous_leadingMinorProd e).rename_isHomogeneous

/-- Products of rectangular leading minors are nonzero over a nontrivial ring. -/
theorem rectangularLeadingMinorProd_ne_zero [Nontrivial R] (e : Fin (min m n) → ℕ) :
    rectangularLeadingMinorProd R e ≠ 0 := by
  rw [rectangularLeadingMinorProd_def]
  exact (rename_injective _ ((Fin.castLE_injective _).prodMap (Fin.castLE_injective _))).ne
    (leadingMinorProd_ne_zero e)

/-- With lower triangular `L` and upper triangular `U`, substituting `L * X * U` acts on the
rectangular product by its joint diagonal weight, computed on the common leading indices.
The three matrices can have entries in any commutative `R`-algebra. -/
theorem aeval_rectangularLeadingMinorProd_mul_mul [CommRing S] [Algebra R S]
    {L : Matrix (Fin m) (Fin m) S} {U : Matrix (Fin n) (Fin n) S}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    (X : Matrix (Fin m) (Fin n) S) (e : Fin (min m n) → ℕ) :
    aeval (fun ij : Fin m × Fin n ↦ (L * X * U) ij.1 ij.2) (rectangularLeadingMinorProd R e) =
    (∏ j, (L (Fin.castLE (min_le_left m n) j) (Fin.castLE (min_le_left m n) j) *
      U (Fin.castLE (min_le_right m n) j) (Fin.castLE (min_le_right m n) j)) ^
        leadingMinorWeight e j) *
      aeval (fun ij : Fin m × Fin n ↦ X ij.1 ij.2) (rectangularLeadingMinorProd R e) := by
  let r := Fin.castLEEmb (min_le_left m n)
  let c := Fin.castLEEmb (min_le_right m n)
  have hblock := submatrix_mul_mul_of_isLowerTriangular_of_isUpperTriangular X hL hU r c
    (by simpa [r] using Fin.isLowerSet_range_castLE (min_le_left m n))
    (by simpa [c] using Fin.isLowerSet_range_castLE (min_le_right m n))
  -- Renaming the variables along the leading block evaluates on the submatrix of that block.
  have hsub (M : Matrix (Fin m) (Fin n) S) :
      (fun ij : Fin m × Fin n ↦ M ij.1 ij.2) ∘
          Prod.map (Fin.castLE (min_le_left m n)) (Fin.castLE (min_le_right m n)) =
        fun ij ↦ M.submatrix r c ij.1 ij.2 := by
    ext ij
    simp [r, c]
  rw [rectangularLeadingMinorProd_def, aeval_rename, aeval_rename, hsub, hsub]
  have hL' : (L.submatrix r r).IsLowerTriangular :=
    fun _ _ hij ↦ hL (Fin.strictMono_castLE (min_le_left m n) hij)
  have hU' : (U.submatrix c c).IsUpperTriangular :=
    fun _ _ hij ↦ hU (Fin.strictMono_castLE (min_le_right m n) hij)
  -- The square case, on the leading block.
  rw [hblock, aeval_leadingMinorProd_mul_mul hL' hU']
  simp [r, c]

/-- Under substitution of `gᵀ * X * h` for the generic rectangular matrix `X`, upper
triangular `g` and `h` act on the leading-minor product through its two diagonal weights. -/
theorem aeval_rectangularLeadingMinorProd_transpose_mul_mul
    {g : Matrix (Fin m) (Fin m) R} {h : Matrix (Fin n) (Fin n) R}
    (hg : g.IsUpperTriangular) (hh : h.IsUpperTriangular) (e : Fin (min m n) → ℕ) :
    aeval (fun ij : Fin m × Fin n ↦
      (gᵀ.map C * mvPolynomialX (Fin m) (Fin n) R * h.map C :
        Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) R)) ij.1 ij.2)
      (rectangularLeadingMinorProd R e) =
    (∏ j, (g (Fin.castLE (min_le_left m n) j) (Fin.castLE (min_le_left m n) j) *
      h (Fin.castLE (min_le_right m n) j) (Fin.castLE (min_le_right m n) j)) ^
        leadingMinorWeight e j) • rectangularLeadingMinorProd R e := by
  have hX : (fun ij : Fin m × Fin n ↦ mvPolynomialX (Fin m) (Fin n) R ij.1 ij.2) =
      (X : Fin m × Fin n → MvPolynomial (Fin m × Fin n) R) := by
    funext ij
    simp [mvPolynomialX_apply]
  have hgt : gᵀ.IsLowerTriangular := fun _ _ hij ↦ hg hij
  simpa only [Matrix.map_apply, transpose_apply, hX, aeval_X_left_apply, smul_eq_C_mul, map_prod,
    map_pow, map_mul] using
    aeval_rectangularLeadingMinorProd_mul_mul (R := R) (hgt.map C) (hh.map C)
      (mvPolynomialX (Fin m) (Fin n) R) e

/-- For the action by `X ↦ gᵀ * X * h`, upper unitriangular matrices in both factors fix
all products of rectangular leading minors. -/
theorem aeval_rectangularLeadingMinorProd_transpose_mul_mul_of_isUpperUnitriangular
    {g : Matrix (Fin m) (Fin m) R} {h : Matrix (Fin n) (Fin n) R}
    (hg : g.IsUpperUnitriangular) (hh : h.IsUpperUnitriangular) (e : Fin (min m n) → ℕ) :
    aeval (fun ij : Fin m × Fin n ↦
      (gᵀ.map C * mvPolynomialX (Fin m) (Fin n) R * h.map C :
        Matrix (Fin m) (Fin n) (MvPolynomial (Fin m × Fin n) R)) ij.1 ij.2)
      (rectangularLeadingMinorProd R e) = rectangularLeadingMinorProd R e := by
  rw [aeval_rectangularLeadingMinorProd_transpose_mul_mul hg.isUpperTriangular hh.isUpperTriangular]
  simp [hg.apply_diag, hh.apply_diag]

end TauCeti
