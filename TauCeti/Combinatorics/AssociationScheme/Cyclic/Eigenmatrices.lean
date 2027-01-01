/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Combinatorics.AssociationScheme.Cyclic.Basic
public import TauCeti.Combinatorics.AssociationScheme.Eigenmatrices
public import TauCeti.Combinatorics.AssociationScheme.Cometric
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import TauCeti.Analysis.Fourier.ZMod.Matrix
import TauCeti.Combinatorics.AssociationScheme.Metric

/-!
# The spectrum of the cyclic schemes

The primitive idempotents of the cyclic scheme on `ZMod m` are the cosine kernels
`E_j (x, y) = m⁻¹ v_j cos (2π j (x - y) / m)` for `j ≤ m / 2`, where `v_j` is the valency of class
`j` (`TauCeti.isPrimitiveIdempotents_cyclicIdempotent`): `E_j` is the orthogonal projection onto
the span of the characters `x ↦ exp (± 2π i j x / m)`. Both eigenmatrices of the scheme have the
entries `v_j cos (2π i j / m)` (`TauCeti.eigenmatrix_cyclicRel`,
`TauCeti.dualEigenmatrix_cyclicRel`). The proofs diagonalize the adjacency matrices and the cosine
kernels by the Fourier matrix `TauCeti.dftMatrix`.

Since the eigenmatrices agree, the Krein parameters are the intersection numbers
(`TauCeti.kreinParam_cyclicRel`), and the scheme, being metric, is also cometric
(`TauCeti.isCometric_cyclicRel`).

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Springer, 2012, §1.4.3 (the eigenvalues of
  the cycle) and §11.2 (the eigenmatrices of a scheme).
-/

public section

noncomputable section

namespace TauCeti

open Finset Matrix Real

variable {m : ℕ} [NeZero m]

variable (m) in
/-- The cosine kernel of index `j` on `ZMod m`, with entries `m⁻¹ v_j cos (2π j (x - y) / m)`, where
`v_j` is the valency of class `j` of the cyclic scheme. It depends on `x - y` only through the
cyclic class of `(x, y)`. -/
def cyclicIdempotent (j : Fin (m / 2 + 1)) : Matrix (ZMod m) (ZMod m) ℝ :=
  Matrix.of fun x y ↦
    (m : ℝ)⁻¹ * (valency (cyclicRel m) j * cos (2 * π * cyclicRel m x y * j / m))

/-- The entries of the cosine kernel of index `j`. -/
@[simp]
theorem cyclicIdempotent_apply (j : Fin (m / 2 + 1)) (x y : ZMod m) :
    cyclicIdempotent m j x y =
      (m : ℝ)⁻¹ * (valency (cyclicRel m) j * cos (2 * π * cyclicRel m x y * j / m)) :=
  (rfl)

/-- The real part of the standard character at a product of residues depends only on the cyclic
classes of the factors. -/
private theorem re_stdAddChar_mul (a b : ZMod m) :
    (ZMod.stdAddChar (a * b)).re = cos (2 * π * cyclicRel m b 0 * cyclicRel m a 0 / m) := by
  have hab : a * b = ((a.valMinAbs * b.valMinAbs : ℤ) : ZMod m) := by
    rw [Int.cast_mul, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
  have he : 2 * π * Complex.I * ((a.valMinAbs * b.valMinAbs : ℤ) : ℂ) / m =
      ((2 * π * b.valMinAbs * a.valMinAbs / m : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hab, ZMod.stdAddChar_coe, he, Complex.exp_ofReal_mul_I_re, ← cos_abs]
  simp only [cyclicRel_val, sub_zero, abs_div, abs_mul, Nat.abs_cast, Nat.abs_ofNat,
    abs_of_pos pi_pos, Nat.cast_natAbs, Int.cast_abs]

/-- The sum over `a` in class `j` of the characters `b ↦ exp (2π i a b / m)`. -/
private theorem sum_stdAddChar_mul (j : Fin (m / 2 + 1)) (b : ZMod m) :
    ∑ a with cyclicRel m a 0 = j, ZMod.stdAddChar (a * b) =
      ((valency (cyclicRel m) j * cos (2 * π * cyclicRel m b 0 * j / m) : ℝ) : ℂ) := by
  -- The class is closed under negation, so the sum equals its conjugate.
  have hneg : ∑ a with cyclicRel m a 0 = j, ZMod.stdAddChar (a * b) =
      ∑ a with cyclicRel m a 0 = j, (starRingEnd ℂ) (ZMod.stdAddChar (a * b)) := by
    refine sum_equiv (Equiv.neg _) (fun a ↦ ?_) fun a _ ↦ ?_
    · rw [mem_filter_univ, mem_filter_univ, Equiv.neg_apply,
        (cyclicRel_eq_cyclicRel_iff (-a) 0 a 0).2 (Or.inr (by ring))]
    · rw [Equiv.neg_apply, neg_mul, AddChar.map_neg_eq_conj, Complex.conj_conj]
  rw [← Complex.conj_eq_iff_re.1 ((map_sum _ _ _).trans hneg.symm), Complex.re_sum,
    sum_congr rfl fun a ha ↦ by rw [re_stdAddChar_mul, (mem_filter_univ a).1 ha], sum_const,
    nsmul_eq_mul, isAssocScheme_cyclicRel.valency_eq_card j 0]
  simp only [cyclicRel_comm 0]

/-- The Fourier matrix intertwines the cosine kernel of index `j` with the diagonal matrix whose
entry is `1` at the frequencies in class `j` and `0` at the others. -/
private theorem dftMatrix_mul_cyclicIdempotent (j : Fin (m / 2 + 1)) :
    dftMatrix m * Complex.ofRealHom.mapMatrix (cyclicIdempotent m j) =
      diagonal (fun a ↦ if cyclicRel m a 0 = j then 1 else 0) * dftMatrix m := by
  have h : Complex.ofRealHom.mapMatrix (cyclicIdempotent m j) =
      (dftMatrix m)⁻¹ * (diagonal (fun a ↦ if cyclicRel m a 0 = j then 1 else 0) *
        dftMatrix m) := by
    ext x y
    have hχ (a : ZMod m) : ZMod.stdAddChar (a * x) * ZMod.stdAddChar (-(y * a)) =
        ZMod.stdAddChar (a * (x - y)) := by
      rw [← AddChar.map_add_eq_mul]
      ring_nf
    rw [inv_dftMatrix, smul_mul_assoc, Matrix.smul_apply, Matrix.mul_apply]
    simp only [diagonal_mul, conjTranspose_dftMatrix_apply, dftMatrix_apply, mul_ite, one_mul,
      mul_zero, ite_mul, zero_mul, hχ]
    rw [← sum_filter, sum_stdAddChar_mul, RingHom.mapMatrix_apply, map_apply,
      cyclicIdempotent_apply, (cyclicRel_eq_cyclicRel_iff (x - y) 0 x y).2 (Or.inl (sub_zero _)),
      Complex.ofRealHom_eq_coe, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      smul_eq_mul]
  rw [h, mul_nonsing_inv_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (isUnit_dftMatrix m))]

/-- The Fourier matrix intertwines the adjacency matrix of class `j`, which is circulant, with the
diagonal matrix whose entry is `v_j cos (2π i j / m)` at the frequencies in class `i`. -/
private theorem dftMatrix_mul_adjMat_cyclicRel (j : Fin (m / 2 + 1)) :
    dftMatrix m * Complex.ofRealHom.mapMatrix (adjMat (cyclicRel m) j) =
      diagonal (fun a ↦
        ((valency (cyclicRel m) j * cos (2 * π * cyclicRel m a 0 * j / m) : ℝ) : ℂ)) *
          dftMatrix m := by
  have hc : Complex.ofRealHom.mapMatrix (adjMat (cyclicRel m) j) =
      circulant fun u ↦ if cyclicRel m u 0 = j then 1 else 0 := by
    ext x y
    rw [RingHom.mapMatrix_apply, map_apply, adjMat_apply, circulant_apply,
      apply_ite Complex.ofRealHom, map_one, map_zero,
      (cyclicRel_eq_cyclicRel_iff (x - y) 0 x y).2 (Or.inl (sub_zero _))]
  rw [hc, dftMatrix_mul_circulant]
  congr 2
  ext a
  simp only [ZMod.dft_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, ← mul_neg]
  rw [← sum_filter, sum_stdAddChar_mul,
    (cyclicRel_eq_cyclicRel_iff (-a) 0 a 0).2 (Or.inr (by ring))]

/-- Real matrices are equal when their products with the Fourier matrix are. -/
private theorem eq_of_dftMatrix_mul_eq {A B : Matrix (ZMod m) (ZMod m) ℝ}
    (h : dftMatrix m * Complex.ofRealHom.mapMatrix A =
      dftMatrix m * Complex.ofRealHom.mapMatrix B) : A = B :=
  map_injective Complex.ofRealHom.injective ((isUnit_dftMatrix m).mul_left_cancel h)

/-- The cosine kernels resolve the identity. -/
theorem sum_cyclicIdempotent : ∑ j, cyclicIdempotent m j = 1 := by
  apply eq_of_dftMatrix_mul_eq
  have hD : ∑ j, diagonal (fun a : ZMod m ↦ if cyclicRel m a 0 = j then (1 : ℂ) else 0) = 1 := by
    ext a b
    simp [Matrix.sum_apply, diagonal_apply, Matrix.one_apply]
  rw [map_sum, mul_sum, sum_congr rfl fun j _ ↦ dftMatrix_mul_cyclicIdempotent j, ← sum_mul, hD,
    map_one, one_mul, mul_one]

private theorem cyclicIdempotent_mul_eq_zero {i j : Fin (m / 2 + 1)} (hij : i ≠ j) :
    cyclicIdempotent m i * cyclicIdempotent m j = 0 := by
  apply eq_of_dftMatrix_mul_eq
  rw [map_mul, ← mul_assoc, dftMatrix_mul_cyclicIdempotent, mul_assoc,
    dftMatrix_mul_cyclicIdempotent, ← mul_assoc, diagonal_mul_diagonal, map_zero, mul_zero]
  -- No frequency is in both classes.
  ext a b
  rw [diagonal_mul]
  by_cases ha : cyclicRel m a 0 = i <;> simp [ha, hij]

/-- The cosine kernels form a complete orthogonal family of idempotents. -/
theorem completeOrthogonalIdempotents_cyclicIdempotent :
    CompleteOrthogonalIdempotents (cyclicIdempotent m) :=
  CompleteOrthogonalIdempotents.iff_ortho_complete.2
    ⟨fun _ _ ↦ cyclicIdempotent_mul_eq_zero, sum_cyclicIdempotent⟩

/-- The cosine kernels are the primitive idempotents of the cyclic scheme. -/
theorem isPrimitiveIdempotents_cyclicIdempotent :
    IsPrimitiveIdempotents (cyclicRel m) (cyclicIdempotent m) where
  complete := completeOrthogonalIdempotents_cyclicIdempotent
  ne_zero j h0 := by
    have h := congrFun (congrFun h0 0) 0
    simp [cyclicIdempotent_apply, NeZero.ne m, isAssocScheme_cyclicRel.valency_ne_zero] at h
  mem_bmAlgebra j := (mem_bmAlgebra_iff _).2 fun x y x' y' h ↦ by
    rw [cyclicIdempotent_apply, cyclicIdempotent_apply, h]
  apply_zero := by
    ext x y
    simp [cyclicIdempotent_apply, isAssocScheme_cyclicRel.valency_zero]

/-- **The first eigenmatrix of the cyclic scheme** has the entries `v_j cos (2π i j / m)`: these are
`2 cos (2π i j / m)`, except in column `0` and, for even `m`, in column `m / 2`. -/
theorem eigenmatrix_cyclicRel (i j : Fin (m / 2 + 1)) :
    eigenmatrix (cyclicRel m) (cyclicIdempotent m) i j =
      valency (cyclicRel m) j * cos (2 * π * i * j / m) := by
  refine eigenmatrix_eq_of_adjMat_mul_eq_smul isPrimitiveIdempotents_cyclicIdempotent ?_
  apply eq_of_dftMatrix_mul_eq
  rw [map_mul, ← mul_assoc, dftMatrix_mul_adjMat_cyclicRel, mul_assoc,
    dftMatrix_mul_cyclicIdempotent, ← mul_assoc, diagonal_mul_diagonal, RingHom.mapMatrix_apply,
    Matrix.map_smul' _ _ _ (map_mul _), mul_smul_comm, ← RingHom.mapMatrix_apply,
    dftMatrix_mul_cyclicIdempotent, ← smul_mul_assoc, ← diagonal_smul]
  congr 2
  ext a
  by_cases ha : cyclicRel m a 0 = i <;> simp [ha]

/-- **The second eigenmatrix of the cyclic scheme** is equal to the first. -/
theorem dualEigenmatrix_cyclicRel (i j : Fin (m / 2 + 1)) :
    dualEigenmatrix (cyclicRel m) (cyclicIdempotent m) i j =
      valency (cyclicRel m) j * cos (2 * π * i * j / m) := by
  obtain ⟨x, y, rfl⟩ := isAssocScheme_cyclicRel.exists_rel_eq i
  have he := isPrimitiveIdempotents_cyclicIdempotent.apply_eq_dualEigenmatrix j x y
  rw [cyclicIdempotent_apply, ZMod.card] at he
  exact (mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne m))) he).symm

/-- The Krein parameters of the cyclic scheme are its intersection numbers. -/
theorem kreinParam_cyclicRel (i j k : Fin (m / 2 + 1)) :
    kreinParam (cyclicRel m) (cyclicIdempotent m) i j k =
      intersectionNumber (cyclicRel m) i j k :=
  kreinParam_eq_intersectionNumber isAssocScheme_cyclicRel isPrimitiveIdempotents_cyclicIdempotent
    (by ext i j; rw [eigenmatrix_cyclicRel, dualEigenmatrix_cyclicRel]) i j k

/-- **The cyclic scheme is cometric** for the order `TauCeti.cyclicIdempotent` of its primitive
idempotents. -/
theorem isCometric_cyclicRel : IsCometric (cyclicRel m) (cyclicIdempotent m) := by
  simp_rw [isCometric_iff, kreinParam_cyclicRel]
  exact isAssocScheme_cyclicRel.metric_iff_intersectionNumber.1 dist_classGraph_cyclicRel

end TauCeti
