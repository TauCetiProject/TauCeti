/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Elementary
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Steinberg.Weyl.Basic

/-! # Unit-parameter Weyl elements of the special linear group

The three-transvection Weyl word exchanges two coordinate root subgroups. Its two
off-diagonal entries are a unit and the negative inverse unit. The word lies in the elementary
subgroup, and conjugation by it exchanges opposite transvections with the corresponding square
scale factors and inverts the two-coordinate unit diagonal matrix
(`Matrix.SpecialLinearGroup.transvectionWeylUnit_mul_diag2nUnit_mul_inv`). The word has finite
order (`Matrix.SpecialLinearGroup.isOfFinOrder_transvectionWeylUnit`), and over a nontrivial ring it
is not central (`Matrix.SpecialLinearGroup.transvectionWeylUnit_notMem_center`).
-/

public section

namespace Matrix.SpecialLinearGroup

open TauCeti

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] {i j : n}

/-- The unit-parameter Weyl word in the special linear group. -/
def transvectionWeylUnit (hij : i ≠ j) (t : Rˣ) : SpecialLinearGroup n R :=
  transvection hij (t : R) * transvection hij.symm (-((t⁻¹ : Rˣ) : R)) *
    transvection hij (t : R)

/-- The public defining product of the unit-parameter Weyl word. -/
theorem transvectionWeylUnit_def (hij : i ≠ j) (t : Rˣ) :
    transvectionWeylUnit hij t =
      transvection hij (t : R) * transvection hij.symm (-((t⁻¹ : Rˣ) : R)) *
        transvection hij (t : R) := by
  rfl

/-- The unit-parameter Weyl word belongs to the elementary subgroup. -/
@[simp]
theorem transvectionWeylUnit_mem_elementary (hij : i ≠ j) (t : Rˣ) :
    transvectionWeylUnit hij t ∈ elementary n R := by
  exact (elementary n R).mul_mem
    ((elementary n R).mul_mem (transvection_mem_elementary hij (t : R))
      (transvection_mem_elementary hij.symm (-((t⁻¹ : Rˣ) : R))))
    (transvection_mem_elementary hij (t : R))

/-- Forgetting determinant one identifies the native Weyl word with the image of the
Steinberg Weyl word. -/
private theorem toGL_transvectionWeylUnit (hij : i ≠ j) (t : Rˣ) :
    toGL (transvectionWeylUnit hij t) = IndexedSteinbergGroup.toGL
      (IndexedSteinbergGroup.w hij t) := by
  simp only [transvectionWeylUnit, IndexedSteinbergGroup.w_def, map_mul,
    IndexedSteinbergGroup.toGL_x, toGL_transvection_eq_transvectionUnit]

/-- The Weyl word has the block `[[0,t],[-t⁻¹,0]]` at its distinguished coordinates and is the
identity on all other coordinates. -/
theorem coe_transvectionWeylUnit (hij : i ≠ j) (t : Rˣ) :
    ((transvectionWeylUnit hij t : SpecialLinearGroup n R) : Matrix n n R) =
      1 - Matrix.single i i 1 - Matrix.single j j 1 + Matrix.single i j (t : R) -
        Matrix.single j i ((t⁻¹ : Rˣ) : R) := by
  -- Forgetting determinant one leaves the underlying matrix unchanged, so the existing
  -- Steinberg-to-GL matrix formula computes this native SL word without another expansion.
  change (toGL (transvectionWeylUnit hij t) : Matrix n n R) = _
  rw [toGL_transvectionWeylUnit]
  exact IndexedSteinbergGroup.coe_toGL_w hij t

/-- Over a nontrivial ring, the Weyl word is not central: it has a nonzero entry off the
diagonal. -/
theorem transvectionWeylUnit_notMem_center [Nontrivial R] (hij : i ≠ j) (t : Rˣ) :
    transvectionWeylUnit hij t ∉ Subgroup.center (SpecialLinearGroup n R) := fun h ↦ by
  obtain ⟨r, -, hr⟩ := mem_center_iff.mp h
  have h0 := congrFun₂ hr i j
  simp only [scalar_apply, diagonal_apply_ne _ hij, coe_transvectionWeylUnit] at h0
  exact t.ne_zero (by simpa [hij, hij.symm] using h0.symm)

/-- The Weyl word has finite order. -/
theorem isOfFinOrder_transvectionWeylUnit (hij : i ≠ j) (t : Rˣ) :
    IsOfFinOrder (transvectionWeylUnit hij t) := by
  -- The square is the diagonal matrix with the entries `-1` at `i` and `j`.
  have h : toGL (transvectionWeylUnit hij t) ^ 2 =
      GeneralLinearGroup.diagonal (Pi.mulSingle i (-1) * Pi.mulSingle j (-1)) := by
    have hw := congrArg IndexedSteinbergGroup.toGL (IndexedSteinbergGroup.w_mul_w hij t t)
    simp only [map_mul IndexedSteinbergGroup.toGL, map_inv IndexedSteinbergGroup.toGL,
      IndexedSteinbergGroup.toGL_h] at hw
    rw [toGL_transvectionWeylUnit, sq, hw, ← map_inv, ← map_mul]
    congr 1
    ext k
    by_cases hi : k = i <;> by_cases hj : k = j <;> simp_all
  refine toGL_injective.isOfFinOrder_iff.1 (isOfFinOrder_iff_pow_eq_one.2 ⟨2 * 2, by decide, ?_⟩)
  have hsq : (Pi.mulSingle i (-1) * Pi.mulSingle j (-1) : n → Rˣ) ^ 2 = 1 := by
    simp [mul_pow, ← Pi.mulSingle_pow]
  rw [pow_mul, h, ← map_pow, hsq, map_one]

/-- Conjugation by the unit-parameter Weyl word exchanges the root and rescales by `-t⁻²`. -/
@[simp]
theorem transvectionWeylUnit_mul_transvection_mul_inv (hij : i ≠ j) (t : Rˣ) (a : R) :
    transvectionWeylUnit hij t * transvection hij a * (transvectionWeylUnit hij t)⁻¹ =
      transvection hij.symm (-(((t⁻¹ : Rˣ) : R) ^ 2 * a)) := by
  apply toGL_injective
  simp only [map_mul, map_inv, toGL_transvection_eq_transvectionUnit,
    toGL_transvectionWeylUnit]
  simp only [IndexedSteinbergGroup.toGL_w]
  let v : n → Rˣ := Pi.mulSingle i (-t⁻¹) * Pi.mulSingle j t
  calc
    (permutationGL (Equiv.swap i j) * GeneralLinearGroup.diagonal v) *
        transvectionUnit hij a *
          (permutationGL (Equiv.swap i j) * GeneralLinearGroup.diagonal v)⁻¹ =
      permutationGL (Equiv.swap i j) *
        (GeneralLinearGroup.diagonal v * transvectionUnit hij a *
          (GeneralLinearGroup.diagonal v)⁻¹) *
        (permutationGL (Equiv.swap i j))⁻¹ := by group
    _ = transvectionUnit hij.symm ((v i : R) * a * (((v j)⁻¹ : Rˣ) : R)) := by
      rw [diagGL_mul_transvectionUnit_mul_inv, permutationGL_swap_inv,
        permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap]
    _ = _ := by
      congr 1
      simp [v, hij, hij.symm, pow_two, mul_comm, mul_left_comm]

/-- Conjugation by the unit-parameter Weyl word exchanges the opposite root and rescales
by `-t²`. -/
@[simp]
theorem transvectionWeylUnit_mul_transvection_symm_mul_inv (hij : i ≠ j) (t : Rˣ) (a : R) :
    transvectionWeylUnit hij t * transvection hij.symm a * (transvectionWeylUnit hij t)⁻¹ =
      transvection hij (-((t : R) ^ 2 * a)) := by
  apply toGL_injective
  simp only [map_mul, map_inv, toGL_transvection_eq_transvectionUnit,
    toGL_transvectionWeylUnit]
  simp only [IndexedSteinbergGroup.toGL_w]
  let v : n → Rˣ := Pi.mulSingle i (-t⁻¹) * Pi.mulSingle j t
  calc
    (permutationGL (Equiv.swap i j) * GeneralLinearGroup.diagonal v) *
        transvectionUnit hij.symm a *
          (permutationGL (Equiv.swap i j) * GeneralLinearGroup.diagonal v)⁻¹ =
      permutationGL (Equiv.swap i j) *
        (GeneralLinearGroup.diagonal v * transvectionUnit hij.symm a *
          (GeneralLinearGroup.diagonal v)⁻¹) *
        (permutationGL (Equiv.swap i j))⁻¹ := by group
    _ = transvectionUnit hij ((v j : R) * a * (((v i)⁻¹ : Rˣ) : R)) := by
      rw [diagGL_mul_transvectionUnit_mul_inv, permutationGL_swap_inv]
      simpa only [Equiv.swap_comm] using
        permutationGL_swap_mul_transvectionUnit_mul_permutationGL_swap hij.symm
          ((v j : R) * a * (((v i)⁻¹ : Rˣ) : R))
    _ = _ := by
      congr 1
      simp [v, hij, hij.symm, pow_two, mul_comm, mul_left_comm]

/-- Conjugation by the unit-parameter Weyl word inverts the unit diagonal matrix at its two
distinguished coordinates. -/
@[simp]
theorem transvectionWeylUnit_mul_diag2nUnit_mul_inv (hij : i ≠ j) (t u : Rˣ) :
    transvectionWeylUnit hij t * diag2nUnit hij u * (transvectionWeylUnit hij t)⁻¹ =
      diag2nUnit hij u⁻¹ := by
  rw [mul_inv_eq_iff_eq_mul]
  ext a b
  simp only [coe_mul, diag2nUnit_coe, coe_transvectionWeylUnit, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.sub_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;>
    by_cases hbj : b = j <;> simp_all [eq_comm, mul_comm]

end Matrix.SpecialLinearGroup
