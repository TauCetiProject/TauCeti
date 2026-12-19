/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module
public import TauCeti.LinearAlgebra.Matrix.IntegerDecision
/-!
# Whole integer kernels and affine fibres by free coordinates

Supplied finite integer data are checked exactly. No normal-form existence or
algorithm is assumed. Includes signed, zero, rectangular and empty cases.
Prepared by jcguu95@gmail.com, aided by Muse Spark and Codex.
-/
@[expose] public section
open Function
namespace TauCeti.IntegerFibre


/-- A common column is free exactly at zero diagonal; every surplus column is free. -/
@[noinline, nospecialize]
def RawIntegerCertificate.isFreeIntegerCoordinate {m n : ℕ} (r : RawIntegerCertificate m n)
    (j : Fin n) : Bool := if hj : j.val < m then r.diagonal ⟨j.val, hj⟩ == 0 else true

/-- Ordinary finite computable carrier of ALL supplied free integer coordinates. -/
def RawIntegerCertificate.FreeIntegerCoordinate {m n : ℕ} (r : RawIntegerCertificate m n) :=
  {j : Fin n // r.isFreeIntegerCoordinate j = true}

/-- The finite free-coordinate carrier uses the actual Boolean predicate, without choice. -/
instance RawIntegerCertificate.freeIntegerCoordinateFintype {m n : ℕ} (r : RawIntegerCertificate
  m n) :
    Fintype r.FreeIntegerCoordinate := by
  unfold FreeIntegerCoordinate
  infer_instance

/-- Zero-extend supplied integer parameters at every nonfree coordinate. -/
@[noinline, nospecialize]
def RawIntegerCertificate.embedFreeIntegerCoordinates {m n : ℕ} (r : RawIntegerCertificate m n)
    (p : r.FreeIntegerCoordinate → ℤ) : Fin n → ℤ :=
  fun j ↦ if hf : r.isFreeIntegerCoordinate j = true then p ⟨j, hf⟩ else 0

/-- Restriction takes the exact supplied free coordinates of an integer vector. -/
@[noinline, nospecialize]
def RawIntegerCertificate.restrictFreeIntegerCoordinates {m n : ℕ} (r : RawIntegerCertificate m n)
    (y : Fin n → ℤ) : r.FreeIntegerCoordinate → ℤ := fun j ↦ y j.val

/-- The actual ORIGINAL integer kernel parameter vector is V times explicit zero extension. -/
@[noinline, nospecialize]
def RawIntegerCertificate.integerKernelParameterVector {m n : ℕ} (r : RawIntegerCertificate m n)
    (p : r.FreeIntegerCoordinate → ℤ) : Fin n → ℤ := r.V.mulVec (r.embedFreeIntegerCoordinates p)

/-- The inverse parameter map takes Vi times the original vector and restricts to the actual free
coordinates. -/
@[noinline, nospecialize]
def RawIntegerCertificate.integerKernelParameterCoordinates {m n : ℕ} (r : RawIntegerCertificate
  m n)
    (x : Fin n → ℤ) : r.FreeIntegerCoordinate → ℤ :=
  r.restrictFreeIntegerCoordinates (r.Vi.mulVec x)

/-- Exact common-coordinate predicate, preserving arbitrary signed nonzero and zero diagonals. -/
theorem RawIntegerCertificate.isFreeIntegerCoordinate_common {m n : ℕ}
    (r : RawIntegerCertificate m n) (j : Fin n) (hj : j.val < m) :
    r.isFreeIntegerCoordinate j = true ↔ r.diagonal ⟨j.val, hj⟩ = 0 := by
  simp [isFreeIntegerCoordinate, hj]

/-- EVERY surplus column is in the computable free-coordinate carrier. -/
theorem RawIntegerCertificate.isFreeIntegerCoordinate_surplus {m n : ℕ}
    (r : RawIntegerCertificate m n) (j : Fin n) (hj : ¬j.val < m) :
    r.isFreeIntegerCoordinate j = true := by
  simp [isFreeIntegerCoordinate, hj]

/-- Zero extension vanishes at every constrained nonzero-diagonal coordinate. -/
theorem RawIntegerCertificate.embedFreeIntegerCoordinates_nonfree {m n : ℕ}
    (r : RawIntegerCertificate m n) (p : r.FreeIntegerCoordinate → ℤ) (j : Fin n)
    (hj : r.isFreeIntegerCoordinate j ≠ true) : r.embedFreeIntegerCoordinates p j = 0 := by
  simp [embedFreeIntegerCoordinates, hj]

/-- Restriction after zero extension returns EVERY supplied integer parameter exactly. -/
theorem RawIntegerCertificate.restrict_embedFreeIntegerCoordinates {m n : ℕ}
    (r : RawIntegerCertificate m n) (p : r.FreeIntegerCoordinate → ℤ) :
    r.restrictFreeIntegerCoordinates (r.embedFreeIntegerCoordinates p) = p := by
  funext j
  rcases j with ⟨j, hj⟩
  simp [restrictFreeIntegerCoordinates, embedFreeIntegerCoordinates, hj]

/-- Zero extension after restriction is identity on ALL zero-supported integer vectors. -/
theorem RawIntegerCertificate.embed_restrictFreeIntegerCoordinates {m n : ℕ}
    (r : RawIntegerCertificate m n) (y : Fin n → ℤ)
    (hy : ∀ j, r.isFreeIntegerCoordinate j ≠ true → y j = 0) :
    r.embedFreeIntegerCoordinates (r.restrictFreeIntegerCoordinates y) = y := by
  funext j
  by_cases hj : r.isFreeIntegerCoordinate j = true
  · simp [embedFreeIntegerCoordinates, restrictFreeIntegerCoordinates, hj]
  · simp [embedFreeIntegerCoordinates, hj, hy j hj]

/-- The accepted common-row equation is expressed on the ORIGINAL raw diagonal matrix fields. -/
theorem RawIntegerCertificate.checkedDiagonal_commonRow {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (y : Fin n → ℤ) (i : Fin m) (hi : i.val < n) :
    r.D.mulVec y i = r.diagonal i * y ⟨i.val, hi⟩ := by
  simpa only [RawIntegerCertificate.toDiagonal, RawIntegerCertificate.toChange] using
    (r.toDiagonal M hv).common_row y i hi

/-- The accepted remaining-row equation is expressed on the ORIGINAL raw diagonal matrix fields. -/
theorem RawIntegerCertificate.checkedDiagonal_remainingRow {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (y : Fin n → ℤ) (i : Fin m) (hi : ¬i.val < n) : r.D.mulVec y i = 0 := by
  simpa only [RawIntegerCertificate.toChange] using (r.toDiagonal M hv).remaining_row y i hi

/-- The explicit ORIGINAL column matrices retain the accepted checked left inverse. -/
theorem RawIntegerCertificate.checkedIntegerColumnLeftInverse {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true) :
    r.Vi * r.V = 1 := (r.check_true_iff M).mp hv |>.2.2.1

/-- The explicit ORIGINAL column matrices retain the accepted checked right inverse. -/
theorem RawIntegerCertificate.checkedIntegerColumnRightInverse {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true) :
    r.V * r.Vi = 1 := (r.check_true_iff M).mp hv |>.2.2.2.1

/-- Every exact diagonal kernel vector vanishes at EVERY nonzero common diagonal coordinate. -/
theorem RawIntegerCertificate.diagonalKernel_nonfree_zero {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (y : Fin n → ℤ) (hy : r.D.mulVec y = 0) (j : Fin n)
    (hj : r.isFreeIntegerCoordinate j ≠ true) : y j = 0 := by
  have hm : j.val < m := by
    by_contra hn
    exact hj (r.isFreeIntegerCoordinate_surplus j hn)
  have hd : r.diagonal ⟨j.val, hm⟩ ≠ 0 := by
    intro hz
    exact hj ((r.isFreeIntegerCoordinate_common j hm).mpr hz)
  have he := r.checkedDiagonal_commonRow M hv y ⟨j.val, hm⟩ j.isLt
  have hz : r.diagonal ⟨j.val, hm⟩ * y j = 0 := by
    simpa only [he, Pi.zero_apply] using congrFun hy ⟨j.val, hm⟩
  exact (mul_eq_zero.mp hz).resolve_left hd

/-- Every explicitly zero-extended free parameter solves the FULL supplied rectangular diagonal
kernel equation. -/
theorem RawIntegerCertificate.embedFreeIntegerCoordinates_diagonal_zero {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (p : r.FreeIntegerCoordinate → ℤ) : r.D.mulVec (r.embedFreeIntegerCoordinates p) = 0 := by
  ext i
  by_cases hi : i.val < n
  · rw [r.checkedDiagonal_commonRow M hv _ i hi]
    by_cases hd : r.diagonal i = 0
    · simp only [hd, zero_mul, Pi.zero_apply]
    · have hf : r.isFreeIntegerCoordinate ⟨i.val, hi⟩ ≠ true := by
        intro hf
        exact hd ((r.isFreeIntegerCoordinate_common ⟨i.val, hi⟩ i.isLt).mp hf)
      rw [r.embedFreeIntegerCoordinates_nonfree p _ hf, mul_zero]
      rfl
  · exact r.checkedDiagonal_remainingRow M hv _ i hi

/-- The full diagonal integer kernel is EXACTLY the zero-support condition, not a prefix condition.
-/
theorem RawIntegerCertificate.diagonalKernel_iff_zeroSupport {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (y : Fin n → ℤ) : r.D.mulVec y = 0 ↔ ∀ j, r.isFreeIntegerCoordinate j ≠ true → y j = 0 := by
  constructor
  · exact r.diagonalKernel_nonfree_zero M hv y
  · intro hy
    rw [←r.embed_restrictFreeIntegerCoordinates y hy]
    exact r.embedFreeIntegerCoordinates_diagonal_zero M hv _

/-- EVERY direct parameter maps to the ORIGINAL exact integer kernel, using accepted matrix
reconstruction soundness. -/
theorem RawIntegerCertificate.integerKernelParameterVector_sound {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (p : r.FreeIntegerCoordinate → ℤ) : M.mulVec (r.integerKernelParameterVector p) = 0 := by
  apply (r.toChange M hv).reconstruct_sound
  simpa only [RawIntegerCertificate.toChange, Matrix.mulVec_zero] using
    r.embedFreeIntegerCoordinates_diagonal_zero M hv p

/-- ALL original integer kernel vectors satisfy zero support after the explicit Vi transform. -/
theorem RawIntegerCertificate.integerKernel_transformed_nonfree_zero {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (x : Fin n → ℤ) (hx : M.mulVec x = 0) :
    ∀ j, r.isFreeIntegerCoordinate j ≠ true → r.Vi.mulVec x j = 0 := by
  have hy := ((r.toChange M hv).equation_iff x 0).mp hx
  exact r.diagonalKernel_nonfree_zero M hv _ (by simpa only [RawIntegerCertificate.toChange,
    Matrix.mulVec_zero] using hy)

/-- First exact inverse: Vi restriction after V embedding returns EVERY integer parameter. -/
theorem RawIntegerCertificate.integerKernel_coordinates_vector {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (p : r.FreeIntegerCoordinate → ℤ) :
    r.integerKernelParameterCoordinates (r.integerKernelParameterVector p) = p := by
  change r.restrictFreeIntegerCoordinates (r.Vi.mulVec (r.V.mulVec
    (r.embedFreeIntegerCoordinates p))) = p
  rw [Matrix.mulVec_mulVec, r.checkedIntegerColumnLeftInverse M hv, Matrix.one_mulVec]
  exact r.restrict_embedFreeIntegerCoordinates p

/-- Second exact inverse: V embedding after Vi restriction recovers EVERY ORIGINAL integer kernel
vector. -/
theorem RawIntegerCertificate.integerKernel_vector_coordinates {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (x : Fin n → ℤ) (hx : M.mulVec x = 0) :
    r.integerKernelParameterVector (r.integerKernelParameterCoordinates x) = x := by
  change r.V.mulVec (r.embedFreeIntegerCoordinates (r.restrictFreeIntegerCoordinates
    (r.Vi.mulVec x))) = x
  rw [r.embed_restrictFreeIntegerCoordinates _ (r.integerKernel_transformed_nonfree_zero M hv x hx),
    Matrix.mulVec_mulVec, r.checkedIntegerColumnRightInverse M hv, Matrix.one_mulVec]

/-- Ordinary COMPUTABLE bijection onto the ENTIRE ORIGINAL integer kernel, with explicit two-sided
inverses. -/
@[noinline, nospecialize]
def RawIntegerCertificate.integerKernelParameterEquiv {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true) :
    (r.FreeIntegerCoordinate → ℤ) ≃ {x : Fin n → ℤ // M.mulVec x = 0} where
  toFun p := ⟨r.integerKernelParameterVector p, r.integerKernelParameterVector_sound M hv p⟩
  invFun x := r.integerKernelParameterCoordinates x.val
  left_inv p := r.integerKernel_coordinates_vector M hv p
  right_inv x := Subtype.ext (r.integerKernel_vector_coordinates M hv x.val x.property)

/-- Exact coverage of ALL original integer kernel vectors by the direct free-parameter formula. -/
theorem RawIntegerCertificate.integerKernel_iff_parameter {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (x : Fin n → ℤ) : M.mulVec x = 0 ↔ ∃ p, r.integerKernelParameterVector p = x := by
  constructor
  · intro hx
    exact ⟨r.integerKernelParameterCoordinates x, r.integerKernel_vector_coordinates M hv x hx⟩
  · rintro ⟨p, rfl⟩
    exact r.integerKernelParameterVector_sound M hv p

/-- An ordinary affine vector translates the accepted DIRECT particular solution by a complete
kernel parameter. -/
@[noinline, nospecialize]
def RawIntegerCertificate.integerAffineParameterVector {m n : ℕ} (r : RawIntegerCertificate m n)
    (t : Fin m → ℤ) (p : r.FreeIntegerCoordinate → ℤ) : Fin n → ℤ :=
  r.integerSolutionVector t + r.integerKernelParameterVector p

/-- The explicit affine inverse takes free coordinates of Vi times x minus the SAME direct
particular solution. -/
@[noinline, nospecialize]
def RawIntegerCertificate.integerAffineParameterCoordinates {m n : ℕ} (r : RawIntegerCertificate
  m n)
    (t : Fin m → ℤ) (x : Fin n → ℤ) : r.FreeIntegerCoordinate → ℤ :=
  r.integerKernelParameterCoordinates (x - r.integerSolutionVector t)

/-- Every direct affine parameter solves the ORIGINAL target equation. -/
theorem RawIntegerCertificate.integerAffineParameterVector_sound {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) (ht : r.checkTarget t = true) (p : r.FreeIntegerCoordinate → ℤ) :
    M.mulVec (r.integerAffineParameterVector t p) = t := by
  simp only [integerAffineParameterVector, Matrix.mulVec_add, r.integerSolutionVector_sound M hv
    t ht,
    r.integerKernelParameterVector_sound M hv p, add_zero]

/-- Every ORIGINAL target solution differs from the SAME direct particular vector by an ORIGINAL
kernel vector. -/
theorem RawIntegerCertificate.integerAffine_difference_kernel {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) (ht : r.checkTarget t = true) (x : Fin n → ℤ) (hx : M.mulVec x = t) :
    M.mulVec (x - r.integerSolutionVector t) = 0 := by
  simp only [Matrix.mulVec_sub, hx, r.integerSolutionVector_sound M hv t ht, sub_self]

/-- First affine inverse recovers EVERY supplied parameter exactly. -/
theorem RawIntegerCertificate.integerAffine_coordinates_vector {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) (p : r.FreeIntegerCoordinate → ℤ) :
    r.integerAffineParameterCoordinates t (r.integerAffineParameterVector t p) = p := by
  simp only [integerAffineParameterCoordinates, integerAffineParameterVector, add_sub_cancel_left,
    r.integerKernel_coordinates_vector M hv p]

/-- Second affine inverse recovers EVERY ORIGINAL target solution, not only a chosen or truncated
solution. -/
theorem RawIntegerCertificate.integerAffine_vector_coordinates {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) (ht : r.checkTarget t = true) (x : Fin n → ℤ) (hx : M.mulVec x = t) :
    r.integerAffineParameterVector t (r.integerAffineParameterCoordinates t x) = x := by
  change r.integerSolutionVector t +
    r.integerKernelParameterVector (r.integerKernelParameterCoordinates (x -
      r.integerSolutionVector t)) = x
  rw [r.integerKernel_vector_coordinates M hv _ (r.integerAffine_difference_kernel M hv t ht x hx)]
  abel

/-- Ordinary COMPUTABLE affine bijection to the ENTIRE ORIGINAL integer target fibre, with explicit
Vi inverse. -/
@[noinline, nospecialize]
def RawIntegerCertificate.integerAffineParameterEquiv {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) (ht : r.checkTarget t = true) :
    (r.FreeIntegerCoordinate → ℤ) ≃ {x : Fin n → ℤ // M.mulVec x = t} where
  toFun p := ⟨r.integerAffineParameterVector t p, r.integerAffineParameterVector_sound M hv t ht p⟩
  invFun x := r.integerAffineParameterCoordinates t x.val
  left_inv p := r.integerAffine_coordinates_vector M hv t p
  right_inv x := Subtype.ext (r.integerAffine_vector_coordinates M hv t ht x.val x.property)

/-- ALL ORIGINAL target solutions are precisely the explicit affine free-parameter vectors. -/
theorem RawIntegerCertificate.integerAffine_iff_parameter {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) (ht : r.checkTarget t = true) (x : Fin n → ℤ) :
    M.mulVec x = t ↔ ∃ p, r.integerAffineParameterVector t p = x := by
  constructor
  · intro hx
    exact ⟨r.integerAffineParameterCoordinates t x, r.integerAffine_vector_coordinates M hv t ht
      x hx⟩
  · rintro ⟨p, rfl⟩
    exact r.integerAffineParameterVector_sound M hv t ht p

/-- Failed checking after raw validity makes the ENTIRE original integer fibre empty, by accepted
reflection. -/
theorem RawIntegerCertificate.integerAffine_fibre_empty {m n : ℕ}
    (r : RawIntegerCertificate m n) (M : Matrix (Fin m) (Fin n) ℤ) (hv : r.check M = true)
    (t : Fin m → ℤ) (ht : r.checkTarget t = false) :
    IsEmpty {x : Fin n → ℤ // M.mulVec x = t} :=
  ⟨fun x ↦ ((r.checkTarget_infeasible_iff M hv t).mp ht) ⟨x.val, x.property⟩⟩

/-- With no rows, EVERY column is an actual free coordinate. -/
theorem RawIntegerCertificate.isFreeIntegerCoordinate_noRows {n : ℕ}
    (r : RawIntegerCertificate 0 n) (j : Fin n) : r.isFreeIntegerCoordinate j = true := by
  simp [isFreeIntegerCoordinate]

/-- With no columns, the actual free-coordinate carrier is empty, without arbitrary default
parameters. -/
instance RawIntegerCertificate.freeIntegerCoordinateNoColumns {m : ℕ}
    (r : RawIntegerCertificate m 0) : IsEmpty r.FreeIntegerCoordinate :=
  ⟨fun j ↦ Fin.elim0 j.val⟩

end TauCeti.IntegerFibre
