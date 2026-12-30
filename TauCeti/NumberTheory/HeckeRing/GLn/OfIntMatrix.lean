/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.GLn.Basic
public import TauCeti.NumberTheory.HeckeRing.GLn.Diagonal.Basic
-- `Matrix.map_mul_intCast`: the entrywise integer cast is multiplicative on matrices.
public import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Integral matrices as rational invertible matrices

An integral `n × n` matrix of nonzero determinant is invertible over `ℚ`. This file packages that
observation as a total map `HeckeRing.GLn.ofIntMatrix n : Matrix (Fin n) (Fin n) ℤ → GL (Fin n) ℚ`,
sending a matrix of nonzero determinant to its entrywise cast and a singular matrix to `1`. The
value at singular matrices is a convention: every statement about the cast carries a
nonzero-determinant hypothesis, and consumers restrict the map to a submonoid of nonsingular
integral matrices, where it is a monoid homomorphism.

This is the form in which monoids of integral matrices, such as the monoid `Σ₀(N)` of Hecke
operators on modular symbols, act on the cusps `ℙ¹(ℚ)` and on the divisors supported on them.
On nonsingular matrices the map is inverse to `HeckeRing.GLn.intMatrix n`, which reads the
integral matrix off an element of `HeckeRing.GLn.intEntries n`. The map
`FixedDetMatrices.toGL` does the same for matrices of one fixed nonzero determinant; a monoid
such as `Σ₀(N)` mixes determinants, which is why a single map defined on all integral matrices is
needed here.

## Main definitions

* `HeckeRing.GLn.ofIntMatrix n A`: the entrywise cast of `A` when `det A ≠ 0`, and `1` otherwise.

## Main results

* `HeckeRing.GLn.coe_ofIntMatrix`, `HeckeRing.GLn.ofIntMatrix_of_det_eq_zero`: the two cases of
  the definition.
* `HeckeRing.GLn.ofIntMatrix_mul`: the map is multiplicative on nonsingular matrices.
* `HeckeRing.GLn.ofIntMatrix_diagonal_natCast`, `HeckeRing.GLn.ofIntMatrix_natCast_smul_one`: the
  diagonal matrix of a tuple of naturals is sent to `HeckeRing.GLn.natDiagGL`, and the scalar
  matrix `d • 1` to the constant diagonal.
* `HeckeRing.GLn.exists_natCast_eq_det_of_coe_eq`: an integral representative of nonnegative
  determinant gives the determinant of `g` as a natural number.
* `HeckeRing.GLn.eq_natDiagGL_const_mul_ofIntMatrix`: a common factor `d` of an integral
  representative splits off as the constant diagonal.
* `HeckeRing.GLn.ofIntMatrix_coe_SL`: on `SL_n(ℤ)` it is `mapGL ℚ`.
* `HeckeRing.GLn.ofIntMatrix_coe_SL_mul`, `HeckeRing.GLn.ofIntMatrix_mul_coe_SL`,
  `HeckeRing.GLn.ofIntMatrix_eq_mapGL_mul_iff`: multiplication by `SL_n(ℤ)` on either side of a
  nonsingular matrix is multiplication by its image under `mapGL ℚ`, and an identity
  `ofIntMatrix n B = mapGL ℚ σ * ofIntMatrix n A` holds exactly when `B = σ A`.
* `HeckeRing.GLn.ofIntMatrix_mem_posDetInt_iff`: the image lies in Shimura's `Δ` exactly when
  `det A ≥ 0` (a singular `A` is sent to `1`).
* `HeckeRing.GLn.intMatrix_ofIntMatrix`, `HeckeRing.GLn.ofIntMatrix_intMatrix`: it is inverse to
  `HeckeRing.GLn.intMatrix n` on nonsingular matrices.
-/

public section

open Matrix Matrix.SpecialLinearGroup

namespace HeckeRing.GLn

variable (n : ℕ)

/-- **An integral matrix as an invertible rational matrix.** For `det A ≠ 0` this is the entrywise
cast of `A` to `ℚ`, which is invertible there; a singular `A` is sent to `1`. Only the
nonsingular case carries meaning; `HeckeRing.GLn.ofIntMatrix_mul` shows that the map is
multiplicative there. -/
noncomputable def ofIntMatrix (A : Matrix (Fin n) (Fin n) ℤ) : GL (Fin n) ℚ :=
  if h : A.det = 0 then 1
  else .mkOfDetNeZero (A.map (Int.cast : ℤ → ℚ)) (by rwa [← Int.cast_det, Int.cast_ne_zero])

variable {n}

/-- For `det A ≠ 0`, the matrix of `ofIntMatrix n A` is the entrywise cast of `A`. -/
@[simp]
theorem coe_ofIntMatrix {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) :
    (ofIntMatrix n A : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ) := by
  simp [ofIntMatrix, hA, GeneralLinearGroup.mkOfDetNeZero]

/-- A singular integral matrix is sent to `1`. -/
@[simp]
theorem ofIntMatrix_of_det_eq_zero {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det = 0) :
    ofIntMatrix n A = 1 := by
  simp [ofIntMatrix, hA]

/-- For `det A ≠ 0`, the determinant of `ofIntMatrix n A` is the determinant of `A`. -/
theorem det_ofIntMatrix {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) :
    (ofIntMatrix n A : Matrix (Fin n) (Fin n) ℚ).det = A.det := by
  rw [coe_ofIntMatrix hA, Int.cast_det]

/-- If an integral matrix `A` of nonnegative determinant represents `g`, then a single natural
number is the determinant of `A` over `ℤ` and of `g` over `ℚ`. -/
theorem exists_natCast_eq_det_of_coe_eq {g : GL (Fin n) ℚ} {A : Matrix (Fin n) (Fin n) ℤ}
    (hg : (g : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ)) (hA : 0 ≤ A.det) :
    ∃ m : ℕ, A.det = m ∧ (g : Matrix (Fin n) (Fin n) ℚ).det = m := by
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hA
  exact ⟨m, hm, by rw [hg, ← Int.cast_det, hm, Int.cast_natCast]⟩

/-- The identity matrix is sent to `1`. -/
@[simp]
theorem ofIntMatrix_one : ofIntMatrix n 1 = 1 := by
  ext : 1
  rw [coe_ofIntMatrix (by simp), Matrix.map_one _ Int.cast_zero Int.cast_one, Units.val_one]

/-- **Multiplicativity on nonsingular matrices.** -/
theorem ofIntMatrix_mul {A B : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    ofIntMatrix n (A * B) = ofIntMatrix n A * ofIntMatrix n B := by
  ext : 1
  rw [coe_ofIntMatrix (by simpa [det_mul] using mul_ne_zero hA hB), Units.val_mul,
    coe_ofIntMatrix hA, coe_ofIntMatrix hB, Matrix.map_mul_intCast]

/-- The integral diagonal matrix with entries `a i` is sent to `natDiagGL n a`. No positivity is
needed: when some `a i` vanishes, both sides are `1`. -/
@[simp]
theorem ofIntMatrix_diagonal_natCast (a : Fin n → ℕ) :
    ofIntMatrix n (diagonal fun i ↦ (a i : ℤ)) = natDiagGL n a := by
  by_cases ha : ∀ i, 0 < a i
  · ext : 1
    rw [coe_ofIntMatrix (by simp [Finset.prod_ne_zero_iff, fun i ↦ (ha i).ne']),
      natDiagGL_coe_eq_map_intCast n a ha]
  · obtain ⟨i, hi⟩ := not_forall.mp ha
    rw [natDiagGL_of_not_pos n ha, ofIntMatrix_of_det_eq_zero]
    simpa [Finset.prod_eq_zero_iff] using ⟨i, by omega⟩

/-- The scalar matrix `d • 1` is sent to the constant diagonal `natDiagGL n (fun _ ↦ d)`, for
every `d`. -/
theorem ofIntMatrix_natCast_smul_one (d : ℕ) :
    ofIntMatrix n ((d : ℤ) • 1) = natDiagGL n fun _ ↦ d := by
  rw [smul_one_eq_diagonal, ofIntMatrix_diagonal_natCast]

/-- **Splitting a common factor off an integral representative.** If `d • A₀` represents `g`, then
`g` is the constant diagonal `d` times the image of `A₀`. Neither `d ≠ 0` nor `det A₀ ≠ 0` is
assumed: both follow from the invertibility of `g`, except in rank zero, where the group is
trivial. -/
theorem eq_natDiagGL_const_mul_ofIntMatrix {g : GL (Fin n) ℚ} {A A₀ : Matrix (Fin n) (Fin n) ℤ}
    {d : ℕ} (hg : (g : Matrix (Fin n) (Fin n) ℚ) = A.map (Int.cast : ℤ → ℚ))
    (hA : A = (d : ℤ) • A₀) :
    g = natDiagGL n (fun _ ↦ d) * ofIntMatrix n A₀ := by
  have hdet : A.det ≠ 0 := by
    have h := GeneralLinearGroup.det_ne_zero g
    rwa [hg, ← Int.cast_det, Int.cast_ne_zero] at h
  have hmul : A = ((d : ℤ) • 1) * A₀ := by rw [hA, smul_mul_assoc, one_mul]
  have hdet' := hmul ▸ hdet
  rw [det_mul, mul_ne_zero_iff] at hdet'
  rw [← ofIntMatrix_natCast_smul_one, ← ofIntMatrix_mul hdet'.1 hdet'.2, ← hmul]
  exact Units.ext (hg.trans (coe_ofIntMatrix hdet).symm)

/-- `ofIntMatrix n` is injective on nonsingular matrices. -/
theorem ofIntMatrix_injOn :
    Set.InjOn (ofIntMatrix n) {A : Matrix (Fin n) (Fin n) ℤ | A.det ≠ 0} := fun A hA B hB h ↦
  Matrix.map_injective Int.cast_injective <| by
    simpa only [coe_ofIntMatrix hA, coe_ofIntMatrix hB] using congrArg Units.val h

/-- On `SL_n(ℤ)` the map is the inclusion `mapGL ℚ`. -/
@[simp]
theorem ofIntMatrix_coe_SL (σ : SpecialLinearGroup (Fin n) ℤ) :
    ofIntMatrix n (σ : Matrix (Fin n) (Fin n) ℤ) = mapGL ℚ σ := by
  ext : 1
  rw [coe_ofIntMatrix (by simp)]
  simp [mapGL_coe_matrix, algebraMap_int_eq]

/-- Left multiplication of a nonsingular matrix by `σ ∈ SL_n(ℤ)` is left multiplication by
`mapGL ℚ σ`. -/
theorem ofIntMatrix_coe_SL_mul (σ : SpecialLinearGroup (Fin n) ℤ)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) :
    ofIntMatrix n (σ * A) = mapGL ℚ σ * ofIntMatrix n A := by
  rw [ofIntMatrix_mul σ.det_ne_zero hA, ofIntMatrix_coe_SL]

/-- Right multiplication of a nonsingular matrix by `σ ∈ SL_n(ℤ)` is right multiplication by
`mapGL ℚ σ`. -/
theorem ofIntMatrix_mul_coe_SL (σ : SpecialLinearGroup (Fin n) ℤ)
    {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) :
    ofIntMatrix n (A * σ) = ofIntMatrix n A * mapGL ℚ σ := by
  rw [ofIntMatrix_mul hA σ.det_ne_zero, ofIntMatrix_coe_SL]

/-- On nonsingular matrices, `ofIntMatrix n` reads left multiplication by `SL_n(ℤ)` faithfully:
`ofIntMatrix n B = mapGL ℚ σ * ofIntMatrix n A` exactly when `B = σ A`. -/
theorem ofIntMatrix_eq_mapGL_mul_iff (σ : SpecialLinearGroup (Fin n) ℤ)
    {A B : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    ofIntMatrix n B = mapGL ℚ σ * ofIntMatrix n A ↔ B = σ * A := by
  rw [← ofIntMatrix_coe_SL_mul σ hA]
  exact ofIntMatrix_injOn.eq_iff hB (by simpa [det_mul] using hA)

/-- Every value of `ofIntMatrix n` has integer entries, including the value `1` at singular
matrices. -/
theorem ofIntMatrix_mem_intEntries (A : Matrix (Fin n) (Fin n) ℤ) :
    ofIntMatrix n A ∈ intEntries n := by
  by_cases hA : A.det = 0
  · rw [ofIntMatrix_of_det_eq_zero hA]
    exact (intEntries n).one_mem
  · exact (mem_intEntries n).mpr ((hasIntEntries_iff n).mpr ⟨A, coe_ofIntMatrix hA⟩)

/-- `ofIntMatrix n A` lies in Shimura's `Δ = posDetInt n` exactly when `det A ≥ 0`: for
`det A > 0` it is the cast of `A`, and a singular `A` is sent to `1`. -/
theorem ofIntMatrix_mem_posDetInt_iff {A : Matrix (Fin n) (Fin n) ℤ} :
    ofIntMatrix n A ∈ posDetInt n ↔ 0 ≤ A.det := by
  rcases eq_or_ne A.det 0 with hA | hA
  · simp [hA]
  · rw [mem_posDetInt_iff, det_ofIntMatrix hA, Int.cast_pos, hA.symm.le_iff_lt]
    exact and_iff_right ((mem_intEntries n).mp (ofIntMatrix_mem_intEntries A))

/-- **`intMatrix` undoes `ofIntMatrix` on nonsingular matrices.** -/
theorem intMatrix_ofIntMatrix {A : Matrix (Fin n) (Fin n) ℤ} (hA : A.det ≠ 0) :
    intMatrix n ⟨ofIntMatrix n A, ofIntMatrix_mem_intEntries A⟩ = A :=
  (intMatrix_eq_iff n).mpr (coe_ofIntMatrix hA)

/-- **`ofIntMatrix` undoes `intMatrix`.** -/
@[simp]
theorem ofIntMatrix_intMatrix (g : intEntries n) : ofIntMatrix n (intMatrix n g) = g := by
  -- the determinant of `intMatrix n g` casts to that of the invertible matrix `g`
  have hdet := (GeneralLinearGroup.det (g : GL (Fin n) ℚ)).ne_zero
  rw [GeneralLinearGroup.val_det_apply, ← map_intMatrix, ← Int.cast_det, Int.cast_ne_zero] at hdet
  ext : 1
  rw [coe_ofIntMatrix hdet, map_intMatrix]

end HeckeRing.GLn
