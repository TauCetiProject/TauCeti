/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.LinearAlgebra.Matrix.Charpoly.Sylvester
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.LinearAlgebra.Matrix.Charpoly.Block
import TauCeti.LinearAlgebra.Matrix.Kronecker.MulLeftMulRight
public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Basic
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# The Sylvester determinant and a normalized solution

The matrix of the Sylvester operator gives its determinant and an adjugate formula for
the solution with identity right-hand side. The solution is invariant under simultaneous
change of basis up to conjugation, including at a singular operator.
`blockTriangular_sylvesterSol` shows that the solution preserves block triangularity. For an
injective ranking and disjoint diagonals, `sylvesterSol_diag_of_blockTriangular` computes the
diagonal entries as `(Y i i - X i i)⁻¹`.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4.
-/

public section
namespace Matrix

open scoped Kronecker

section CommRing
variable {R n : Type*} [CommRing R] [DecidableEq n]

/-- The matrix of `A ↦ Y * A - A * X` on `n × n` matrices, indexed by `n × n`. -/
def sylvesterOpMatrix (Y X : Matrix n n R) : Matrix (n × n) (n × n) R :=
  Y ⊗ₖ 1 - 1 ⊗ₖ Xᵀ

/-- The Sylvester operator matrix is a difference of Kronecker products. -/
theorem sylvesterOpMatrix_def (Y X : Matrix n n R) :
    sylvesterOpMatrix Y X = Y ⊗ₖ 1 - 1 ⊗ₖ Xᵀ := (rfl)

variable [Fintype n]

/-- `sylvesterOpMatrix Y X` acts on the vectorized transpose `vec Aᵀ` as the Sylvester operator
`A ↦ Y * A - A * X`. -/
theorem sylvesterOpMatrix_mulVec (Y X A : Matrix n n R) :
    sylvesterOpMatrix Y X *ᵥ vec Aᵀ = vec (Y * A - A * X)ᵀ := by
  rw [sylvesterOpMatrix, sub_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec]
  simp [transpose_mul]

/-- The determinant of the Sylvester operator `A ↦ Y * A - A * X`. -/
def sylvesterDet (Y X : Matrix n n R) : R := (sylvesterOpMatrix Y X).det

/-- The Sylvester determinant is the determinant of `sylvesterOpMatrix`. -/
theorem sylvesterDet_def (Y X : Matrix n n R) :
    sylvesterDet Y X = (sylvesterOpMatrix Y X).det := (rfl)

/-- The adjugate solution to `Y * Λ - Λ * X = sylvesterDet Y X • 1`. -/
def sylvesterAdj (Y X : Matrix n n R) : Matrix n n R :=
  of (Function.curry (cramer (sylvesterOpMatrix Y X) (Function.uncurry (1 : Matrix n n R))))

/-- The Sylvester adjugate solution is the matrix obtained by applying Cramer's rule to the
vectorized identity, before dividing by the determinant. -/
theorem sylvesterAdj_def (Y X : Matrix n n R) :
    sylvesterAdj Y X =
      of (Function.curry (cramer (sylvesterOpMatrix Y X) (Function.uncurry (1 : Matrix n n R)))) :=
  (rfl)

end CommRing

end Matrix

namespace RingHom

open Matrix

variable {R S n : Type*} [CommRing R] [CommRing S] [DecidableEq n]

/-- Mapping entries by a ring homomorphism commutes with forming `sylvesterOpMatrix`. -/
@[simp] theorem map_sylvesterOpMatrix (f : R →+* S) (Y X : Matrix n n R) :
    (sylvesterOpMatrix Y X).map f = sylvesterOpMatrix (Y.map f) (X.map f) := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [sylvesterOpMatrix_def, Matrix.one_apply, apply_ite f]

variable [Fintype n]

/-- Ring homomorphisms commute with `sylvesterDet`. -/
@[simp] theorem map_sylvesterDet (f : R →+* S) (Y X : Matrix n n R) :
    f (sylvesterDet Y X) = sylvesterDet (Y.map f) (X.map f) := by
  simp only [sylvesterDet_def, map_det, mapMatrix_apply, map_sylvesterOpMatrix]

/-- Ring homomorphisms commute with `sylvesterAdj`. -/
@[simp] theorem map_sylvesterAdj (f : R →+* S) (Y X : Matrix n n R) :
    (sylvesterAdj Y X).map f = sylvesterAdj (Y.map f) (X.map f) := by
  ext i j
  simp only [sylvesterAdj_def, Matrix.map_apply, of_apply, Function.curry_apply, cramer_apply,
    map_det, mapMatrix_apply, map_updateCol, map_sylvesterOpMatrix]
  congr 2; ext ⟨a, b⟩; simp [Function.uncurry, Matrix.one_apply, apply_ite f]

end RingHom

namespace Matrix

open scoped Kronecker

section CommRing
variable {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]

/-- `Y * sylvesterAdj Y X - sylvesterAdj Y X * X = sylvesterDet Y X • 1`. -/
theorem mul_sylvesterAdj_sub_sylvesterAdj_mul (Y X : Matrix n n R) :
    Y * sylvesterAdj Y X - sylvesterAdj Y X * X = sylvesterDet Y X • 1 := by
  apply transpose_injective; rw [← vec_inj, ← sylvesterOpMatrix_mulVec]
  rw [transpose_smul, vec_smul]
  simpa only [vec_eq_uncurry, transpose_apply, sylvesterAdj, of_apply,
    Function.uncurry_curry, sylvesterDet] using
    mulVec_cramer (sylvesterOpMatrix Y X) (Function.uncurry (1 : Matrix n n R))

/-- The Kronecker determinant is the determinant of the Sylvester operator. -/
theorem sylvesterDet_eq_linearMap_det_sylvesterMap (Y X : Matrix n n R) :
    sylvesterDet Y X = LinearMap.det (sylvesterMap Y X) := by
  rw [sylvesterMap_eq_mulLeft_sub_mulRight]
  have hY := toMatrix_stdBasis_mulLeft_comp_mulRight Y 1
  have hX := toMatrix_stdBasis_mulLeft_comp_mulRight 1 X
  simp only [LinearMap.mulLeft_one, LinearMap.mulRight_one,
    LinearMap.id_comp, LinearMap.comp_id, transpose_one] at hY hX
  rw [← LinearMap.det_toMatrix (stdBasis R n n), map_sub, hY, hX, sylvesterDet_def,
    sylvesterOpMatrix_def]

/-- Independent conjugations of the two arguments preserve the Sylvester determinant. -/
theorem sylvesterDet_units_conj (P Q : (Matrix n n R)ˣ) (Y X : Matrix n n R) :
    sylvesterDet ((P : Matrix n n R) * Y * (↑P⁻¹ : Matrix n n R))
      ((Q : Matrix n n R) * X * (↑Q⁻¹ : Matrix n n R)) = sylvesterDet Y X := by
  let L := (P.mulLeftLinearEquiv R (Matrix n n R)).trans (Q⁻¹.mulRightLinearEquiv R)
  rw [sylvesterDet_eq_linearMap_det_sylvesterMap, sylvesterDet_eq_linearMap_det_sylvesterMap,
    sylvesterMap_eq_mulLeft_sub_mulRight,
    sylvesterMap_eq_mulLeft_sub_mulRight, ← LinearMap.det_conj
    (LinearMap.mulLeft R Y - LinearMap.mulRight R X) L]
  congr 1
  ext A i j
  obtain ⟨B, rfl⟩ := L.surjective A
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  simp [L, mul_sub, sub_mul, mul_assoc]

/-- The Sylvester determinant is a unit exactly when the Sylvester operator is invertible. -/
theorem isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight (Y X : Matrix n n R) :
    IsUnit (sylvesterDet Y X) ↔ IsUnit (LinearMap.mulLeft R Y - LinearMap.mulRight R X) := by
  rw [sylvesterDet_eq_linearMap_det_sylvesterMap, sylvesterMap_eq_mulLeft_sub_mulRight,
    LinearMap.isUnit_iff_isUnit_det]

/-- Coprime characteristic polynomials make the Sylvester determinant a unit. -/
theorem isUnit_sylvesterDet_of_isCoprime {X Y : Matrix n n R}
    (h : IsCoprime X.charpoly Y.charpoly) : IsUnit (sylvesterDet Y X) :=
  (isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight Y X).2
    (isUnit_mulLeft_sub_mulRight_of_isCoprime h)

/-- The Sylvester determinant of block triangular matrices for injective rankings is a unit if
every difference between their diagonal entries is a unit. -/
theorem isUnit_sylvesterDet_of_blockTriangular {α β : Type*} [LinearOrder α] [LinearOrder β]
    {r : n → α} {r' : n → β} {X Y : Matrix n n R}
    (hr : Function.Injective r) (hr' : Function.Injective r')
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r')
    (hunit : ∀ i j, IsUnit (X i i - Y j j)) : IsUnit (sylvesterDet Y X) :=
  isUnit_sylvesterDet_of_isCoprime (hX.isCoprime_charpoly_of_isUnit_sub_diag hr hY hr' hunit)

/-- Swapping the two arguments of `sylvesterDet` multiplies the determinant by
`(-1) ^ Fintype.card (n × n)`. -/
theorem sylvesterDet_eq_neg_one_pow_mul (X Y : Matrix n n R) :
    sylvesterDet X Y = (-1) ^ Fintype.card (n × n) * sylvesterDet Y X := by
  have hmat : sylvesterOpMatrix X Y =
      -((sylvesterOpMatrix Y X)ᵀ.submatrix (Equiv.prodComm n n) (Equiv.prodComm n n)) := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [sylvesterOpMatrix, Matrix.one_apply, eq_comm]
  rw [sylvesterDet, hmat, det_neg, det_submatrix_equiv_self (Equiv.prodComm n n), det_transpose,
    sylvesterDet]

/-- The Sylvester determinant of a diagonal pair is the product of all cross differences
of diagonal entries. -/
@[simp]
theorem sylvesterDet_diagonal (b a : n → R) :
    sylvesterDet (diagonal b) (diagonal a) = ∏ p : n × n, (b p.1 - a p.2) := by
  have hmat : sylvesterOpMatrix (diagonal b) (diagonal a) =
      diagonal fun p : n × n ↦ b p.1 - a p.2 := by
    simp [sylvesterOpMatrix, diagonal_transpose, ← diagonal_one, diagonal_kronecker_diagonal,
      ← diagonal_sub]
  rw [sylvesterDet, hmat, det_diagonal]

/-- The diagonal Sylvester determinant is nonzero exactly for disjoint spectra. -/
theorem sylvesterDet_diagonal_ne_zero_iff [IsDomain R] {a b : n → R} :
    sylvesterDet (diagonal b) (diagonal a) ≠ 0 ↔ ∀ i j, a i ≠ b j := by
  rw [sylvesterDet_diagonal, Finset.prod_ne_zero_iff]
  exact ⟨fun h i j ↦ (sub_ne_zero.mp (h (j, i) (Finset.mem_univ _))).symm,
    fun h p _ ↦ sub_ne_zero.mpr (h p.2 p.1).symm⟩

end CommRing

section Field
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The Sylvester determinant detects bijectivity of the Sylvester operator. -/
theorem sylvesterDet_ne_zero_iff_bijective_sylvesterMap (Y X : Matrix n n K) :
    sylvesterDet Y X ≠ 0 ↔ Function.Bijective (sylvesterMap Y X) := by
  rw [sylvesterMap_eq_mulLeft_sub_mulRight]
  rw [← isUnit_iff_ne_zero, isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight,
    Module.End.isUnit_iff]

/-- The rational candidate `Λ = (sylvesterDet Y X)⁻¹ • sylvesterAdj Y X` for `Y * Λ - Λ * X = 1`.
When `sylvesterDet Y X ≠ 0`, it solves `Y * Λ - Λ * X = 1` (`sylvesterSol_spec`),
uniquely by `eq_sylvesterSol_of_mul_sub_mul_eq`. When
`sylvesterDet Y X = 0`, the totalized formula evaluates to `0`. -/
noncomputable def sylvesterSol (Y X : Matrix n n K) : Matrix n n K :=
  (sylvesterDet Y X)⁻¹ • sylvesterAdj Y X

/-- Unfolding lemma for `sylvesterSol`. -/
theorem sylvesterSol_def (Y X : Matrix n n K) :
    sylvesterSol Y X = (sylvesterDet Y X)⁻¹ • sylvesterAdj Y X := by rfl

/-- At a singular Sylvester operator the totalized solution is zero. -/
theorem sylvesterSol_eq_zero_of_sylvesterDet_eq_zero {Y X : Matrix n n K}
    (h : sylvesterDet Y X = 0) :
    sylvesterSol Y X = 0 := by
  simp [sylvesterSol_def, h]

/-- When `sylvesterDet Y X ≠ 0`, `sylvesterSol Y X` solves `Y * Λ - Λ * X = 1`. -/
theorem sylvesterSol_spec {Y X : Matrix n n K} (h : sylvesterDet Y X ≠ 0) :
    Y * sylvesterSol Y X - sylvesterSol Y X * X = 1 := by
  simp only [sylvesterSol, mul_smul_comm, smul_mul_assoc, ← smul_sub,
    mul_sylvesterAdj_sub_sylvesterAdj_mul, smul_smul, inv_mul_cancel₀ h, one_smul]

/-- Uniqueness of the solution to `Y * Λ - Λ * X = 1` when `sylvesterDet Y X ≠ 0`. -/
theorem eq_sylvesterSol_of_mul_sub_mul_eq {Y X Λ : Matrix n n K} (h : sylvesterDet Y X ≠ 0)
    (hΛ : Y * Λ - Λ * X = 1) : Λ = sylvesterSol Y X :=
  ((sylvesterDet_ne_zero_iff_bijective_sylvesterMap Y X).mp h).1 (by simp [hΛ, sylvesterSol_spec h])

/-- Formula for `(sylvesterSol Y X)⁻¹` in terms of `sylvesterDet Y X` and `sylvesterAdj Y X`. -/
theorem inv_sylvesterSol (Y X : Matrix n n K) :
    (sylvesterSol Y X)⁻¹ = (sylvesterDet Y X * (sylvesterAdj Y X).det⁻¹) •
      (sylvesterAdj Y X).adjugate := by
  rw [sylvesterSol, nonsing_inv_smul, inv_inv, Matrix.inv_def, Ring.inverse_eq_inv, smul_smul]

/-- The normalized solution commutes with simultaneous conjugation. -/
theorem sylvesterSol_units_conj (G : (Matrix n n K)ˣ) (Y X : Matrix n n K) :
    sylvesterSol ((G : Matrix n n K) * Y * (↑G⁻¹ : Matrix n n K))
      ((G : Matrix n n K) * X * (↑G⁻¹ : Matrix n n K)) =
      (G : Matrix n n K) * sylvesterSol Y X * (↑G⁻¹ : Matrix n n K) := by
  by_cases h : sylvesterDet Y X = 0
  · rw [sylvesterSol_eq_zero_of_sylvesterDet_eq_zero ((sylvesterDet_units_conj G G Y X).trans h),
      sylvesterSol_eq_zero_of_sylvesterDet_eq_zero h, mul_zero, zero_mul]
  refine (eq_sylvesterSol_of_mul_sub_mul_eq (by rwa [sylvesterDet_units_conj]) ?_).symm
  calc ((G : Matrix n n K) * Y * (↑G⁻¹ : Matrix n n K)) *
        ((G : Matrix n n K) * sylvesterSol Y X * (↑G⁻¹ : Matrix n n K)) -
      ((G : Matrix n n K) * sylvesterSol Y X * (↑G⁻¹ : Matrix n n K)) *
        ((G : Matrix n n K) * X * (↑G⁻¹ : Matrix n n K))
      = (G : Matrix n n K) * (Y * sylvesterSol Y X - sylvesterSol Y X * X) *
          (↑G⁻¹ : Matrix n n K) := by simp [mul_sub, sub_mul, mul_assoc]
    _ = 1 := by rw [sylvesterSol_spec h]; simp

section Blocks
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- If the Sylvester determinant of two block-diagonal matrices is nonzero, the Sylvester
determinants of both diagonal block pairs are nonzero. -/
theorem sylvesterDet_ne_zero_of_fromBlocks {X₁ Y₁ : Matrix n n K} {X₂ Y₂ : Matrix m m K}
    (h : sylvesterDet (fromBlocks Y₁ 0 0 Y₂) (fromBlocks X₁ 0 0 X₂) ≠ 0) :
    sylvesterDet Y₁ X₁ ≠ 0 ∧ sylvesterDet Y₂ X₂ ≠ 0 := by
  have hker := (LinearMap.isUnit_iff_ker_eq_bot _).1
    ((isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight _ _).1 (isUnit_iff_ne_zero.2 h))
  have hzero := LinearMap.ker_eq_bot'.1 hker
  simp only [LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] at hzero
  simp only [← isUnit_iff_ne_zero, isUnit_sylvesterDet_iff_isUnit_mulLeft_sub_mulRight,
    LinearMap.isUnit_iff_ker_eq_bot, LinearMap.ker_eq_bot', LinearMap.sub_apply,
    LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
  have restrictBlocks (A : Matrix n n K) (B : Matrix m m K)
      (hA : Y₁ * A - A * X₁ = 0) (hB : Y₂ * B - B * X₂ = 0) : A = 0 ∧ B = 0 := by
    have hblock := hzero (fromBlocks A 0 0 B) (by
      simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      rw [sub_eq_zero, sub_eq_zero.1 hA, sub_eq_zero.1 hB])
    have he := fromBlocks_inj.1 (hblock.trans fromBlocks_zero.symm)
    exact ⟨he.1, he.2.2.2⟩
  exact ⟨fun A hA ↦ (restrictBlocks A 0 hA (by simp)).1,
    fun B hB ↦ (restrictBlocks 0 B (by simp) hB).2⟩

/-- The Sylvester solution is block diagonal with the two individual solutions when the
combined Sylvester determinant is nonzero. -/
theorem sylvesterSol_fromBlocks {X₁ Y₁ : Matrix n n K} {X₂ Y₂ : Matrix m m K}
    (h : sylvesterDet (fromBlocks Y₁ 0 0 Y₂) (fromBlocks X₁ 0 0 X₂) ≠ 0) :
    sylvesterSol (fromBlocks Y₁ 0 0 Y₂) (fromBlocks X₁ 0 0 X₂) =
      fromBlocks (sylvesterSol Y₁ X₁) 0 0 (sylvesterSol Y₂ X₂) := by
  obtain ⟨h₁, h₂⟩ := sylvesterDet_ne_zero_of_fromBlocks h
  refine (eq_sylvesterSol_of_mul_sub_mul_eq h ?_).symm
  rw [← fromBlocks_one, ← sylvesterSol_spec h₁, ← sylvesterSol_spec h₂, fromBlocks_multiply,
    fromBlocks_multiply]; ext (i | i) (j | j) <;> simp

end Blocks

section Diagonal

/-- For a diagonal pair with disjoint spectra, the Sylvester solution has diagonal entries
given by the reciprocals of the differences at matching indices. -/
theorem sylvesterSol_diagonal {b a : n → K} (h : ∀ i j, a i ≠ b j) :
    sylvesterSol (diagonal b) (diagonal a) = diagonal fun i ↦ (b i - a i)⁻¹ := by
  have hdet := sylvesterDet_diagonal_ne_zero_iff.mpr h
  refine (eq_sylvesterSol_of_mul_sub_mul_eq hdet ?_).symm
  have hne (i : n) := sub_ne_zero.2 (h i i).symm
  simp only [diagonal_mul_diagonal, diagonal_sub, diagonal_eq_one]
  funext i
  rw [mul_comm _ (a i), ← sub_mul, mul_inv_cancel₀ (hne i), Pi.one_apply]

end Diagonal
section BlockTriangular

variable {α : Type*} [LinearOrder α] {r : n → α} {X Y : Matrix n n K}

/-- For an injective ranking, two block triangular matrices with disjoint diagonals
have nonzero Sylvester determinant. -/
theorem sylvesterDet_ne_zero_of_blockTriangular (hr : Function.Injective r)
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) (hdisj : ∀ i j, X i i ≠ Y j j) :
    sylvesterDet Y X ≠ 0 :=
  (isUnit_sylvesterDet_of_blockTriangular hr hr hX hY
    (fun i j ↦ isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hdisj i j)))).ne_zero

/-- The normalized Sylvester solution belongs to any subalgebra containing both inputs. -/
theorem sylvesterSol_mem {B : Subalgebra K (Matrix n n K)} (hX : X ∈ B) (hY : Y ∈ B) :
    sylvesterSol Y X ∈ B := by
  by_cases hdet : sylvesterDet Y X = 0
  · rw [sylvesterSol_eq_zero_of_sylvesterDet_eq_zero hdet]
    exact B.zero_mem
  let U := B.toSubmodule
  have hmaps : ∀ M ∈ U, sylvesterMap Y X M ∈ U := fun M hM ↦ by
    have hM' : M ∈ B := (Subalgebra.mem_toSubmodule B).mp hM
    apply (Subalgebra.mem_toSubmodule B).mpr
    rw [sylvesterMap_apply]
    exact sub_mem (mul_mem hY hM') (mul_mem hM' hX)
  have hinj : Function.Injective ((sylvesterMap Y X).restrict hmaps) := fun a b hab ↦ Subtype.ext <|
    ((sylvesterDet_ne_zero_iff_bijective_sylvesterMap Y X).mp hdet).1 (congrArg Subtype.val hab)
  obtain ⟨⟨M, hM⟩, hMf⟩ := LinearMap.injective_iff_surjective.mp hinj
    ⟨1, (Subalgebra.mem_toSubmodule B).mpr B.one_mem⟩
  have hsol := eq_sylvesterSol_of_mul_sub_mul_eq hdet
    (by simpa [sylvesterMap_apply] using congrArg Subtype.val hMf)
  exact hsol ▸ (Subalgebra.mem_toSubmodule B).mp hM

/-- The normalized Sylvester solution of two block triangular matrices is block triangular. -/
theorem blockTriangular_sylvesterSol (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) :
    (sylvesterSol Y X).BlockTriangular r :=
  mem_blockTriangularSubalgebra.mp <| sylvesterSol_mem (B := blockTriangularSubalgebra K K r)
    (mem_blockTriangularSubalgebra.mpr hX) (mem_blockTriangularSubalgebra.mpr hY)

/-- For an injective ranking `r`, the diagonal entries of the Sylvester solution of two
`BlockTriangular r` matrices with disjoint diagonals are `(Y i i - X i i)⁻¹`. -/
theorem sylvesterSol_diag_of_blockTriangular (hr : Function.Injective r)
    (hX : X.BlockTriangular r) (hY : Y.BlockTriangular r) (hdisj : ∀ i j, X i i ≠ Y j j) (i : n) :
    sylvesterSol Y X i i = (Y i i - X i i)⁻¹ := by
  have hdet := sylvesterDet_ne_zero_of_blockTriangular hr hX hY hdisj
  have hΛ := blockTriangular_sylvesterSol hX hY
  have heq := congrFun (congrFun (sylvesterSol_spec hdet) i) i
  have h1 : (Y * sylvesterSol Y X) i i = Y i i * sylvesterSol Y X i i :=
    congrFun (BlockTriangular.diag_mul hr hY hΛ) i
  have h2 : (sylvesterSol Y X * X) i i = sylvesterSol Y X i i * X i i :=
    congrFun (BlockTriangular.diag_mul hr hΛ hX) i
  rw [Matrix.sub_apply, h1, h2, one_apply_eq] at heq
  exact eq_inv_of_mul_eq_one_right (by linear_combination heq)

end BlockTriangular

end Field
end Matrix
