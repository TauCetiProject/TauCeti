/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.SelfAdjoint
public import TauCeti.LinearAlgebra.Matrix.Hermitian.Congruence
public import TauCeti.LinearAlgebra.Matrix.LU
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.Analysis.Matrix.LDL
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Matrix.Triangular

/-!
# Triangular decomposition and generalized powers on the cone of positive definite matrices

Let `𝕜` be `ℝ` or `ℂ`. Every positive definite `m × m` matrix `X` over `𝕜` is `T * Tᴴ` for
exactly one lower triangular matrix `T` with positive diagonal. A lower triangular matrix with
real diagonal is coded here by the self-adjoint matrix `A` with the same entries on and below the
diagonal: `lowerPart A` is the triangular matrix and `lowerGram A` its Gram matrix `T * Tᴴ`. The
code lets a measure on self-adjoint matrices serve as a measure on triangular ones.

With `Δ₀ = 1` and `Δₖ X` the leading principal minor of order `k`, the generalized power with the
vector `s` of complex exponents is `∏ⱼ (Δⱼ X / Δⱼ₋₁ X) ^ sⱼ`, taken through real logarithms. It is
multiplicative under congruence by lower triangular matrices. For constant exponents `a` it is the
power `(det X) ^ a`.

The definitions make sense for every self-adjoint matrix. Where a leading minor is not positive,
the value of `vectorPower` is the one given by `Real.log x = Real.log |x|` and `Real.log 0 = 0`.

## Main definitions

* `TauCeti.SelfAdjointMatrix.lowerPart`, `TauCeti.SelfAdjointMatrix.lowerChart`,
  `TauCeti.SelfAdjointMatrix.lowerGram`: the triangular matrix coded by a self-adjoint matrix, the
  codes with positive diagonal, and the Gram matrix `T * Tᴴ`.
* `TauCeti.SelfAdjointMatrix.leadingMinor`: the real leading principal minors.
* `TauCeti.SelfAdjointMatrix.vectorPower`: the generalized power.

## Main results

* `TauCeti.SelfAdjointMatrix.existsUnique_lowerGram`: the triangular decomposition.
* `TauCeti.SelfAdjointMatrix.leadingMinor_selfAdjointConjugate`: the leading minors of
  `T * Y * Tᴴ` for lower triangular `T`.
* `TauCeti.SelfAdjointMatrix.vectorPower_selfAdjointConjugate`,
  `TauCeti.SelfAdjointMatrix.vectorPower_lowerGram`,
  `TauCeti.SelfAdjointMatrix.vectorPower_selfAdjointConjugate_lowerPart`: generalized powers of
  `T * Y * Tᴴ` and of `T * Tᴴ`, and their multiplicativity.
* `TauCeti.SelfAdjointMatrix.vectorPower_const`: constant exponents give a power of the determinant.

## References

* J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Oxford University Press, 1994,
  Proposition VI.3.10, p. 114.
* R. J. Muirhead, *Aspects of Multivariate Statistical Theory*, Wiley, 1982, Theorem A9.7, p. 592.
* A. Terras, *Harmonic Analysis on Symmetric Spaces—Higher Rank Spaces, Positive Definite Matrix
  Space and Generalizations*, 2nd ed., Springer, 2016, Proposition 1.2.1, p. 45.
* The decomposition follows `existsUnique_lowerTriangular` in `SFMAT/Cone/Geometry.lean` of
  B. Braams, `lean-SFMAT` (<https://github.com/bjbraams/lean-SFMAT>), which treats `𝕜 = ℝ`.
-/

public section

noncomputable section

open Matrix
open scoped ComplexOrder

namespace TauCeti.SelfAdjointMatrix

variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}

/-! ### Triangular matrices coded by self-adjoint matrices -/

/-- The lower triangular matrix with the entries of the self-adjoint matrix `A` on and below the
diagonal. -/
def lowerPart (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.of fun i j ↦ if j ≤ i then (A : Matrix (Fin m) (Fin m) 𝕜) i j else 0

/-- The entries of `lowerPart A`. -/
@[simp]
theorem lowerPart_apply (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) (i j : Fin m) :
    lowerPart A i j = if j ≤ i then (A : Matrix (Fin m) (Fin m) 𝕜) i j else 0 :=
  (rfl)

/-- `lowerPart A` is lower triangular. -/
theorem isLowerTriangular_lowerPart (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (lowerPart A).IsLowerTriangular :=
  isLowerTriangular_iff.2 fun i j hij ↦ by rw [lowerPart_apply, ite_eq_right hij.not_ge]

/-- The diagonal of the triangular matrix coded by `A` is that of `A`, which is real. -/
theorem lowerPart_apply_self (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))
    (i : Fin m) :
    lowerPart A i i = (RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) : 𝕜) := by
  rw [lowerPart_apply, ite_eq_left le_rfl, (selfAdjoint.isHermitian_coe A).coe_re_apply_self]

/-- A nonzero diagonal of `A` gives a nonzero diagonal of `lowerPart A`. -/
private theorem lowerPart_apply_self_ne_zero
    {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hA : ∀ i, RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) ≠ 0) (i : Fin m) :
    lowerPart A i i ≠ 0 := by
  rw [lowerPart_apply_self]
  exact RCLike.ofReal_ne_zero.2 (hA i)

/-- A self-adjoint matrix is determined by its entries on and below the diagonal. -/
theorem lowerPart_injective : Function.Injective (lowerPart (𝕜 := 𝕜) (m := m)) := by
  intro A B h
  have hle (i j : Fin m) (hij : j ≤ i) :
      (A : Matrix (Fin m) (Fin m) 𝕜) i j = (B : Matrix (Fin m) (Fin m) 𝕜) i j := by
    simpa only [lowerPart_apply, ite_eq_left hij] using congrFun₂ h i j
  ext i j
  rcases le_total j i with hij | hij
  · exact hle i j hij
  · rw [← selfAdjoint.conj_coe_apply A, ← selfAdjoint.conj_coe_apply B, hle j i hij]

/-- The triangular matrix coded by a sum is the sum of the triangular matrices. -/
@[simp]
theorem lowerPart_add (A B : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    lowerPart (A + B) = lowerPart A + lowerPart B := by
  ext i j
  rw [Matrix.add_apply]
  simp only [lowerPart_apply, Submodule.coe_add, Matrix.add_apply]
  split_ifs <;> simp

/-- The triangular matrix coded by a real multiple is the multiple of the triangular matrix. -/
@[simp]
theorem lowerPart_smul (c : ℝ) (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    lowerPart (c • A) = c • lowerPart A := by
  ext i j
  rw [Matrix.smul_apply]
  simp only [lowerPart_apply, Submodule.coe_smul, Matrix.smul_apply]
  split_ifs <;> simp

/-- The matrices of the form `lowerPart A` are the lower triangular ones with real diagonal. -/
theorem mem_range_lowerPart_iff {T : Matrix (Fin m) (Fin m) 𝕜} :
    T ∈ Set.range lowerPart ↔ T.IsLowerTriangular ∧ ∀ i, IsSelfAdjoint (T i i) := by
  constructor
  · rintro ⟨A, rfl⟩
    refine ⟨isLowerTriangular_lowerPart A, fun i ↦ ?_⟩
    rw [lowerPart_apply_self]
    exact RCLike.conj_ofReal _
  · rintro ⟨hT, hd⟩
    have hA : (Matrix.of fun i j ↦ if j ≤ i then T i j else star (T j i)).IsHermitian := by
      refine IsHermitian.ext fun i j ↦ ?_
      simp only [of_apply]
      rcases lt_trichotomy i j with hij | rfl | hij
      · rw [ite_eq_left hij.le, ite_eq_right hij.not_ge]
      · rw [ite_eq_left le_rfl, (hd i).star_eq]
      · rw [ite_eq_right hij.not_ge, ite_eq_left hij.le, star_star]
    refine ⟨⟨_, isHermitian_iff_isSelfAdjoint.1 hA⟩, ?_⟩
    ext i j
    rw [lowerPart_apply]
    split_ifs with hij
    · simp only [of_apply, ite_eq_left hij]
    · exact (isLowerTriangular_iff.1 hT _ _ (not_le.1 hij)).symm

variable (𝕜 m) in
/-- The codes of the lower triangular matrices with positive diagonal. -/
def lowerChart : Set (selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :=
  {A | ∀ i, 0 < RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i)}

/-- Membership in the chart: the diagonal entries are positive. -/
@[simp]
theorem mem_lowerChart {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} :
    A ∈ lowerChart 𝕜 m ↔ ∀ i, 0 < RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) :=
  Iff.rfl

variable (𝕜 m) in
/-- The codes with positive diagonal form an open set. -/
theorem isOpen_lowerChart : IsOpen (lowerChart 𝕜 m) := by
  have h : lowerChart 𝕜 m = ⋂ i, {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) |
      0 < RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i)} := by
    ext A
    simp
  rw [h]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_lt continuous_const (RCLike.continuous_re.comp (continuous_subtypeVal.matrix_elem i i))

/-- `A` is in the chart exactly when the triangular matrix it codes has positive diagonal. -/
theorem mem_lowerChart_iff_lowerPart {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} :
    A ∈ lowerChart 𝕜 m ↔ ∀ i, 0 < lowerPart A i i := by
  rw [mem_lowerChart]
  simp only [lowerPart_apply_self, RCLike.ofReal_pos]

/-- The Gram matrix `T * Tᴴ` of the lower triangular matrix `T = lowerPart A`. -/
def lowerGram (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜) :=
  ⟨lowerPart A * (lowerPart A)ᴴ,
    isHermitian_iff_isSelfAdjoint.1 (isHermitian_mul_conjTranspose_self _)⟩

/-- The underlying matrix of `lowerGram A`. -/
@[simp]
theorem coe_lowerGram (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    (lowerGram A : Matrix (Fin m) (Fin m) 𝕜) = lowerPart A * (lowerPart A)ᴴ :=
  (rfl)

/-- In independent coordinates the trace of the lower Gram matrix counts each squared diagonal
and squared strict upper coordinate norm exactly once. -/
theorem re_trace_lowerGram_selfAdjointCoordinates_symm (x : SelfAdjointCoordinates m 𝕜) :
    RCLike.re (lowerGram (selfAdjointCoordinates.symm x) : Matrix (Fin m) (Fin m) 𝕜).trace =
      (∑ i, x.1 i ^ 2) + ∑ ij, ‖x.2 ij‖ ^ 2 := by
  rw [coe_lowerGram, re_trace_mul_conjTranspose_self, ← Fintype.sum_prod_type',
    sum_univ_prod_eq_sum_diag_add_sum_lt_add_swap,
    Finset.sum_subtype (p := fun p : Fin m × Fin m ↦ p.1 < p.2)
      {p : Fin m × Fin m | p.1 < p.2} (by simp)]
  · congr 1
    · simp [lowerPart_apply]
    · refine Finset.sum_congr rfl fun ij _ ↦ ?_
      simp [lowerPart_apply, ij.property.not_ge, ij.property.le,
        coe_selfAdjointCoordinates_symm_apply_of_gt _ ij.property]

/-- `lowerGram A` is the congruence of the identity matrix by `lowerPart A`. -/
theorem lowerGram_eq_selfAdjointConjugate
    (A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    lowerGram A = selfAdjointConjugate ℝ (lowerPart A) ⟨1, isHermitian_one⟩ := by
  ext1
  rw [coe_lowerGram, coe_selfAdjointConjugate_apply, Matrix.mul_one]

/-- The Gram matrix of a lower triangular matrix with nonzero real diagonal is positive
definite. -/
theorem posDef_lowerGram {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hA : ∀ i, RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) ≠ 0) :
    (lowerGram A : Matrix (Fin m) (Fin m) 𝕜).PosDef := by
  rw [coe_lowerGram]
  refine PosDef.mul_conjTranspose_self _ (vecMul_injective_iff_isUnit.2 ?_)
  rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    (isLowerTriangular_lowerPart A).det_ne_zero_iff]
  exact lowerPart_apply_self_ne_zero hA

/-- **Triangular decomposition.** Every positive definite matrix over `ℝ` or `ℂ` is `T * Tᴴ` for
exactly one lower triangular matrix `T` with positive diagonal, here coded by a self-adjoint
matrix. -/
theorem existsUnique_lowerGram {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : (X : Matrix (Fin m) (Fin m) 𝕜).PosDef) :
    ∃! A, A ∈ lowerChart 𝕜 m ∧ lowerGram A = X := by
  obtain ⟨B, hB, hBpos, hBX⟩ := hX.exists_isUpperTriangular_conjTranspose_mul_self_eq
  have hBH (i : Fin m) : Bᴴ i i = B i i := by
    rw [conjTranspose_apply, (IsSelfAdjoint.of_nonneg (hBpos i).le).star_eq]
  obtain ⟨A, hA⟩ := mem_range_lowerPart_iff.2 ⟨hB.conjTranspose, fun i ↦ by
    rw [hBH]; exact IsSelfAdjoint.of_nonneg (hBpos i).le⟩
  refine ⟨A, ⟨mem_lowerChart_iff_lowerPart.2 fun i ↦ ?_, ?_⟩, fun A' ⟨hA', hA'X⟩ ↦ ?_⟩
  · rw [hA, hBH]
    exact hBpos i
  · ext1
    rw [coe_lowerGram, hA, conjTranspose_conjTranspose, hBX]
  · have hpos := mem_lowerChart_iff_lowerPart.1 hA'
    have hT : (lowerPart A')ᴴ.IsUpperTriangular :=
      (isLowerTriangular_lowerPart A').conjTranspose_of_toDual
    have h := hT.eq_of_conjTranspose_mul_self_eq hB (fun i ↦ ?_) hBpos ?_
    · apply lowerPart_injective
      rw [hA, ← h, conjTranspose_conjTranspose]
    · rw [conjTranspose_apply, (IsSelfAdjoint.of_nonneg (hpos i).le).star_eq]
      exact hpos i
    · rw [conjTranspose_conjTranspose, hBX, ← coe_lowerGram, hA'X]

variable (𝕜 m) in
/-- `lowerGram` is a bijection from the codes with positive diagonal to the positive definite
matrices. -/
theorem bijOn_lowerGram : Set.BijOn lowerGram (lowerChart 𝕜 m)
    {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef} := by
  have hmaps : Set.MapsTo lowerGram (lowerChart 𝕜 m)
      {X | (X : Matrix (Fin m) (Fin m) 𝕜).PosDef} :=
    fun A hA ↦ posDef_lowerGram fun i ↦ (mem_lowerChart.1 hA i).ne'
  refine ⟨hmaps, fun A hA B hB h ↦ ?_, fun X hX ↦ (existsUnique_lowerGram hX).exists⟩
  exact (existsUnique_lowerGram (hmaps hA)).unique ⟨hA, rfl⟩ ⟨hB, h.symm⟩

/-! ### Leading principal minors -/

/-- The leading principal minor of order `k` of a self-adjoint matrix, a real number. -/
def leadingMinor (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) (k : Fin (m + 1)) : ℝ :=
  RCLike.re ((X : Matrix (Fin m) (Fin m) 𝕜).leadingBlock k k.is_le).det

/-- The defining formula of `leadingMinor`. -/
theorem leadingMinor_def (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))
    (k : Fin (m + 1)) :
    leadingMinor X k = RCLike.re ((X : Matrix (Fin m) (Fin m) 𝕜).leadingBlock k k.is_le).det :=
  (rfl)

/-- As an element of `𝕜`, the leading principal minor is the determinant of the leading block. -/
theorem ofReal_leadingMinor (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))
    (k : Fin (m + 1)) :
    (leadingMinor X k : 𝕜) = ((X : Matrix (Fin m) (Fin m) 𝕜).leadingBlock k k.is_le).det := by
  have h : ((X : Matrix (Fin m) (Fin m) 𝕜).leadingBlock k k.is_le).IsHermitian := by
    rw [leadingBlock_eq_submatrix]
    exact (selfAdjoint.isHermitian_coe X).submatrix _
  rw [leadingMinor_def, h.ofReal_re_det]

/-- The leading principal minor of order `0` is `1`. -/
@[simp]
theorem leadingMinor_zero (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    leadingMinor X 0 = 1 := by
  -- `((0 : Fin (m + 1)) : ℕ)` is `0` by definition, so this leading block is the empty matrix
  have h : ((X : Matrix (Fin m) (Fin m) 𝕜).leadingBlock 0 m.zero_le).det = 1 := det_fin_zero
  rw [leadingMinor_def]
  exact (congrArg RCLike.re h).trans RCLike.one_re

/-- The leading principal minor of full order is the determinant. -/
@[simp]
theorem leadingMinor_last (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    leadingMinor X (Fin.last m) = RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det := by
  simp only [leadingMinor_def, Fin.val_last, leadingBlock_self]

/-- The leading principal minors of the identity matrix are `1`. -/
@[simp]
theorem leadingMinor_one (k : Fin (m + 1)) :
    leadingMinor (⟨1, isHermitian_one⟩ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) k =
      1 := by
  rw [leadingMinor_def, leadingBlock_one, det_one, RCLike.one_re]

/-- The leading principal minors of a positive definite matrix are positive. -/
theorem leadingMinor_pos {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : (X : Matrix (Fin m) (Fin m) 𝕜).PosDef) (k : Fin (m + 1)) : 0 < leadingMinor X k := by
  rw [← RCLike.ofReal_pos (K := 𝕜), ofReal_leadingMinor, leadingBlock_eq_submatrix]
  exact (hX.submatrix (Fin.castLE_injective k.is_le)).det_pos

/-- **Leading principal minors under lower triangular congruence.** For lower triangular `T`, the
leading principal minor of order `k` of `T * Y * Tᴴ` is `‖det Tₖ‖ ^ 2` times that of `Y`, where
`Tₖ` is the leading `k × k` block of `T`. -/
theorem leadingMinor_selfAdjointConjugate {T : Matrix (Fin m) (Fin m) 𝕜}
    (hT : T.IsLowerTriangular) (Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜))
    (k : Fin (m + 1)) :
    leadingMinor (selfAdjointConjugate ℝ T Y) k =
      ‖(T.leadingBlock k k.is_le).det‖ ^ 2 * leadingMinor Y k := by
  rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_mul, RCLike.ofReal_pow, ← RCLike.mul_conj,
    ofReal_leadingMinor, ofReal_leadingMinor, coe_selfAdjointConjugate_apply,
    leadingBlock_mul_of_isUpperTriangular (hT.conjTranspose_of_toDual (b := id)),
    leadingBlock_mul_of_isLowerTriangular hT, leadingBlock_conjTranspose, det_mul, det_mul,
    det_conjTranspose, RCLike.star_def]
  ring

/-! ### Generalized powers -/

/-- The generalized power `∏ⱼ (Δⱼ X / Δⱼ₋₁ X) ^ sⱼ` of a self-adjoint matrix, where `Δₖ` is the
leading principal minor of order `k`, through real logarithms. -/
def vectorPower (s : Fin m → ℂ) (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : ℂ :=
  Complex.exp (∑ j : Fin m, s j *
    ((Real.log (leadingMinor X j.succ) - Real.log (leadingMinor X j.castSucc) : ℝ) : ℂ))

/-- The defining formula of `vectorPower`. -/
theorem vectorPower_def (s : Fin m → ℂ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    vectorPower s X = Complex.exp (∑ j : Fin m, s j *
      ((Real.log (leadingMinor X j.succ) - Real.log (leadingMinor X j.castSucc) : ℝ) : ℂ)) :=
  (rfl)

/-- Generalized powers never vanish, being exponentials. -/
theorem vectorPower_ne_zero (s : Fin m → ℂ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) : vectorPower s X ≠ 0 := by
  rw [vectorPower_def]
  exact Complex.exp_ne_zero _

/-- The generalized power with exponents `0` is `1`. -/
@[simp]
theorem vectorPower_zero (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    vectorPower 0 X = 1 := by
  simp [vectorPower_def]

/-- Generalized powers turn sums of exponents into products. -/
theorem vectorPower_add (s t : Fin m → ℂ)
    (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    vectorPower (s + t) X = vectorPower s X * vectorPower t X := by
  simp only [vectorPower_def, ← Complex.exp_add, ← Finset.sum_add_distrib, Pi.add_apply, add_mul]

/-- The generalized powers of the identity matrix are `1`. -/
@[simp]
theorem vectorPower_one (s : Fin m → ℂ) :
    vectorPower s (⟨1, isHermitian_one⟩ : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) =
      1 := by
  simp [vectorPower_def]

/-- For constant exponents the generalized power is the power `exp (a * log (det X))` of the
determinant. -/
theorem vectorPower_const (a : ℂ) (X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)) :
    vectorPower (fun _ ↦ a) X =
      Complex.exp (a * Real.log (RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det)) := by
  rw [vectorPower_def, ← Finset.mul_sum, ← Complex.ofReal_sum,
    Fin.sum_univ_succ_sub_castSucc fun k ↦ Real.log (leadingMinor X k), leadingMinor_last,
    leadingMinor_zero, Real.log_one, sub_zero]

/-- Multiplication by a real power of a positive determinant shifts every exponent
of the generalized power by the same amount. -/
theorem det_rpow_mul_vectorPower {X : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hX : 0 < RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det) (r : ℝ) (s : Fin m → ℂ) :
    (↑(RCLike.re (X : Matrix (Fin m) (Fin m) 𝕜).det ^ r : ℝ) : ℂ) * vectorPower s X =
      vectorPower (fun i ↦ s i + ↑r) X := by
  rw [Real.rpow_def_of_pos hX, Complex.ofReal_exp, Complex.ofReal_mul, mul_comm _ (r : ℂ),
    ← vectorPower_const, mul_comm, ← vectorPower_add, Pi.add_def]

/-- **Generalized powers under lower triangular congruence.** For `T` lower triangular with
nonzero diagonal and `Y` with nonzero leading principal minors, `T * Y * Tᴴ` has the generalized
power of `Y` times `∏ᵢ |Tᵢᵢ| ^ (2 sᵢ)`. -/
theorem vectorPower_selfAdjointConjugate {T : Matrix (Fin m) (Fin m) 𝕜}
    (hT : T.IsLowerTriangular) (hd : ∀ i, T i i ≠ 0)
    {Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)} (hY : ∀ k, leadingMinor Y k ≠ 0)
    (s : Fin m → ℂ) :
    vectorPower s (selfAdjointConjugate ℝ T Y) =
      (∏ i, Complex.exp (2 * s i * Real.log ‖T i i‖)) * vectorPower s Y := by
  have hdet (k : ℕ) (hk : k ≤ m) :
      (T.leadingBlock k hk).det = ∏ i : Fin k, T (Fin.castLE hk i) (Fin.castLE hk i) := by
    simp only [det_of_isLowerTriangular _ (hT.leadingBlock k hk), leadingBlock_apply]
  have hdet0 (k : ℕ) (hk : k ≤ m) : (T.leadingBlock k hk).det ≠ 0 := by
    rw [hdet]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hd _
  have hlog (k : Fin (m + 1)) : Real.log (leadingMinor (selfAdjointConjugate ℝ T Y) k) =
      2 * Real.log ‖(T.leadingBlock k k.is_le).det‖ + Real.log (leadingMinor Y k) := by
    rw [leadingMinor_selfAdjointConjugate hT, Real.log_mul
      (pow_ne_zero 2 (norm_ne_zero_iff.2 (hdet0 _ _))) (hY k), Real.log_pow, Nat.cast_ofNat]
  have hsucc (j : Fin m) : Real.log ‖(T.leadingBlock j.succ j.succ.is_le).det‖ =
      Real.log ‖(T.leadingBlock j.castSucc j.castSucc.is_le).det‖ + Real.log ‖T j j‖ := by
    rw [← Real.log_mul (norm_ne_zero_iff.2 (hdet0 _ _)) (norm_ne_zero_iff.2 (hd j)), ← norm_mul,
      hdet, hdet]
    have hlast : Fin.castLE (Nat.succ_le_of_lt j.isLt) (Fin.last j) = j := Fin.ext (Fin.val_last _)
    simp only [Fin.val_succ, Fin.val_castSucc, Fin.prod_univ_castSucc, Fin.castLE_castSucc, hlast]
  rw [vectorPower_def, vectorPower_def, ← Complex.exp_sum, ← Complex.exp_add,
    ← Finset.sum_add_distrib]
  refine congrArg Complex.exp (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [hlog, hlog, hsucc]
  push_cast
  ring

/-- **Generalized powers of `T * Tᴴ`** for lower triangular `T` with nonzero real diagonal: they
are `∏ᵢ |tᵢᵢ| ^ (2 sᵢ)`. -/
theorem vectorPower_lowerGram {A : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hA : ∀ i, RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) ≠ 0) (s : Fin m → ℂ) :
    vectorPower s (lowerGram A) =
      ∏ i, Complex.exp (2 * s i *
        (Real.log (RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i)) : ℂ)) := by
  rw [lowerGram_eq_selfAdjointConjugate,
    vectorPower_selfAdjointConjugate (isLowerTriangular_lowerPart A)
      (lowerPart_apply_self_ne_zero hA) (by simp), vectorPower_one, mul_one]
  simp only [lowerPart_apply_self, RCLike.norm_ofReal, Real.log_abs]

/-- **Triangular multiplicativity of generalized powers.** For `T` lower triangular with nonzero
real diagonal and `Y` with nonzero leading principal minors, in particular for positive definite
`Y`, the generalized power of `T * Y * Tᴴ` is the product of those of `T * Tᴴ` and `Y`. -/
theorem vectorPower_selfAdjointConjugate_lowerPart
    {A Y : selfAdjoint.submodule ℝ (Matrix (Fin m) (Fin m) 𝕜)}
    (hA : ∀ i, RCLike.re ((A : Matrix (Fin m) (Fin m) 𝕜) i i) ≠ 0)
    (hY : ∀ k, leadingMinor Y k ≠ 0) (s : Fin m → ℂ) :
    vectorPower s (selfAdjointConjugate ℝ (lowerPart A) Y) =
      vectorPower s (lowerGram A) * vectorPower s Y := by
  have hT := isLowerTriangular_lowerPart A
  have hd := lowerPart_apply_self_ne_zero hA
  rw [lowerGram_eq_selfAdjointConjugate, vectorPower_selfAdjointConjugate hT hd hY,
    vectorPower_selfAdjointConjugate hT hd (by simp), vectorPower_one, mul_one]

end TauCeti.SelfAdjointMatrix
