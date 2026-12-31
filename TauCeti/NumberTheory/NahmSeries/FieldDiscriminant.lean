/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NahmSeries.CoordinateRing

/-!
# The Nahm discriminant on field-valued tuples

`TauCeti.nahmDiscriminantField` evaluates the discriminant of Garoufalidis, Scholze, Wheeler
and Zagier, *The Habiro ring of a number field*, arXiv:2412.04241v2, (36), using total
integer powers. On units it agrees with `TauCeti.nahmDiscriminant`.

A zero coordinate kills the monomial factor exactly when its diagonal exponent is nonzero.
For example, the matrix interchanging two coordinates has discriminant `-1` at the origin.
`TauCeti.NahmCoordinateRing.existsUnique_eval_iff` characterizes field-valued evaluations
by the signed equations and nonvanishing of the discriminant alone. Indeed, at a solution
a zero coordinate forces the corresponding column of the cleared matrix to vanish.
-/

public section

open Matrix

namespace TauCeti

variable {ι κ K L : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Field K] [Field L]

/-- The Nahm discriminant on arbitrary field coordinates, with `0 ^ 0 = 1` and
`0 ^ n = 0` for every nonzero integer `n`. -/
noncomputable def nahmDiscriminantField (A : Matrix ι ι ℤ) (z : ι → K) : K :=
  (∏ j, z j ^ (-A j j)) * (nahmClearedMatrix A 1 z).det

theorem nahmDiscriminantField_def (A : Matrix ι ι ℤ) (z : ι → K) :
    nahmDiscriminantField A z = (∏ j, z j ^ (-A j j)) *
      (diagonal (fun i ↦ 1 - z i) * A.map ((↑) : ℤ → K) + diagonal z).det := by
  simp [nahmDiscriminantField, nahmClearedMatrix_eq]

/-- The total formula extends the discriminant on units. -/
@[simp]
theorem nahmDiscriminantField_coe (A : Matrix ι ι ℤ) (z : ι → Kˣ) :
    nahmDiscriminantField A (fun i ↦ (z i : K)) = nahmDiscriminant A z := by
  simp [nahmDiscriminantField, nahmDiscriminant_eq_mul_det_nahmClearedMatrix,
    Units.coe_prod, Units.val_zpow_eq_zpow_val]

/-- Scalar extension commutes with the discriminant even at zero coordinates. -/
theorem nahmDiscriminantField_map {F : Type*} [FunLike F K L] [RingHomClass F K L]
    (f : F) (A : Matrix ι ι ℤ) (z : ι → K) :
    nahmDiscriminantField A (f ∘ z) = f (nahmDiscriminantField A z) := by
  simp [nahmDiscriminantField, map_prod, map_zpow₀, map_det_nahmClearedMatrix]

/-- Simultaneous reindexing preserves the discriminant. -/
@[simp]
theorem nahmDiscriminantField_reindex (e : ι ≃ κ) (A : Matrix ι ι ℤ) (z : ι → K) :
    nahmDiscriminantField (A.submatrix e.symm e.symm) (z ∘ e.symm) =
      nahmDiscriminantField A z := by
  have h : nahmClearedMatrix (A.submatrix e.symm e.symm) 1 (z ∘ e.symm) =
      (nahmClearedMatrix A 1 z).submatrix e.symm e.symm := by
    ext i j
    simp [e.symm.injective.eq_iff]
  unfold nahmDiscriminantField
  rw [h, det_submatrix_equiv_self]
  simp only [Function.comp_apply, submatrix_apply, e.symm.prod_comp (fun j ↦ z j ^ (-A j j))]

@[simp]
theorem nahmDiscriminantField_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℤ) (z : ι → K) :
    nahmDiscriminantField A z = 1 := by
  simp [nahmDiscriminantField]

/-- Rank one retains the total integer power at the origin. -/
theorem nahmDiscriminantField_of_unique [Unique ι] (A : Matrix ι ι ℤ) (z : ι → K) :
    nahmDiscriminantField A z = z default ^ (-A default default) *
      ((1 - z default) * (A default default : K) + z default) := by
  simp [nahmDiscriminantField, det_unique]

/-- Only coordinates with nonzero diagonal exponent must be nonzero for the monomial
factor. The determinant condition uses the cleared matrix with denominator one. -/
theorem nahmDiscriminantField_ne_zero_iff (A : Matrix ι ι ℤ) (z : ι → K) :
    nahmDiscriminantField A z ≠ 0 ↔
      (∀ i, z i = 0 → A i i = 0) ∧ (nahmClearedMatrix A 1 z).det ≠ 0 := by
  simp [nahmDiscriminantField, Finset.prod_ne_zero_iff,
    Ne, zpow_eq_zero_iff']

/-- Away from coordinates equal to one, the discriminant factors through the Nahm Hessian. -/
theorem nahmDiscriminantField_eq_mul_det_nahmHessian (A : Matrix ι ι ℤ) {z : ι → K}
    (hz : ∀ i, z i ≠ 1) :
    nahmDiscriminantField A z = (∏ j, z j ^ (-A j j)) * (∏ i, (1 - z i)) *
      (nahmHessian (A.map ((↑) : ℤ → K)) z).det := by
  rw [nahmDiscriminantField_def, det_diagonal_one_sub_mul_add_diagonal _ hz, mul_assoc]

/-- For equations with total integer powers and arbitrary coefficients, a nonsingular
cleared matrix forces all coordinates to be nonzero. A zero coordinate kills every
monomial in which it occurs, so the corresponding matrix column vanishes. -/
theorem coord_ne_zero_of_det_nahmClearedMatrix_ne_zero {A : Matrix ι ι ℤ} {d : ℕ}
    {z : ι → K} {c : ι → K} (he : ∀ i, 1 - z i ^ d = c i * ∏ j, z j ^ A i j)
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

/-- A field tuple gives a unique evaluation precisely when it satisfies the signed equations
with total integer powers and has nonzero discriminant. -/
theorem NahmCoordinateRing.existsUnique_eval_iff (k : Type*) [CommRing k] [Algebra k K]
    (A : Matrix ι ι ℤ) (ε : ι → ℤˣ) (z : ι → K) :
    (∃! f : NahmCoordinateRing k A ε →ₐ[k] K,
      ∀ i, f ((solution k A ε).coord i) = z i) ↔
    (∀ i, 1 - z i = ((ε i : ℤ) : K) * ∏ j, z j ^ A i j) ∧
      nahmDiscriminantField A z ≠ 0 := by
  constructor
  · rintro ⟨f, hf, -⟩
    let s := (solution k A ε).map f.toRingHom
    have hs : (fun i ↦ (s.coord i : K)) = z := by
      funext i
      simpa [s] using hf i
    rw [← hs, nahmDiscriminantField_coe]
    refine ⟨?_, s.isUnit_nahmDiscriminant.ne_zero⟩
    simpa [signedNahmEq_iff, Units.coe_prod, Units.val_zpow_eq_zpow_val] using s.signedNahmEq
  · rintro ⟨he, hd⟩
    have hz := coord_ne_zero_of_det_nahmClearedMatrix_ne_zero
      (c := fun i ↦ ((ε i : ℤ) : K)) (by simpa using he)
      ((nahmDiscriminantField_ne_zero_iff A z).mp hd).2
    let u := fun i ↦ Units.mk0 (z i) (hz i)
    have hu : SignedNahmEq A ε u := by
      simpa [signedNahmEq_iff, u, Units.coe_prod, Units.val_zpow_eq_zpow_val] using he
    have hd' : IsUnit (nahmDiscriminant A u) := by
      rw [← nahmDiscriminantField_coe, isUnit_iff_ne_zero]
      simpa [u] using hd
    refine ⟨eval k ⟨u, hu, hd'⟩, fun i ↦ ?_, fun g hg ↦ algHom_ext fun i ↦ ?_⟩
    · simp [u]
    · simp [hg, u]

end TauCeti
