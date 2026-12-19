/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.SylvesterMap.Solution
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.LinearAlgebra.Matrix.Diagonal
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Explicit Sylvester solver and two-factor matrix swap

The determinant `Δ = Matrix.sylvesterDet Y X` and `Matrix.sylvesterAdj Y X` are polynomial in
the entries of the matrices. The normalized solution
`Λ = Matrix.sylvesterSol Y X = Δ⁻¹ • Matrix.sylvesterAdj Y X` solves `Y * Λ - Λ * X = 1`
when `Δ ≠ 0`. On the Zariski-open locus `Matrix.CanSwap X Y`
(`Δ ≠ 0 ∧ (sylvesterAdj Y X).det ≠ 0`), `Matrix.factorSwap` preserves the ordered product
`(z I - X) (z I - Y) = (z I - (X + Λ⁻¹)) (z I - (Y - Λ⁻¹))`. On this locus the swap is
involutive and exchanges characteristic polynomials. It commutes with simultaneous conjugation
and acts blockwise on block-diagonal pairs in the swap domain. On diagonal pairs
with disjoint spectra it exchanges the two matrices.

## References

* A. Borodin, *Isomonodromy transformations of linear systems of difference equations*, Ann. of
  Math. **160** (2004), Lemmas 3.2–3.4.
-/

public section

open Polynomial

namespace Matrix
section Field
variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- Zariski-open condition for reordering `(z I - X) (z I - Y)`: `sylvesterDet Y X ≠ 0` and
`det (sylvesterAdj Y X) ≠ 0`. -/
def CanSwap (X Y : Matrix n n K) : Prop := sylvesterDet Y X ≠ 0 ∧ (sylvesterAdj Y X).det ≠ 0

/-- Unfolding characterization of `CanSwap X Y`. -/
theorem canSwap_iff (X Y : Matrix n n K) :
    CanSwap X Y ↔ sylvesterDet Y X ≠ 0 ∧ (sylvesterAdj Y X).det ≠ 0 := Iff.rfl

/-- Under `CanSwap X Y`, the Sylvester determinant `sylvesterDet Y X` is nonzero. -/
theorem CanSwap.sylvesterDet_ne_zero {X Y : Matrix n n K} (h : CanSwap X Y) :
    sylvesterDet Y X ≠ 0 := h.1

/-- Under `CanSwap X Y`, the adjugate solution `sylvesterAdj Y X` has nonzero determinant. -/
theorem CanSwap.det_sylvesterAdj_ne_zero {X Y : Matrix n n K} (h : CanSwap X Y) :
    (sylvesterAdj Y X).det ≠ 0 := h.2

/-- Under `CanSwap X Y`, the Sylvester solution `sylvesterSol Y X` has nonzero determinant. -/
theorem CanSwap.det_sylvesterSol_ne_zero {X Y : Matrix n n K} (h : CanSwap X Y) :
    (sylvesterSol Y X).det ≠ 0 := by
  rw [sylvesterSol_def, det_smul]; exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h.1)) h.2

/-- `CanSwap X Y` holds if and only if both `sylvesterDet Y X` and `(sylvesterSol Y X).det` are
nonzero. -/
theorem canSwap_iff_det_sylvesterSol_ne_zero (X Y : Matrix n n K) :
    CanSwap X Y ↔ sylvesterDet Y X ≠ 0 ∧ (sylvesterSol Y X).det ≠ 0 :=
  and_congr_right fun h ↦ by
    rw [sylvesterSol_def, det_smul, mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (inv_ne_zero h))]

/-- For coprime characteristic polynomials, the swap domain is precisely the locus where a
factorization with the two characteristic polynomials exchanged exists. -/
theorem canSwap_iff_exists_charmatrix_mul_charmatrix_eq {X Y : Matrix n n K}
    (hc : IsCoprime X.charpoly Y.charpoly) :
    CanSwap X Y ↔ ∃ S T : Matrix n n K, S.charpoly = Y.charpoly ∧ T.charpoly = X.charpoly ∧
      X.charmatrix * Y.charmatrix = S.charmatrix * T.charmatrix := by
  have h := (isUnit_sylvesterDet_of_isCoprime hc).ne_zero
  rw [canSwap_iff_det_sylvesterSol_ne_zero, and_iff_right h,
    exists_charmatrix_mul_charmatrix_eq_iff_isUnit hc (sylvesterSol_spec h),
    isUnit_iff_isUnit_det, isUnit_iff_ne_zero]

/-- The pair `(X + Λ⁻¹, Y - Λ⁻¹)` for `Λ = sylvesterSol Y X`, which reorders the two
linear factors on the domain `CanSwap X Y`. -/
noncomputable def factorSwap (X Y : Matrix n n K) : Matrix n n K × Matrix n n K :=
  (X + (sylvesterSol Y X)⁻¹, Y - (sylvesterSol Y X)⁻¹)

/-- Unfolding lemma for `factorSwap`. -/
theorem factorSwap_def (X Y : Matrix n n K) :
    factorSwap X Y = (X + (sylvesterSol Y X)⁻¹, Y - (sylvesterSol Y X)⁻¹) := by rfl

@[simp] theorem factorSwap_fst (X Y : Matrix n n K) :
    (factorSwap X Y).1 = X + (sylvesterSol Y X)⁻¹ := (rfl)

@[simp] theorem factorSwap_snd (X Y : Matrix n n K) :
    (factorSwap X Y).2 = Y - (sylvesterSol Y X)⁻¹ := (rfl)

private noncomputable def swapUnit {X Y : Matrix n n K} (h : CanSwap X Y) : (Matrix n n K)ˣ :=
  nonsingInvUnit (sylvesterSol Y X) (isUnit_iff_ne_zero.2 h.det_sylvesterSol_ne_zero)

-- The value of nonsingInvUnit is the given matrix. The inverse projection then follows
-- from Matrix.coe_units_inv without another swap-specific lemma.
@[simp] private theorem coe_swapUnit {X Y : Matrix n n K} (h : CanSwap X Y) :
    (swapUnit h : Matrix n n K) = sylvesterSol Y X := (rfl)

/-- The normalized Sylvester solution is invertible on the swap domain. -/
theorem CanSwap.isUnit_sylvesterSol {X Y : Matrix n n K} (h : CanSwap X Y) :
    IsUnit (sylvesterSol Y X) :=
  coe_swapUnit h ▸ (swapUnit h).isUnit

private theorem swapUnit_spec {X Y : Matrix n n K} (h : CanSwap X Y) :
    Y * (swapUnit h : Matrix n n K) - (swapUnit h : Matrix n n K) * X = 1 := by
  rw [coe_swapUnit, sylvesterSol_spec h.sylvesterDet_ne_zero]

/-- Under `CanSwap X Y`, `factorSwap X Y` preserves the two-factor characteristic matrix product
`(z I - X) (z I - Y)`. -/
theorem charmatrix_mul_charmatrix_factorSwap {X Y : Matrix n n K} (h : CanSwap X Y) :
    X.charmatrix * Y.charmatrix =
      (factorSwap X Y).1.charmatrix * (factorSwap X Y).2.charmatrix := by
  simpa only [factorSwap_fst, factorSwap_snd, coe_units_inv, coe_swapUnit] using
    charmatrix_mul_charmatrix_eq_add_inv (swapUnit_spec h)

/-- Under `CanSwap X Y`, the first output of `factorSwap X Y` has the characteristic polynomial
of `Y`. -/
theorem charpoly_factorSwap_fst {X Y : Matrix n n K} (h : CanSwap X Y) :
    (factorSwap X Y).1.charpoly = Y.charpoly := by
  simpa only [factorSwap_fst, coe_units_inv, coe_swapUnit] using
    charpoly_add_inv (swapUnit_spec h)

/-- Under `CanSwap X Y`, the second output of `factorSwap X Y` has the characteristic polynomial
of `X`. -/
theorem charpoly_factorSwap_snd {X Y : Matrix n n K} (h : CanSwap X Y) :
    (factorSwap X Y).2.charpoly = X.charpoly := by
  simpa only [factorSwap_snd, coe_units_inv, coe_swapUnit] using
    charpoly_sub_inv (swapUnit_spec h)

/-- With disjoint spectra, a second factor with the prescribed characteristic polynomial
determines the whole reordered pair. -/
theorem factorSwap_eq_iff {X Y S T : Matrix n n K} (h : CanSwap X Y)
    (hc : IsCoprime X.charpoly Y.charpoly) :
    factorSwap X Y = (S, T) ↔
      X.charmatrix * Y.charmatrix = S.charmatrix * T.charmatrix ∧ T.charpoly = X.charpoly := by
  constructor
  · intro heq
    have hprod := charmatrix_mul_charmatrix_factorSwap h
    have hchar := charpoly_factorSwap_snd h
    rw [heq] at hprod hchar
    exact ⟨hprod, hchar⟩
  · rintro ⟨hprod, hchar⟩
    rw [charmatrix_mul_charmatrix_factorSwap h] at hprod
    obtain ⟨hS, hT⟩ := eq_and_eq_of_charmatrix_mul_charmatrix_eq hprod
      (by rw [hchar, charpoly_factorSwap_fst h]; exact hc)
    exact Prod.ext hS hT

/-- Under `CanSwap X Y`, the first output of `factorSwap X Y` equals `Λ⁻¹ * Y * Λ` for
`Λ = sylvesterSol Y X`. -/
theorem factorSwap_fst_eq_conj {X Y : Matrix n n K} (h : CanSwap X Y) :
    (factorSwap X Y).1 = (sylvesterSol Y X)⁻¹ * Y * sylvesterSol Y X := by
  simpa only [factorSwap_fst, coe_units_inv, coe_swapUnit] using
    ((swapUnit h).inv_mul_mul_eq_add_inv (swapUnit_spec h)).symm

/-- Under `CanSwap X Y`, the second output of `factorSwap X Y` equals `Λ * X * Λ⁻¹` for
`Λ = sylvesterSol Y X`. -/
theorem factorSwap_snd_eq_conj {X Y : Matrix n n K} (h : CanSwap X Y) :
    (factorSwap X Y).2 = sylvesterSol Y X * X * (sylvesterSol Y X)⁻¹ := by
  simpa only [factorSwap_snd, coe_units_inv, coe_swapUnit] using
    ((swapUnit h).mul_mul_inv_eq_sub_inv (swapUnit_spec h)).symm

private theorem sylvesterDet_factorSwap_ne_zero {X Y : Matrix n n K} (h : CanSwap X Y) :
    sylvesterDet (factorSwap X Y).2 (factorSwap X Y).1 ≠ 0 := by
  have hYX : sylvesterDet X Y ≠ 0 := by
    rw [sylvesterDet_eq_neg_one_pow_mul]; exact mul_ne_zero (pow_ne_zero _ (by norm_num)) h.1
  rw [factorSwap_snd_eq_conj h, factorSwap_fst_eq_conj h]
  simpa only [inv_inv, coe_units_inv, coe_swapUnit] using
    (sylvesterDet_units_conj (swapUnit h) (swapUnit h)⁻¹ X Y).trans_ne hYX

/-- On the swap domain, the solution for the reordered pair is the negative of the original
Sylvester solution. -/
theorem sylvesterSol_factorSwap {X Y : Matrix n n K} (h : CanSwap X Y) :
    sylvesterSol (factorSwap X Y).2 (factorSwap X Y).1 = -sylvesterSol Y X :=
  (eq_sylvesterSol_of_mul_sub_mul_eq (sylvesterDet_factorSwap_ne_zero h) (by
    simpa only [factorSwap_fst, factorSwap_snd, Units.val_neg, coe_units_inv,
      coe_swapUnit] using
      (swapUnit h).mul_neg_sub_neg_mul_eq_one (swapUnit_spec h))).symm

/-- `CanSwap` is preserved by `factorSwap`, allowing the inverse swap to be applied. -/
theorem canSwap_factorSwap {X Y : Matrix n n K} (h : CanSwap X Y) :
    CanSwap (factorSwap X Y).1 (factorSwap X Y).2 := by
  rw [canSwap_iff_det_sylvesterSol_ne_zero, sylvesterSol_factorSwap h, det_neg]
  exact ⟨sylvesterDet_factorSwap_ne_zero h,
    mul_ne_zero (pow_ne_zero _ (by norm_num)) h.det_sylvesterSol_ne_zero⟩

/-- On the open locus `CanSwap X Y`, `factorSwap` is involutive. -/
theorem factorSwap_factorSwap {X Y : Matrix n n K} (h : CanSwap X Y) :
    factorSwap (factorSwap X Y).1 (factorSwap X Y).2 = (X, Y) := by
  have hsol : (sylvesterSol (factorSwap X Y).2 (factorSwap X Y).1)⁻¹ = -(sylvesterSol Y X)⁻¹ := by
    rw [sylvesterSol_factorSwap h, ← neg_one_smul K (sylvesterSol Y X), nonsing_inv_smul,
      inv_neg, inv_one, neg_one_smul]
  rw [factorSwap_def, hsol]
  simp

/-- Simultaneous conjugation preserves and reflects membership in the swap domain. -/
theorem canSwap_units_conj_iff (G : (Matrix n n K)ˣ) (X Y : Matrix n n K) :
    CanSwap ((G : Matrix n n K) * X * (↑G⁻¹ : Matrix n n K))
      ((G : Matrix n n K) * Y * (↑G⁻¹ : Matrix n n K)) ↔ CanSwap X Y := by
  have hforw (H : (Matrix n n K)ˣ) (A B : Matrix n n K) (h : CanSwap A B) :
      CanSwap ((H : Matrix n n K) * A * (↑H⁻¹ : Matrix n n K))
        ((H : Matrix n n K) * B * (↑H⁻¹ : Matrix n n K)) := by
    rw [canSwap_iff_det_sylvesterSol_ne_zero, sylvesterSol_units_conj H B A, det_mul, det_mul]
    exact ⟨(sylvesterDet_units_conj H H B A).trans_ne h.1, mul_ne_zero (mul_ne_zero
      ((isUnit_iff_isUnit_det _).1 H.isUnit).ne_zero h.det_sylvesterSol_ne_zero)
      ((isUnit_iff_isUnit_det _).1 H⁻¹.isUnit).ne_zero⟩
  exact ⟨fun h ↦ by simpa [mul_assoc] using hforw G⁻¹ _ _ h, hforw G X Y⟩

/-- The swap commutes with simultaneous conjugation. -/
theorem factorSwap_units_conj (G : (Matrix n n K)ˣ) (X Y : Matrix n n K) :
    factorSwap ((G : Matrix n n K) * X * (↑G⁻¹ : Matrix n n K))
      ((G : Matrix n n K) * Y * (↑G⁻¹ : Matrix n n K)) =
      ((G : Matrix n n K) * (factorSwap X Y).1 * (↑G⁻¹ : Matrix n n K),
       (G : Matrix n n K) * (factorSwap X Y).2 * (↑G⁻¹ : Matrix n n K)) := by
  have hinv : ((G : Matrix n n K) * sylvesterSol Y X * (↑G⁻¹ : Matrix n n K))⁻¹ =
      (G : Matrix n n K) * (sylvesterSol Y X)⁻¹ * (↑G⁻¹ : Matrix n n K) := by
    rw [mul_inv_rev, mul_inv_rev, ← coe_units_inv G⁻¹, inv_inv, ← coe_units_inv G, mul_assoc]
  rw [factorSwap_def, sylvesterSol_units_conj G Y X, hinv]
  exact Prod.ext (by simp [mul_add, add_mul, mul_assoc]) (by simp [mul_sub, sub_mul, mul_assoc])

section Blocks
variable {m : Type*} [Fintype m] [DecidableEq m]

/-- For a nonzero combined Sylvester determinant, the block-diagonal pair is swappable
exactly when each block pair is swappable. -/
theorem canSwap_fromBlocks_iff {X₁ Y₁ : Matrix n n K} {X₂ Y₂ : Matrix m m K}
    (h : sylvesterDet (fromBlocks Y₁ 0 0 Y₂) (fromBlocks X₁ 0 0 X₂) ≠ 0) :
    CanSwap (fromBlocks X₁ 0 0 X₂) (fromBlocks Y₁ 0 0 Y₂) ↔ CanSwap X₁ Y₁ ∧ CanSwap X₂ Y₂ := by
  obtain ⟨h₁, h₂⟩ := sylvesterDet_ne_zero_of_fromBlocks h
  simp only [canSwap_iff_det_sylvesterSol_ne_zero, sylvesterSol_fromBlocks h,
    det_fromBlocks_zero₂₁, mul_ne_zero_iff, and_iff_right h, and_iff_right h₁, and_iff_right h₂]

/-- On the combined swap domain, `factorSwap` acts blockwise on block-diagonal matrices. -/
theorem factorSwap_fromBlocks {X₁ Y₁ : Matrix n n K} {X₂ Y₂ : Matrix m m K}
    (h : CanSwap (fromBlocks X₁ 0 0 X₂) (fromBlocks Y₁ 0 0 Y₂)) :
    factorSwap (fromBlocks X₁ 0 0 X₂) (fromBlocks Y₁ 0 0 Y₂) =
      (fromBlocks (factorSwap X₁ Y₁).1 0 0 (factorSwap X₂ Y₂).1,
       fromBlocks (factorSwap X₁ Y₁).2 0 0 (factorSwap X₂ Y₂).2) := by
  obtain ⟨h₁, h₂⟩ := (canSwap_fromBlocks_iff h.sylvesterDet_ne_zero).1 h
  have hinv : (fromBlocks (sylvesterSol Y₁ X₁) 0 0 (sylvesterSol Y₂ X₂))⁻¹ =
      fromBlocks (sylvesterSol Y₁ X₁)⁻¹ 0 0 (sylvesterSol Y₂ X₂)⁻¹ := by
    simpa using inv_fromBlocks_zero₂₁_of_isUnit_iff
      (sylvesterSol Y₁ X₁) 0 (sylvesterSol Y₂ X₂)
      (iff_of_true h₁.isUnit_sylvesterSol h₂.isUnit_sylvesterSol)
  refine Prod.ext ?_ ?_ <;> (ext (i | i) (j | j) <;>
    simp [sylvesterSol_fromBlocks h.sylvesterDet_ne_zero, hinv])
end Blocks

section Diagonal

/-- Diagonal matrices with disjoint spectra lie in the two-factor swap domain. -/
theorem canSwap_diagonal {a b : n → K} (h : ∀ i j, a i ≠ b j) :
    CanSwap (diagonal a) (diagonal b) := by
  rw [canSwap_iff_det_sylvesterSol_ne_zero, sylvesterDet_diagonal_ne_zero_iff,
    sylvesterSol_diagonal h, det_diagonal]
  exact ⟨h, Finset.prod_ne_zero_iff.2 fun i _ ↦ inv_ne_zero (sub_ne_zero.2 (h i i).symm)⟩

/-- On diagonal matrices with disjoint eigenvalue spectra (`∀ i j, a i ≠ b j`), `factorSwap`
simply exchanges the two diagonal factors. -/
theorem factorSwap_diagonal {a b : n → K} (h : ∀ i j, a i ≠ b j) :
    factorSwap (diagonal a) (diagonal b) = (diagonal b, diagonal a) := by
  have hinv : (diagonal fun i ↦ (b i - a i)⁻¹)⁻¹ = diagonal fun i ↦ b i - a i := by
    rw [inv_diagonal_of_ne_zero fun i ↦ inv_ne_zero (sub_ne_zero.2 (h i i).symm)]
    ext i; simp [Pi.inv_def]
  refine Prod.ext ?_ ?_ <;> (ext i j; by_cases hij : i = j <;>
    simp [sylvesterSol_diagonal h, hinv, hij, diagonal_apply_ne])

end Diagonal
end Field
end Matrix
