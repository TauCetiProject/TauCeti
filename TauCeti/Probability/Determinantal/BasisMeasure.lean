/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.ExteriorPower.Plucker.Determinantal
import TauCeti.LinearAlgebra.Matrix.Gram.Basic

/-!
# The determinantal measure on the bases of a real matrix

Let `A` be a real matrix with rows indexed by `m` and columns indexed by `E`, both finite. If the
rows of `A` are linearly independent, some sets `B` of `#m` columns are bases of the column space
`m → ℝ`, and `A` defines a random one: `B` is drawn with probability proportional to the Gram
determinant `det (A_B A_Bᵀ) = (det A_B)²`, where `A_B` consists of the columns of `A` in `B`. This
file defines that law, `A.basisMeasure`, as a measure on `Finset E`. By the Cauchy–Binet formula
the total weight is `det (A Aᵀ)`. If the rows are linearly dependent every weight vanishes and
`A.basisMeasure` is the zero measure.

The random basis is a determinantal process whose kernel is the orthogonal projection
`Q = Aᵀ (A Aᵀ)⁻¹ A` onto the row space of `A`: the probability that `B` contains a set `S` of
columns is the principal minor `det Q_{S, S}`. The generating form of this statement is
`E ∏_{e ∈ S} ([e ∈ B] + x_e) = det (Q + diag x)_{S, S}`, and `x = -1` gives the probability
`det (1 - Q)_{S, S}` that `B` avoids `S`. As `Q` is positive semidefinite, the Hadamard–Fischer
inequality shows that disjoint sets of columns are negatively correlated.

The main example is the weighted uniform spanning tree of a finite connected network, which is the
random basis of its weighted grounded incidence matrix.

## Main definitions

* `Matrix.basisMeasure`: the determinantal measure on the bases of a real matrix.

## Main results

* `Matrix.basisMeasure_real_singleton`: the probability `det (A_B A_Bᵀ) / det (A Aᵀ)` of a set `B`
  of as many columns as there are rows.
* `Matrix.basisMeasure_real_singleton_pos_iff`, `Matrix.ae_basisMeasure_linearIndepOn`: the
  measure charges exactly the bases.
* `Matrix.isProbabilityMeasure_basisMeasure`, `Matrix.basisMeasure_eq_zero_iff`: it is a
  probability measure if the rows of `A` are linearly independent, and zero otherwise.
* `Matrix.integral_basisMeasure_prod_add_eq_det`: the generating form of the determinantal formula.
* `Matrix.basisMeasure_real_subset_eq_det`, `Matrix.basisMeasure_real_disjoint_eq_det`: the
  probabilities that the random basis contains, and that it avoids, a set of columns.
* `Matrix.basisMeasure_real_mem`, `Matrix.basisMeasure_real_mem_and_mem`: the cases of one and of
  two columns.
* `Matrix.basisMeasure_real_union_subset_le`: disjoint sets of columns are negatively correlated.

## References

* R. Lyons, *Determinantal probability measures*, Publ. Math. IHÉS 98 (2003), 167–212, §5, (5.1)
  and Theorem 5.1, and the remark after Theorem 6.5.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §4.2 and Exercise 4.41.
-/

public section

open Finset MeasureTheory TauCeti

namespace Matrix

variable {m E : Type*} [Fintype m] [DecidableEq m]

/-- The Gram determinant `det (A_B A_Bᵀ)` of the columns in `B` is nonnegative. -/
private theorem det_submatrix_mul_transpose_nonneg (A : Matrix m E ℝ) (B : Finset E) :
    0 ≤ (A.submatrix id (fun e : B ↦ (e : E)) * (A.submatrix id (fun e : B ↦ (e : E)))ᵀ).det :=
  det_mul_transpose_nonneg _

/-- For a set `B` of as many columns as there are rows, the Gram determinant `det (A_B A_Bᵀ)` is
positive exactly when the columns in `B` are linearly independent. -/
private theorem det_submatrix_mul_transpose_pos_iff (A : Matrix m E ℝ) {B : Finset E}
    (hB : #B = Fintype.card m) :
    0 < (A.submatrix id (fun e : B ↦ (e : E)) *
        (A.submatrix id (fun e : B ↦ (e : E)))ᵀ).det ↔ LinearIndepOn ℝ A.col (B : Set E) := by
  classical
  let r : m ≃ B := Fintype.equivOfCardEq (by simp [hB])
  -- Index the columns in `B` by the rows: linear independence of the rows and of the columns of
  -- the resulting square matrix agree.
  set M : Matrix m m ℝ := A.submatrix id fun i ↦ (r i : E)
  have hM : A.submatrix id (fun e : B ↦ (e : E)) * (A.submatrix id (fun e : B ↦ (e : E)))ᵀ =
      M * Mᵀ := by
    rw [show M = (A.submatrix id fun e : B ↦ (e : E)).submatrix id r from rfl,
      transpose_submatrix (A.submatrix id fun e : B ↦ (e : E)), submatrix_mul_equiv,
      submatrix_id_id]
  rw [hM, det_mul_transpose_pos_iff, linearIndependent_row_iff_isUnit,
    ← linearIndependent_col_iff_isUnit]
  exact linearIndependent_equiv r (f := fun e : B ↦ A.col e)

section Def

variable [Finite E]

/-- The **determinantal measure on the bases of a real matrix** `A`: the measure on sets of columns
giving each set `B` of as many columns as there are rows the mass
`det (A_B A_Bᵀ) / ∑_{B'} det (A_{B'} A_{B'}ᵀ)`, where `A_B` consists of the columns of `A` in `B`.
The numerator is the square of the maximal minor of `A` on `B`
(`Matrix.plucker_sq_eq_det_mul_transpose`), and the denominator is `det (A Aᵀ)`. It is a
probability measure if the rows of `A` are linearly independent
(`Matrix.isProbabilityMeasure_basisMeasure`) and the zero measure otherwise. -/
noncomputable def basisMeasure (A : Matrix m E ℝ) : Measure (Finset E) :=
  finiteBoltzmannMeasure (Set.toFinite {B : Finset E | #B = Fintype.card m}) fun B ↦
    (A.submatrix id (fun e : B ↦ (e : E)) * (A.submatrix id (fun e : B ↦ (e : E)))ᵀ).det

/-- The determinantal measure is the finite Boltzmann measure of the sets of as many columns as
there are rows, for the weight `det (A_B A_Bᵀ)`. -/
theorem basisMeasure_def (A : Matrix m E ℝ) :
    A.basisMeasure =
      finiteBoltzmannMeasure (Set.toFinite {B : Finset E | #B = Fintype.card m}) fun B ↦
        (A.submatrix id (fun e : B ↦ (e : E)) * (A.submatrix id (fun e : B ↦ (e : E)))ᵀ).det :=
  (rfl)

/-- The determinantal measure of a real matrix is a finite measure. -/
instance isFiniteMeasure_basisMeasure (A : Matrix m E ℝ) : IsFiniteMeasure A.basisMeasure := by
  rw [basisMeasure_def]
  infer_instance

/-- Under the determinantal measure, a random set of columns has as many elements as there are
rows. -/
theorem ae_basisMeasure_card_eq (A : Matrix m E ℝ) :
    ∀ᵐ B ∂A.basisMeasure, #B = Fintype.card m := by
  rw [basisMeasure_def]
  exact finiteBoltzmannMeasure_compl_eq_zero _ _

/-- A set of columns whose number is not that of the rows has probability `0`. -/
@[simp]
theorem basisMeasure_real_singleton_of_card_ne (A : Matrix m E ℝ) {B : Finset E}
    (hB : #B ≠ Fintype.card m) : A.basisMeasure.real {B} = 0 := by
  rw [measureReal_def, measure_mono_null (Set.singleton_subset_iff.2 hB)
    A.ae_basisMeasure_card_eq, ENNReal.toReal_zero]

end Def

variable [Fintype E]

omit [DecidableEq m] in
/-- The sets of as many columns as there are rows, as a finite set. -/
private theorem toFinset_setOf_card_eq :
    (Set.toFinite {B : Finset E | #B = Fintype.card m}).toFinset =
      powersetCard (Fintype.card m) univ := by
  ext B
  simp

/-- The determinantal measure is the sum over the sets `B` of as many columns as there are rows of
the Dirac masses at `B`, weighted by `det (A_B A_Bᵀ) / det (A Aᵀ)`. -/
theorem basisMeasure_eq_sum (A : Matrix m E ℝ) :
    A.basisMeasure = ∑ B ∈ powersetCard (Fintype.card m) univ,
      ENNReal.ofReal ((A.submatrix id (fun e : B ↦ (e : E)) *
        (A.submatrix id (fun e : B ↦ (e : E)))ᵀ).det / (A * Aᵀ).det) • Measure.dirac B := by
  rw [basisMeasure_def, finiteBoltzmannMeasure_def, toFinset_setOf_card_eq,
    ← det_mul_transpose_eq_sum_powersetCard]

/-- **The expectation under the determinantal measure**: the integral of a function `f` of sets of
columns is `∑_B (det (A_B A_Bᵀ) / det (A Aᵀ)) • f B`, the sum running over the sets `B` of as many
columns as there are rows. -/
theorem integral_basisMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (A : Matrix m E ℝ) (f : Finset E → F) :
    ∫ B, f B ∂A.basisMeasure = ∑ B ∈ powersetCard (Fintype.card m) univ,
      ((A.submatrix id (fun e : B ↦ (e : E)) *
        (A.submatrix id (fun e : B ↦ (e : E)))ᵀ).det / (A * Aᵀ).det) • f B := by
  rw [basisMeasure_def, integral_finiteBoltzmannMeasure _ fun B _ ↦
    A.det_submatrix_mul_transpose_nonneg B, toFinset_setOf_card_eq,
    ← det_mul_transpose_eq_sum_powersetCard]

/-- A set `B` of as many columns as there are rows has probability `det (A_B A_Bᵀ) / det (A Aᵀ)`
under the determinantal measure. -/
theorem basisMeasure_real_singleton (A : Matrix m E ℝ) {B : Finset E}
    (hB : #B = Fintype.card m) :
    A.basisMeasure.real {B} = (A.submatrix id (fun e : B ↦ (e : E)) *
      (A.submatrix id (fun e : B ↦ (e : E)))ᵀ).det / (A * Aᵀ).det := by
  rw [measureReal_def, basisMeasure_def, finiteBoltzmannMeasure_singleton _ _ (by exact hB),
    toFinset_setOf_card_eq, ← det_mul_transpose_eq_sum_powersetCard, ENNReal.toReal_ofReal]
  exact div_nonneg (A.det_submatrix_mul_transpose_nonneg B) (det_mul_transpose_nonneg A)

section Finite

omit [Fintype E]
variable [Finite E]

/-- **The determinantal measure charges exactly the bases**: a set of columns has positive
probability exactly when it has as many elements as there are rows and the columns in it are
linearly independent. -/
theorem basisMeasure_real_singleton_pos_iff (A : Matrix m E ℝ) {B : Finset E} :
    0 < A.basisMeasure.real {B} ↔
      #B = Fintype.card m ∧ LinearIndepOn ℝ A.col (B : Set E) := by
  cases nonempty_fintype E
  by_cases hB : #B = Fintype.card m
  · have hle : (A.submatrix id (fun e : B ↦ (e : E)) *
        (A.submatrix id (fun e : B ↦ (e : E)))ᵀ).det ≤ (A * Aᵀ).det := by
      rw [det_mul_transpose_eq_sum_powersetCard A]
      exact single_le_sum (fun B' _ ↦ A.det_submatrix_mul_transpose_nonneg B')
        (mem_powersetCard.2 ⟨subset_univ B, hB⟩)
    rw [basisMeasure_real_singleton A hB, ← A.det_submatrix_mul_transpose_pos_iff hB]
    refine ⟨fun h ↦ ⟨hB, ?_⟩, fun h ↦ div_pos h.2 (h.2.trans_le hle)⟩
    exact (A.det_submatrix_mul_transpose_nonneg B).lt_of_ne' (div_ne_zero_iff.1 h.ne').1
  · simp [hB]

/-- Under the determinantal measure, the random columns are linearly independent. -/
theorem ae_basisMeasure_linearIndepOn (A : Matrix m E ℝ) :
    ∀ᵐ (B : Finset E) ∂A.basisMeasure, LinearIndepOn ℝ A.col (B : Set E) := by
  refine (ae_iff_of_countable).2 fun B hB ↦ (A.basisMeasure_real_singleton_pos_iff.1 ?_).2
  exact ENNReal.toReal_pos hB (measure_ne_top _ _)

/-- If the rows of `A` are linearly independent, the determinantal measure of `A` is a probability
measure. -/
theorem isProbabilityMeasure_basisMeasure {A : Matrix m E ℝ} (hA : LinearIndependent ℝ A.row) :
    IsProbabilityMeasure A.basisMeasure := by
  cases nonempty_fintype E
  rw [basisMeasure_def]
  refine isProbabilityMeasure_finiteBoltzmannMeasure _
    (fun B _ ↦ A.det_submatrix_mul_transpose_nonneg B) ?_
  rw [toFinset_setOf_card_eq, ← det_mul_transpose_eq_sum_powersetCard]
  exact det_mul_transpose_pos_iff.2 hA

/-- The determinantal measure of `A` is the zero measure exactly when the rows of `A` are linearly
dependent. -/
@[simp]
theorem basisMeasure_eq_zero_iff {A : Matrix m E ℝ} :
    A.basisMeasure = 0 ↔ ¬LinearIndependent ℝ A.row := by
  cases nonempty_fintype E
  refine ⟨fun h hA ↦ ?_, fun hA ↦ ?_⟩
  · have := isProbabilityMeasure_basisMeasure hA
    exact IsProbabilityMeasure.ne_zero A.basisMeasure h
  · rw [← det_mul_transpose_ne_zero_iff, not_not] at hA
    simp [basisMeasure_eq_sum, hA]

end Finite

section DecidableEq

variable [DecidableEq E]

/-- **The determinantal formula in generating form.** If the rows of `A` are linearly independent,
then for every set `S` of columns and every `x : E → ℝ` the expectation of
`∏_{e ∈ S} ([e ∈ B] + x_e)` over the random basis `B` is the principal minor on `S` of
`Q + diag x`, where `Q = Aᵀ (A Aᵀ)⁻¹ A` is the orthogonal projection onto the row space of `A`. -/
theorem integral_basisMeasure_prod_add_eq_det {A : Matrix m E ℝ}
    (hA : LinearIndependent ℝ A.row) (S : Finset E) (x : E → ℝ) :
    ∫ B, ∏ e ∈ S, ((if e ∈ B then 1 else 0) + x e) ∂A.basisMeasure =
      ((Aᵀ * (A * Aᵀ)⁻¹ * A + diagonal x).submatrix
        (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))).det := by
  simp_rw [integral_basisMeasure, smul_eq_mul, div_mul_eq_mul_div, ← sum_div,
    sum_powersetCard_det_mul_prod_eq]
  exact mul_div_cancel_left₀ _ (det_mul_transpose_ne_zero_iff.2 hA)

/-- **The determinantal formula.** If the rows of `A` are linearly independent, the probability that
the random basis contains a set `S` of columns is the principal minor on `S` of the orthogonal
projection `Aᵀ (A Aᵀ)⁻¹ A` onto the row space of `A`. -/
theorem basisMeasure_real_subset_eq_det {A : Matrix m E ℝ} (hA : LinearIndependent ℝ A.row)
    (S : Finset E) :
    A.basisMeasure.real {B | S ⊆ B} =
      ((Aᵀ * (A * Aᵀ)⁻¹ * A).submatrix (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))).det := by
  have h := integral_basisMeasure_prod_add_eq_det hA S 0
  rw [diagonal_zero', add_zero] at h
  rw [← h, ← integral_indicator_one (Set.toFinite _).measurableSet]
  refine integral_congr_ae (.of_forall fun B ↦ ?_)
  simp [Set.indicator_apply, prod_boole, subset_iff]

/-- If the rows of `A` are linearly independent, the probability that the random basis avoids a set
`S` of columns is the principal minor on `S` of `1 - Aᵀ (A Aᵀ)⁻¹ A`, the orthogonal projection onto
the kernel of `A`. -/
theorem basisMeasure_real_disjoint_eq_det {A : Matrix m E ℝ} (hA : LinearIndependent ℝ A.row)
    (S : Finset E) :
    A.basisMeasure.real {B | Disjoint S B} =
      ((1 - Aᵀ * (A * Aᵀ)⁻¹ * A).submatrix (fun e : S ↦ (e : E)) (fun e : S ↦ (e : E))).det := by
  have h := integral_basisMeasure_prod_add_eq_det hA S fun _ ↦ -1
  have hneg : Aᵀ * (A * Aᵀ)⁻¹ * A + diagonal (fun _ ↦ -1) = -(1 - Aᵀ * (A * Aᵀ)⁻¹ * A) := by
    rw [neg_sub, sub_eq_add_neg, ← diagonal_one, diagonal_neg]
  rw [hneg, submatrix_neg, Pi.neg_apply, Pi.neg_apply, det_neg, Fintype.card_coe] at h
  have hsq : ((-1 : ℝ) ^ #S) * (-1) ^ #S = 1 := by rw [← mul_pow]; simp
  rw [← one_mul (det _), ← hsq, mul_assoc, ← h, ← integral_const_mul,
    ← integral_indicator_one (Set.toFinite _).measurableSet]
  refine integral_congr_ae (.of_forall fun B ↦ ?_)
  -- Both sides are the product over `e ∈ S` of `[e ∉ B]`.
  dsimp only
  rw [← prod_const, ← prod_mul_distrib, prod_congr rfl fun e _ ↦
    show (-1 : ℝ) * ((if e ∈ B then 1 else 0) + -1) = if e ∉ B then 1 else 0 by
      split_ifs <;> simp_all]
  rw [prod_boole]
  simp [Set.indicator_apply, disjoint_left]

end DecidableEq

/-- **The probability of one column**: the random basis contains `e` with probability `Q e e`, where
`Q = Aᵀ (A Aᵀ)⁻¹ A`. No hypothesis on `A` is needed: when its rows are linearly dependent both
sides are `0`. -/
theorem basisMeasure_real_mem (A : Matrix m E ℝ) (e : E) :
    A.basisMeasure.real {B | e ∈ B} = (Aᵀ * (A * Aᵀ)⁻¹ * A) e e := by
  classical
  by_cases hA : LinearIndependent ℝ A.row
  · simpa using basisMeasure_real_subset_eq_det hA {e}
  · have h0 := hA
    rw [← det_mul_transpose_ne_zero_iff, not_not] at h0
    simp [basisMeasure_eq_zero_iff.2 hA, nonsing_inv_apply_not_isUnit, h0]

/-- The matrix `Q = Aᵀ (A Aᵀ)⁻¹ A` is positive semidefinite. -/
private theorem posSemidef_transpose_mul_inv_mul (A : Matrix m E ℝ) :
    (Aᵀ * (A * Aᵀ)⁻¹ * A).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (posSemidef_self_mul_conjTranspose A).inv.conjTranspose_mul_mul_same A

/-- **The probability of two columns**: for `e ≠ f`,
`P(e, f ∈ B) = P(e ∈ B) P(f ∈ B) - (Q e f)²`, where `Q = Aᵀ (A Aᵀ)⁻¹ A`. No hypothesis on `A` is
needed: when its rows are linearly dependent both sides are `0`. -/
theorem basisMeasure_real_mem_and_mem (A : Matrix m E ℝ) {e f : E} (hef : e ≠ f) :
    A.basisMeasure.real {B | e ∈ B ∧ f ∈ B} =
      A.basisMeasure.real {B | e ∈ B} * A.basisMeasure.real {B | f ∈ B} -
        (Aᵀ * (A * Aᵀ)⁻¹ * A) e f ^ 2 := by
  classical
  by_cases hA : LinearIndependent ℝ A.row
  · have hsymm := A.posSemidef_transpose_mul_inv_mul.isHermitian.apply f e
    rw [star_trivial] at hsymm
    let g : Fin 2 ≃ ({e, f} : Finset E) :=
      Equiv.ofBijective ![⟨e, by simp⟩, ⟨f, by simp⟩]
        ⟨fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all [eq_comm], fun ⟨d, hd⟩ ↦ by
          rcases mem_insert.1 hd with rfl | hd
          · exact ⟨0, rfl⟩
          · exact ⟨1, Subtype.ext (mem_singleton.1 hd).symm⟩⟩
    have hg₀ : (g 0 : E) = e := rfl
    have hg₁ : (g 1 : E) = f := rfl
    have h := basisMeasure_real_subset_eq_det hA {e, f}
    rw [← det_submatrix_equiv_self g, det_fin_two] at h
    simp only [insert_subset_iff, singleton_subset_iff, submatrix_apply, hg₀, hg₁, ← hsymm] at h
    rw [h, basisMeasure_real_mem, basisMeasure_real_mem, sq]
  · have h0 := hA
    rw [← det_mul_transpose_ne_zero_iff, not_not] at h0
    simp [basisMeasure_eq_zero_iff.2 hA, nonsing_inv_apply_not_isUnit, h0]

omit [Fintype E] in
/-- **Negative correlation of disjoint sets of columns.** For disjoint sets `S₁` and `S₂` of columns
of any real matrix, the probability that the random basis contains `S₁ ∪ S₂` is at most the product
of the probabilities that it contains `S₁` and that it contains `S₂`. -/
theorem basisMeasure_real_union_subset_le [Finite E] [DecidableEq E] (A : Matrix m E ℝ)
    {S₁ S₂ : Finset E} (h : Disjoint S₁ S₂) :
    A.basisMeasure.real {B | S₁ ∪ S₂ ⊆ B} ≤
      A.basisMeasure.real {B | S₁ ⊆ B} * A.basisMeasure.real {B | S₂ ⊆ B} := by
  cases nonempty_fintype E
  by_cases hA : LinearIndependent ℝ A.row
  · simp only [basisMeasure_real_subset_eq_det hA]
    -- `convert` reconciles the two `Fintype` instances on `S₁`, `S₂` and `S₁ ∪ S₂`.
    convert A.posSemidef_transpose_mul_inv_mul.det_toBlock_le_mul (p := (· ∈ S₁)) (q := (· ∈ S₂))
      (r := (· ∈ S₁ ∪ S₂)) (fun _ h₁ h₂ ↦ disjoint_left.1 h h₁ h₂) fun _ ↦ mem_union
  · simp [basisMeasure_eq_zero_iff.2 hA]

end Matrix
