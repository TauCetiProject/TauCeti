/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Young.Alcove
public import TauCeti.Combinatorics.Young.ColumnDiagram
public import TauCeti.Combinatorics.Young.Rect.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Combinatorics.Young.StandardTableau.Skew.Chain

/-!
# Wenzl dimensions of Young diagrams

The sine product giving the numerator of the Hecke path weights is positive throughout
the Young alcove and unchanged by removing full columns. Among one-box extensions of
height at most `k`, precisely the forbidden extensions have zero weight. This last test
is local to an admissible predecessor, since sine changes sign beyond the first wall.

We use the dimension formula of H. Wenzl, *Hecke algebras of type A_n and subfactors*,
Invent. Math. 92 (1988), 349–383, §3, with zero-based row indices.
-/

public section

open Finset Real

namespace YoungDiagram

variable {μ ν : YoungDiagram} {k l : ℕ}

/-- Wenzl's dimension at level parameter `l`, using the first `k` rows, padded by zeros.
The path model uses this product for `k < l` and diagrams of height at most `k`. -/
noncomputable def wenzlDimension (μ : YoungDiagram) (k l : ℕ) : ℝ :=
  ∏ j ∈ range k, ∏ i ∈ range j,
    sin (((μ.rowLen i - μ.rowLen j + (j - i) : ℕ) : ℝ) * π / l) /
      sin (((j - i : ℕ) : ℝ) * π / l)

/-- The sine product over pairs of rows in increasing order. -/
theorem wenzlDimension_def (μ : YoungDiagram) (k l : ℕ) :
    μ.wenzlDimension k l = ∏ j ∈ range k, ∏ i ∈ range j,
      sin (((μ.rowLen i - μ.rowLen j + (j - i) : ℕ) : ℝ) * π / l) /
        sin (((j - i : ℕ) : ℝ) * π / l) :=
  (rfl)

/-- Adding determinant columns leaves the dimension unchanged. -/
theorem wenzlDimension_eq_of_rowLen_eq_add {d : ℕ}
    (h : ∀ i < k, ν.rowLen i = μ.rowLen i + d) (l : ℕ) :
    ν.wenzlDimension k l = μ.wenzlDimension k l := by
  rw [wenzlDimension_def, wenzlDimension_def]
  refine prod_congr rfl fun j hj ↦ prod_congr rfl fun i hi ↦ ?_
  have hjk := mem_range.mp hj
  rw [h i ((mem_range.mp hi).trans hjk), h j hjk, Nat.add_sub_add_right]

/-- Passing to the reduced label (discarding columns of height `k` in a diagram
with at most `k` rows) preserves Wenzl's dimension. -/
@[simp]
theorem wenzlDimension_columnDiagram_columnMultiplicity (μ : YoungDiagram) (k l : ℕ) :
    (columnDiagram k μ.columnMultiplicity).wenzlDimension k l = μ.wenzlDimension k l :=
  (wenzlDimension_eq_of_rowLen_eq_add (d := μ.rowLen (k - 1))
    (fun _ hi ↦ μ.rowLen_eq_rowLen_columnDiagram_add hi) l).symm

private theorem denominator_pos {i j : ℕ} (hij : i < j) (hjl : j < l) :
    0 < sin (((j - i : ℕ) : ℝ) * π / l) :=
  TauCeti.sin_mul_pi_div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_lt.mpr (by omega))

/-- The empty path has dimension one. -/
@[simp]
theorem wenzlDimension_bot (hkl : k ≤ l) : (⊥ : YoungDiagram).wenzlDimension k l = 1 := by
  rw [wenzlDimension_def]
  refine prod_eq_one fun j hj ↦ prod_eq_one fun i hi ↦ ?_
  simpa using div_self (denominator_pos (mem_range.mp hi) ((mem_range.mp hj).trans_le hkl)).ne'

/-- The dimension is strictly positive on the closed Young alcove. -/
theorem wenzlDimension_pos_of_rowLen_le (hkl : k ≤ l)
    (hwidth : μ.rowLen 0 ≤ μ.rowLen (k - 1) + (l - k)) :
    0 < μ.wenzlDimension k l := by
  rw [wenzlDimension_def]
  refine prod_pos fun j hj ↦ prod_pos fun i hi ↦ ?_
  have hij := mem_range.mp hi
  have hjk := mem_range.mp hj
  have hfirst := μ.rowLen_anti 0 i (Nat.zero_le _)
  have hlast := μ.rowLen_anti j (k - 1) (by omega)
  exact div_pos
    (TauCeti.sin_mul_pi_div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_lt.mpr (by omega)))
    (denominator_pos hij (hjk.trans_le hkl))

/-- Every admissible label has positive dimension. -/
theorem IsHeckeAdmissible.wenzlDimension_pos (hμ : μ.IsHeckeAdmissible k l) (hkl : k ≤ l) :
    0 < μ.wenzlDimension k l :=
  wenzlDimension_pos_of_rowLen_le hkl ((isHeckeAdmissible_iff μ k l).mp hμ).2

/-- The first wall beyond the allowed width has zero dimension. -/
theorem wenzlDimension_eq_zero_of_rowLen_eq (hkl : k ≤ l)
    (h : μ.rowLen 0 = μ.rowLen (k - 1) + (l - k) + 1) :
    μ.wenzlDimension k l = 0 := by
  have hk : 1 < k := by
    by_contra! hsmall
    rw [Nat.sub_eq_zero_of_le hsmall] at h
    omega
  rw [wenzlDimension_def]
  refine prod_eq_zero (mem_range.mpr (by omega : k - 1 < k)) ?_
  refine prod_eq_zero (mem_range.mpr (by omega : 0 < k - 1)) ?_
  have hgap : μ.rowLen 0 - μ.rowLen (k - 1) + (k - 1 - 0) = l := by omega
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hgap, mul_div_cancel_left₀ _ hl, sin_pi, zero_div]

/-- For an extension within the height bound, nonvanishing detects exactly the
admissible successors of an alcove diagram. -/
theorem IsHeckeAdmissible.wenzlDimension_addCell_ne_zero_iff
    (hμ : μ.IsHeckeAdmissible k l) (hkl : k ≤ l) {c : ℕ × ℕ} (hc : μ.IsAddable c)
    (ht : (μ.addCell c).colLen 0 ≤ k) :
    (μ.addCell c).wenzlDimension k l ≠ 0 ↔ (μ.addCell c).IsHeckeAdmissible k l := by
  refine ⟨fun hn ↦ ?_, fun h ↦ (h.wenzlDimension_pos hkl).ne'⟩
  rw [isHeckeAdmissible_iff, and_iff_right ht]
  by_contra! h
  apply hn
  apply wenzlDimension_eq_zero_of_rowLen_eq hkl
  have hwidth := ((isHeckeAdmissible_iff μ k l).mp hμ).2
  simp only [hc.rowLen_addCell] at h ⊢
  split_ifs at h ⊢ <;> omega

/-- The dimension of a single box is the fundamental dimension used to normalize
path weights at each step. -/
theorem wenzlDimension_rect_one_one (hk : 0 < k) (hkl : k ≤ l) (hl : 1 < l) :
    (rect 1 1).wenzlDimension k l = sin (k * π / l) / sin (π / l) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hs : 0 < sin (π / l) := TauCeti.sin_pi_div_pos (Nat.one_lt_cast.mpr hl)
    simp [wenzlDimension_def, div_self hs.ne']
  | succ j hj ih =>
    rw [wenzlDimension_def, prod_range_succ, ← wenzlDimension_def, ih (by omega)]
    rw [prod_eq_single_of_mem 0 (mem_range.mpr hj)]
    · have hs := TauCeti.sin_mul_pi_div_pos (Nat.cast_pos.mpr hj)
        (Nat.cast_lt.mpr (by omega : j < l))
      simp only [rowLen_rect, zero_lt_one, ↓reduceIte, ite_eq_right (not_lt.mpr hj), Nat.sub_zero]
      rw [add_comm 1 j, mul_comm, div_mul_div_cancel₀ hs.ne']
    · intro i hi hi0
      have hs := denominator_pos (mem_range.mp hi) (by omega : j < l)
      simp [rowLen_rect, not_lt.mpr hj, not_lt.mpr (by omega : 1 ≤ i), div_self hs.ne']

/-- The one-box Wenzl dimension is strictly positive when the rank is below the level. -/
theorem wenzlDimension_rect_one_one_pos (hkl : k < l) :
    0 < (rect 1 1).wenzlDimension k l := by
  apply wenzlDimension_pos_of_rowLen_le hkl.le
  simp only [rowLen_rect, zero_lt_one, ↓reduceIte]
  omega

end YoungDiagram

namespace TauCeti

open YoungDiagram

/-- The weight per path ending at `μ` for the unit-circle Hecke tower, obtained by
dividing its Wenzl dimension by the fundamental dimension to the power `μ.card`. -/
noncomputable def alcoveSchurWeight (k l : ℕ) (μ : YoungDiagram) : ℝ :=
  μ.wenzlDimension k l / (rect 1 1).wenzlDimension k l ^ μ.card

/-- The dimension quotient defining the normalized Schur weight. -/
theorem alcoveSchurWeight_def (k l : ℕ) (μ : YoungDiagram) :
    alcoveSchurWeight k l μ = μ.wenzlDimension k l / (rect 1 1).wenzlDimension k l ^ μ.card :=
  (rfl)

/-- The empty path has weight one. -/
@[simp] theorem alcoveSchurWeight_bot {k l : ℕ} (hkl : k ≤ l) :
    alcoveSchurWeight k l ⊥ = 1 := by
  simp [alcoveSchurWeight_def, wenzlDimension_bot hkl, YoungDiagram.card]

/-- The normalized Schur weights of admissible diagrams are strictly positive for `k < l`. -/
theorem alcoveSchurWeight_pos {k l : ℕ} (hkl : k < l) {μ : YoungDiagram}
    (hμ : μ.IsHeckeAdmissible k l) : 0 < alcoveSchurWeight k l μ := by
  rw [alcoveSchurWeight_def]
  exact div_pos (hμ.wenzlDimension_pos hkl.le) (pow_pos (wenzlDimension_rect_one_one_pos hkl) _)

end TauCeti

namespace TauCeti.StandardYoungTableau

open SkewStandardYoungTableau

/-- Within the height bound, a path stays in the alcove exactly when the endpoint
and every strict prefix have nonzero Wenzl dimension. Testing only the endpoint
would miss a path that crossed the wall and returned. -/
theorem isHeckeAdmissible_iff_wenzlDimension_ne_zero {μ : YoungDiagram}
    (T : StandardYoungTableau μ) {k l : ℕ} (ht : μ.colLen 0 ≤ k) (hkl : k ≤ l) :
    T.IsHeckeAdmissible k l ↔ μ.wenzlDimension k l ≠ 0 ∧
      ∀ i : Fin μ.card, (T.initialDiagram i).wenzlDimension k l ≠ 0 := by
  rw [isHeckeAdmissible_iff]
  refine ⟨fun h ↦ ⟨(h.1.wenzlDimension_pos hkl).ne',
    fun i ↦ ((h.2 i).wenzlDimension_pos hkl).ne'⟩, ?_⟩
  rintro ⟨hend, hprefix⟩
  -- The skew tableau API indexes the entire chain, including the endpoint, by naturals.
  let S := (botEquiv μ).symm T
  have hne (m : ℕ) : (S.initialDiagram m).wenzlDimension k l ≠ 0 := by
    by_cases hm : m < μ.card
    · exact (initialDiagram_botEquiv_symm T ⟨m, hm⟩).symm ▸ hprefix ⟨m, hm⟩
    rw [S.initialDiagram_eq_outer (by omega)]
    exact hend
  have hadm (m : ℕ) (hm : m ≤ μ.card - (⊥ : YoungDiagram).card) :
      (S.initialDiagram m).IsHeckeAdmissible k l := by
    induction m with
    | zero => simp
    | succ m ih =>
      let i : Fin (μ.card - (⊥ : YoungDiagram).card) := ⟨m, hm⟩
      have hstep := S.addCell_initialDiagram i
      have hheight := (YoungDiagram.colLen_le_of_le (S.initialDiagram_le (m + 1)) 0).trans ht
      rw [← hstep] at hheight ⊢
      apply ((ih (by omega)).wenzlDimension_addCell_ne_zero_iff hkl
        (S.isAddable_initialDiagram i) hheight).mp
      rw [hstep]
      exact hne _
  constructor
  · have h := hadm _ le_rfl
    rwa [S.initialDiagram_eq_outer le_rfl] at h
  · intro i
    rw [← initialDiagram_botEquiv_symm T i]
    have hbot : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
    exact hadm i (by rw [hbot, Nat.sub_zero]; exact i.isLt.le)

end TauCeti.StandardYoungTableau
