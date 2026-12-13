/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Fin.InsertNth
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Matrix.Determinant.DesnanotJacobi

/-!
# The Fekete–Schoenberg criterion

A real matrix has all minors of order at most `k` positive as soon as its solid minors of order at
most `k`, those with consecutive rows and consecutive columns, are positive
(`Matrix.fekete_schoenberg`). With `k = n` this is Fekete's criterion for total positivity.

## Main definitions

* `Fin.intervalIndex i₀ h`: the `m` consecutive indices `i₀, …, i₀ + m - 1` of `Fin n`.

## Main statements

* `Matrix.det_submatrix_succAbove_mul_det_eq_add`: for an `(m + 2) × (m + 1)` matrix `N` and rows
  `a < b < c`, `N_b N'_{ac} = N_a N'_{bc} + N_c N'_{ab}`, where `N_x` deletes the row `x` and
  `N'_{xy}` deletes the rows `x, y` and the last column.
* `Matrix.fekete_schoenberg`: all minors of order at most `k` are positive if and only if all
  solid minors of order at most `k` are.

## Implementation notes

The three-term identity is the Desnanot–Jacobi identity `Matrix.det_mul_det_submatrix_eq_sub` for
`N` with the unit column at row `b` appended. The criterion is proved by induction on the order
`m`. A minor of order `m` whose rows `α` are not consecutive has a row `p ∉ α` between two rows of
`α`; the three-term identity for the rows `α ∪ {p}`, with `a`, `c` the first and last rows and `b`
the row `p`, writes it through two minors of order `m` with smaller spread `α_last - α_first` and
three minors of order `m - 1`. Induction on the spread thus reduces a minor to minors with
consecutive rows and the same columns, first for consecutive columns and then, for the transpose,
for arbitrary columns.

## References

* P. N. Choudhury, *Characterizing total positivity: single vector tests via linear
  complementarity, sign non-reversal, and variation diminution*, Bull. London Math. Soc. 54 (2022);
  arXiv:2103.05624, Theorem 2.3 (Fekete 1912, Schoenberg 1955).
-/

public section

namespace Fin

/-- The `m` consecutive indices `i₀, i₀ + 1, …, i₀ + m - 1` of `Fin n`. -/
@[expose] def intervalIndex {m n : ℕ} (i₀ : ℕ) (h : i₀ + m ≤ n) : Fin m → Fin n :=
  fun r ↦ Fin.castLE h (Fin.natAdd i₀ r)

@[simp]
theorem val_intervalIndex {m n : ℕ} (i₀ : ℕ) (h : i₀ + m ≤ n) (r : Fin m) :
    (intervalIndex i₀ h r : ℕ) = i₀ + r :=
  rfl

theorem strictMono_intervalIndex {m n : ℕ} (i₀ : ℕ) (h : i₀ + m ≤ n) :
    StrictMono (intervalIndex i₀ h) := fun a b hab ↦ by
  simp only [Fin.lt_def, val_intervalIndex] at hab ⊢
  omega

end Fin

namespace Matrix

variable {R : Type*} [CommRing R]

/-- Expansion along a last column that is the unit vector at row `r`. -/
private theorem det_eq_neg_one_pow_mul_of_last_column {k : ℕ}
    (C : Matrix (Fin (k + 1)) (Fin (k + 1)) R) (r : Fin (k + 1))
    (hC : ∀ i, C i (Fin.last k) = if i = r then 1 else 0) :
    C.det = (-1) ^ ((r : ℕ) + k) * (C.submatrix r.succAbove Fin.castSucc).det := by
  rw [det_succ_column C (Fin.last k), Finset.sum_eq_single r]
  · simp [hC]
  · intro i _ hi
    simp [hC, hi]
  · simp

/-- The square matrix obtained from an `(m + 2) × (m + 1)` matrix `N` by appending the unit column
at row `b`. -/
private def appendUnitColumn {m : ℕ} (N : Matrix (Fin (m + 2)) (Fin (m + 1)) R) (b : Fin (m + 2)) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  of fun i j ↦ Fin.lastCases (if i = b then 1 else 0) (fun j ↦ N i j) j

private theorem appendUnitColumn_submatrix_castSucc {m : ℕ}
    (N : Matrix (Fin (m + 2)) (Fin (m + 1)) R) (b x : Fin (m + 2)) :
    (appendUnitColumn N b).submatrix x.succAbove Fin.castSucc = N.submatrix x.succAbove id := by
  ext i j
  simp [appendUnitColumn]

/-- Deleting the row `x ≠ b` and the column `m` from `N` with the unit column at `b` appended,
and expanding along the unit column. -/
private theorem det_appendUnitColumn_submatrix {m : ℕ} (N : Matrix (Fin (m + 2)) (Fin (m + 1)) R)
    {b x : Fin (m + 2)} {r : Fin (m + 1)} (hr : x.succAbove r = b) :
    ((appendUnitColumn N b).submatrix x.succAbove (Fin.last m).castSucc.succAbove).det =
      (-1) ^ ((r : ℕ) + m) * (N.submatrix (x.succAbove ∘ r.succAbove) Fin.castSucc).det := by
  rw [det_eq_neg_one_pow_mul_of_last_column _ r fun i ↦ ?_]
  · congr 2
    ext i j
    simp [appendUnitColumn]
  · by_cases h : i = r
    · subst h
      simp [appendUnitColumn, hr]
    · have : x.succAbove i ≠ b := fun h' ↦ h (Fin.succAbove_right_injective (h'.trans hr.symm))
      simp [appendUnitColumn, h, this]

/-- **A three-term identity** for an `(m + 2) × (m + 1)` matrix `N` and rows `a < b < c`: with
`N_x` the minor without the row `x` and `N'_{xy}` the minor without the rows `x, y` and the last
column, `N_b N'_{ac} = N_a N'_{bc} + N_c N'_{ab}`. -/
theorem det_submatrix_succAbove_mul_det_eq_add {m : ℕ}
    (N : Matrix (Fin (m + 2)) (Fin (m + 1)) R) {a b c : Fin (m + 2)} (hab : a < b) (hbc : b < c) :
    (N.submatrix b.succAbove id).det *
        (N.submatrix (c.succAbove ∘ (a.castPred (Fin.ne_last_of_lt (hab.trans hbc))).succAbove)
          Fin.castSucc).det =
      (N.submatrix a.succAbove id).det *
          (N.submatrix (c.succAbove ∘ (b.castPred (Fin.ne_last_of_lt hbc)).succAbove)
            Fin.castSucc).det +
        (N.submatrix c.succAbove id).det *
          (N.submatrix (a.succAbove ∘ (b.pred (Fin.ne_zero_of_lt hab)).succAbove)
            Fin.castSucc).det := by
  -- append to `N` the unit column at row `b`
  set B := appendUnitColumn N b
  have hdj := det_mul_det_submatrix_eq_sub B (hab.trans hbc)
    (Fin.castSucc_lt_last (Fin.last m))
  have hb0 : (b : ℕ) ≠ 0 := by have : (a : ℕ) < b := hab; omega
  -- the minors of `B` in terms of those of `N`
  have h1 : B.det = (-1) ^ ((b : ℕ) + (m + 1)) * (N.submatrix b.succAbove id).det := by
    rw [det_eq_neg_one_pow_mul_of_last_column B b (fun i ↦ by simp [B, appendUnitColumn]),
      appendUnitColumn_submatrix_castSucc]
  have h2 : B.submatrix (c.succAbove ∘ (a.castPred (Fin.ne_last_of_lt (hab.trans hbc))).succAbove)
      ((Fin.last (m + 1)).succAbove ∘ ((Fin.last m).castSucc.castPred
        (Fin.ne_last_of_lt (Fin.castSucc_lt_last (Fin.last m)))).succAbove) =
      N.submatrix (c.succAbove ∘ (a.castPred (Fin.ne_last_of_lt (hab.trans hbc))).succAbove)
        Fin.castSucc := by
    ext i j
    simp [B, appendUnitColumn]
  have h3 (x : Fin (m + 2)) : B.submatrix x.succAbove (Fin.last (m + 1)).succAbove =
      N.submatrix x.succAbove id := by
    rw [Fin.succAbove_last, appendUnitColumn_submatrix_castSucc]
  have h4 := det_appendUnitColumn_submatrix N (Fin.succAbove_pred_of_lt a b hab)
  have h5 := det_appendUnitColumn_submatrix N (Fin.succAbove_castPred_of_lt c b hbc)
  rw [h1, h2, h3, h3, h4, h5] at hdj
  have hp : ((b.pred (Fin.ne_zero_of_lt hab) : Fin (m + 1)) : ℕ) + m + 2 = (b : ℕ) + (m + 1) := by
    simp only [Fin.val_pred]
    omega
  have hc : ((b.castPred (Fin.ne_last_of_lt hbc) : Fin (m + 1)) : ℕ) + m =
      ((b.pred (Fin.ne_zero_of_lt hab) : Fin (m + 1)) : ℕ) + m + 1 := by
    simp only [Fin.val_pred, Fin.coe_castPred]
    omega
  rw [← hp, pow_add, hc] at hdj
  rcases neg_one_pow_eq_or R ((b.pred (Fin.ne_zero_of_lt hab) : ℕ) + m) with he | he <;>
    simp only [pow_succ, pow_zero, he] at hdj <;>
    first | linear_combination hdj | linear_combination (-1 : R) * hdj

/-- A strictly increasing tuple that is not a run of consecutive indices has a gap. -/
private theorem exists_gap {m n : ℕ} {rows : Fin (m + 1) → Fin n} (hrows : StrictMono rows)
    (h : ¬∀ i : Fin (m + 1), (rows i : ℕ) = rows 0 + i) :
    ∃ i : Fin m, (rows i.castSucc : ℕ) + 1 < rows i.succ := by
  by_contra! hgap
  refine h fun i ↦ ?_
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    have h1 := hgap i
    have h2 : (rows i.castSucc : ℕ) < rows i.succ := hrows Fin.castSucc_lt_succ
    simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
    omega

/-- A run of consecutive indices is a `Fin.intervalIndex`. -/
private theorem eq_intervalIndex {m n : ℕ} {rows : Fin (m + 1) → Fin n}
    (h : ∀ i : Fin (m + 1), (rows i : ℕ) = rows 0 + i) :
    ∃ hr : (rows 0 : ℕ) + (m + 1) ≤ n, rows = Fin.intervalIndex (rows 0) hr := by
  have hl := h (Fin.last m)
  refine ⟨by have := (rows (Fin.last m)).is_lt; simp at hl; omega, funext fun i ↦ ?_⟩
  ext
  simp [h i]

variable {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)

/-- **Step of Fekete's criterion.** Fix strictly increasing columns `cols` of length `m + 1`. If all
minors of order `m` are positive and the minors on `cols` with consecutive rows are positive, then
all minors on `cols` are positive. Induction on the spread of the rows, with the three-term
identity `det_submatrix_succAbove_mul_det_eq_add`. -/
private theorem det_submatrix_pos_of_intervalIndex {m : ℕ} {cols : Fin (m + 1) → Fin n}
    (hcols : StrictMono cols)
    (hprev : ∀ ⦃rows cols' : Fin m → Fin n⦄, StrictMono rows → StrictMono cols' →
      0 < (A.submatrix rows cols').det)
    (hcons : ∀ i₀ (hi : i₀ + (m + 1) ≤ n), 0 < (A.submatrix (Fin.intervalIndex i₀ hi) cols).det)
    {rows : Fin (m + 1) → Fin n} (hrows : StrictMono rows) : 0 < (A.submatrix rows cols).det := by
  induction hs : (rows (Fin.last m) : ℕ) - rows 0 using Nat.strong_induction_on generalizing rows
    with | _ s ih => ?_
  by_cases hc : ∀ i : Fin (m + 1), (rows i : ℕ) = rows 0 + i
  · obtain ⟨hr, hr'⟩ := eq_intervalIndex hc
    rw [hr']
    exact hcons _ hr
  obtain ⟨i, hi⟩ := exists_gap hrows hc
  -- insert the missing row `p = rows i + 1` at position `b = i + 1`
  set p : Fin n := ⟨rows i.castSucc + 1, by have := (rows i.succ).is_lt; omega⟩ with hp
  set b : Fin (m + 2) := i.castSucc.succ with hb
  set γ := Fin.insertNth b (α := fun _ ↦ Fin n) p rows with hγ_def
  have hγ : StrictMono γ := Fin.strictMono_insertNth hrows i p (by simp [Fin.lt_def, hp])
    (by simp [Fin.lt_def, hp]; omega)
  have h0b : (0 : Fin (m + 2)) < b := Fin.succ_pos _
  have hbc : b < Fin.last (m + 1) := by simp [Fin.lt_def, hb]
  have key := det_submatrix_succAbove_mul_det_eq_add (A.submatrix γ cols) h0b hbc
  simp only [submatrix_submatrix, Function.comp_id] at key
  have hγb : γ ∘ b.succAbove = rows := funext fun j ↦ by simp [hγ_def]
  have hγ0 : γ 0 = rows 0 := by
    rw [hγ_def, Fin.insertNth_apply_below h0b]
    rfl
  have hγL : γ (Fin.last (m + 1)) = rows (Fin.last m) := by
    have := congrFun hγb (Fin.last m)
    rwa [Function.comp_apply, Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def, hb]),
      Fin.succ_last] at this
  have h01 : (rows 0 : ℕ) < γ 1 := by rw [← hγ0]; exact hγ (by simp)
  have h1L : (γ 1 : ℕ) ≤ rows (Fin.last m) := by rw [← hγL]; exact hγ.monotone (Fin.le_last _)
  have hcL : (γ (Fin.last m).castSucc : ℕ) < rows (Fin.last m) := by
    rw [← hγL]; exact hγ (Fin.castSucc_lt_last _)
  have h0c : (rows 0 : ℕ) ≤ γ (Fin.last m).castSucc := by
    rw [← hγ0]; exact hγ.monotone (Fin.zero_le _)
  -- the two minors of order `m + 1` have smaller spread, the three of order `m` are positive
  have hNa := ih _ (by simp; omega) (hγ.comp (Fin.strictMono_succAbove 0)) rfl
  have hNc := ih _ (by simp; omega) (hγ.comp (Fin.strictMono_succAbove (Fin.last (m + 1)))) rfl
  have hP {f : Fin m → Fin (m + 2)} (hf : StrictMono f) : 0 < (A.submatrix (γ ∘ f)
      (cols ∘ Fin.castSucc)).det := hprev (hγ.comp hf) (hcols.comp Fin.strictMono_castSucc)
  rw [hγb] at key
  have hac := hP ((Fin.strictMono_succAbove (Fin.last (m + 1))).comp
    (Fin.strictMono_succAbove ((0 : Fin (m + 2)).castPred (Fin.ne_last_of_lt (h0b.trans hbc)))))
  refine (pos_iff_pos_of_mul_pos ?_).2 hac
  rw [key]
  exact add_pos (mul_pos hNa (hP ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _))))
    (mul_pos hNc (hP ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _))))

/-- **Fekete–Schoenberg**: every minor of order at most `k` is positive if and only if every solid
minor (consecutive rows and consecutive columns) of order at most `k` is positive. -/
theorem fekete_schoenberg (k : ℕ) :
    (∀ ⦃m : ℕ⦄, m ≤ k → ∀ ⦃rows cols : Fin m → Fin n⦄, StrictMono rows → StrictMono cols →
      0 < (A.submatrix rows cols).det) ↔
    (∀ ⦃m : ℕ⦄, m ≤ k → ∀ (i₀ j₀ : ℕ) (hi : i₀ + m ≤ n) (hj : j₀ + m ≤ n),
      0 < (A.submatrix (Fin.intervalIndex i₀ hi) (Fin.intervalIndex j₀ hj)).det) := by
  refine ⟨fun h m hm i₀ j₀ hi hj ↦ h hm (Fin.strictMono_intervalIndex _ _)
    (Fin.strictMono_intervalIndex _ _), fun h m hm ↦ ?_⟩
  induction m with
  | zero => exact fun rows cols _ _ ↦ by simp
  | succ m ih =>
    have hprev := ih (by omega)
    -- Step 1: the minors with consecutive columns, by induction on the spread of the rows
    have h1 (j₀ : ℕ) (hj : j₀ + (m + 1) ≤ n) {rows : Fin (m + 1) → Fin n}
        (hrows : StrictMono rows) :
        0 < (A.submatrix rows (Fin.intervalIndex j₀ hj)).det :=
      det_submatrix_pos_of_intervalIndex A (Fin.strictMono_intervalIndex _ _) hprev
        (fun i₀ hi ↦ h hm i₀ j₀ hi hj) hrows
    -- Step 2: all minors, by the same induction on the spread of the columns, for `Aᵀ`
    intro rows cols hrows hcols
    have := det_submatrix_pos_of_intervalIndex Aᵀ hrows
      (fun r c hr hc ↦ by rw [← transpose_submatrix, det_transpose]; exact hprev hc hr)
      (fun j₀ hj ↦ by rw [← transpose_submatrix, det_transpose]; exact h1 j₀ hj hrows) hcols
    rwa [← transpose_submatrix, det_transpose] at this

end Matrix
