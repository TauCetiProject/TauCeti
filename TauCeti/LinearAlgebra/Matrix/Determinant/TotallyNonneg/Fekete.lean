/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Order.Interval.Set.Fin
import Mathlib.Order.Fin.InsertNth
import TauCeti.LinearAlgebra.Matrix.Determinant.DesnanotJacobi
import TauCeti.Order.Fin.Basic

/-!
# The Fekete–Schoenberg criterion

A rectangular matrix over a linearly ordered commutative ring has all minors of order at most `k`
positive as soon as its solid minors of order at most `k`, those with consecutive rows and
consecutive columns (`Fin.intervalIndex`), are positive (`Matrix.fekete_schoenberg`). For an
`n × n` matrix and `k = n` this is Fekete's criterion for total positivity.

## Main statements

* `Matrix.fekete_schoenberg`: all minors of order at most `k` are positive if and only if all
  solid minors of order at most `k` are.

## Implementation notes

The criterion is proved by induction on the order `m`. A minor of order `m` whose rows `α` are not
consecutive has a row `p ∉ α` between two rows of `α`. The three-term identity
`Matrix.det_submatrix_succAbove_mul_det_eq_add` for the rows `α ∪ {p}`, with `a`, `c` the first and
last rows and `b` the row `p`, writes it through two minors of order `m` with smaller spread
`α_last - α_first` and three minors of order `m - 1`. Induction on the spread thus reduces a minor
to minors with consecutive rows and the same columns, first for consecutive columns and then, for
the transpose, for arbitrary columns.

## References

* P. N. Choudhury, *Characterizing total positivity: single vector tests via linear
  complementarity, sign non-reversal, and variation diminution*, Bull. London Math. Soc. 54 (2022);
  arXiv:2103.05624, Theorem 2.3 (Fekete 1912, Schoenberg 1955).
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {nr nc : ℕ}
  (A : Matrix (Fin nr) (Fin nc) R)

/-- **Step of Fekete's criterion.** Fix columns `cols` of length `m + 1`. If all minors of order `m`
on the first `m` of these columns are positive and the minors on `cols` with consecutive rows are
positive, then all minors on `cols` with increasing rows are positive. The proof is by induction on
the spread of the rows, with the three-term identity `det_submatrix_succAbove_mul_det_eq_add`. -/
private theorem det_submatrix_pos_of_intervalIndex {m : ℕ} {cols : Fin (m + 1) → Fin nc}
    (hprev : ∀ ⦃rows : Fin m → Fin nr⦄, StrictMono rows →
      0 < (A.submatrix rows (cols ∘ Fin.castSucc)).det)
    (hcons : ∀ i₀ (hi : i₀ + (m + 1) ≤ nr), 0 < (A.submatrix (Fin.intervalIndex i₀ hi) cols).det)
    {rows : Fin (m + 1) → Fin nr} (hrows : StrictMono rows) : 0 < (A.submatrix rows cols).det := by
  induction hs : (rows (Fin.last m) : ℕ) - rows 0 using Nat.strong_induction_on generalizing rows
    with | _ s ih => ?_
  by_cases hc : ∀ i : Fin (m + 1), (rows i : ℕ) = rows 0 + i
  · obtain ⟨hr, hr'⟩ := Fin.exists_eq_intervalIndex hc
    rw [hr']
    exact hcons _ hr
  obtain ⟨i, hi⟩ := Fin.exists_val_castSucc_add_one_lt_val_succ hrows hc
  -- insert the missing row `p = rows i + 1` at position `b = i + 1`
  set p : Fin nr := ⟨rows i.castSucc + 1, by have := (rows i.succ).is_lt; omega⟩ with hp
  set b : Fin (m + 2) := i.castSucc.succ with hb
  set γ := Fin.insertNth b (α := fun _ ↦ Fin nr) p rows with hγ_def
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
      (cols ∘ Fin.castSucc)).det := hprev (hγ.comp hf)
  rw [hγb] at key
  have hac := hP ((Fin.strictMono_succAbove (Fin.last (m + 1))).comp
    (Fin.strictMono_succAbove ((0 : Fin (m + 2)).castPred (Fin.ne_last_of_lt (h0b.trans hbc)))))
  refine (pos_iff_pos_of_mul_pos ?_).2 hac
  rw [key]
  exact add_pos (mul_pos hNa (hP ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _))))
    (mul_pos hNc (hP ((Fin.strictMono_succAbove _).comp (Fin.strictMono_succAbove _))))

/-- **Fekete–Schoenberg**: for a rectangular matrix over a linearly ordered commutative ring, every
minor of order at most `k` is positive if and only if every solid minor (consecutive rows and
consecutive columns) of order at most `k` is positive. -/
theorem fekete_schoenberg (k : ℕ) :
    (∀ ⦃m : ℕ⦄, m ≤ k → ∀ ⦃rows : Fin m → Fin nr⦄ ⦃cols : Fin m → Fin nc⦄,
      StrictMono rows → StrictMono cols → 0 < (A.submatrix rows cols).det) ↔
    (∀ ⦃m : ℕ⦄, m ≤ k → ∀ (i₀ j₀ : ℕ) (hi : i₀ + m ≤ nr) (hj : j₀ + m ≤ nc),
      0 < (A.submatrix (Fin.intervalIndex i₀ hi) (Fin.intervalIndex j₀ hj)).det) := by
  refine ⟨fun h m hm i₀ j₀ hi hj ↦ h hm (Fin.strictMono_intervalIndex _ _)
    (Fin.strictMono_intervalIndex _ _), fun h m hm ↦ ?_⟩
  induction m with
  | zero => exact fun rows cols _ _ ↦ by simp
  | succ m ih =>
    have hprev := ih (by omega)
    -- Step 1: the minors with consecutive columns, by induction on the spread of the rows
    have h1 (j₀ : ℕ) (hj : j₀ + (m + 1) ≤ nc) {rows : Fin (m + 1) → Fin nr}
        (hrows : StrictMono rows) :
        0 < (A.submatrix rows (Fin.intervalIndex j₀ hj)).det :=
      det_submatrix_pos_of_intervalIndex A (fun r hr ↦ hprev hr
        ((Fin.strictMono_intervalIndex _ _).comp Fin.strictMono_castSucc))
        (fun i₀ hi ↦ h hm i₀ j₀ hi hj) hrows
    -- Step 2: all minors, by the same induction on the spread of the columns, for `Aᵀ`
    intro rows cols hrows hcols
    have := det_submatrix_pos_of_intervalIndex Aᵀ
      (fun c hc ↦ by
        rw [← transpose_submatrix, det_transpose]
        exact hprev (hrows.comp Fin.strictMono_castSucc) hc)
      (fun j₀ hj ↦ by rw [← transpose_submatrix, det_transpose]; exact h1 j₀ hj hrows) hcols
    rwa [← transpose_submatrix, det_transpose] at this

end Matrix
