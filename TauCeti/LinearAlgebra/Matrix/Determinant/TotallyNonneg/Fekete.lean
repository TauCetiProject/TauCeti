/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Order.Ring.Defs

import Mathlib.Order.Fin.InsertNth
import TauCeti.Data.Fin.Cast
import TauCeti.LinearAlgebra.Matrix.Determinant.DesnanotJacobi

/-!
# Fekete's criterion for positive minors

A minor of a matrix with rows indexed by `Fin p` and columns by `Fin q` is *solid* if its rows
and its columns are both consecutive, `i₀, i₀ + 1, …, i₀ + m - 1` and `j₀, j₀ + 1, …, j₀ + m - 1`.
Fekete's criterion, as sharpened by Schoenberg, says that for every `k`, all minors of order at
most `k` of a matrix over a linearly ordered commutative ring are positive as soon as its solid
minors of order at most `k` are positive. For a square matrix of size `n` and `k = n`, this tests
total positivity on the `n (n + 1) (2 n + 1) / 6` solid minors instead of all minors.

## Main results

* `Matrix.forall_minor_pos_iff_forall_solidMinor_pos`: every minor of order at most `k` is
  positive if and only if every solid minor of order at most `k` is positive.

## Implementation notes

The consecutive indices `i₀, …, i₀ + m - 1` of `Fin p` are `fun r ↦ Fin.castLE h (Fin.natAdd i₀ r)`
for `h : i₀ + m ≤ p`. The proof is an induction on the order `m`. A minor of order `m` on
consecutive columns is positive by induction on the spread `α (m - 1) - α 0` of its rows `α`: if
`α` is not consecutive, insert a missing row `a` with `α 0 < a < α (m - 1)` and apply Sylvester's
three-term identity `Matrix.det_submatrix_succAbove_mul_det_submatrix_eq_add` to the `(m + 1) × m`
matrix on the rows `α ∪ {a}`. It expresses the minor on the rows `α` through two minors of order
`m` of smaller spread and three minors of order `m - 1`. The same argument applied to the
transpose, with induction on the spread of the columns, reaches every minor of order `m`.

## References

* M. Fekete and G. Pólya, *Über ein Problem von Laguerre*, Rend. Circ. Mat. Palermo **34**
  (1912), 89–120.
* I. J. Schoenberg, *On the zeros of the generating functions of multiply positive sequences and
  functions*, Ann. of Math. **62** (1955), 447–471.
* P. N. Choudhury, *Characterizing total positivity: single vector tests via linear
  complementarity, sign non-reversal, and variation diminution*, Bull. London Math. Soc. **54**
  (2022), Theorem 2.3.
-/

public section

namespace Matrix

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] {p q : ℕ}

/-- A strictly increasing family of indices with a gap after position `i` extends to a strictly
increasing family `γ` with one more index, inserted at position `i + 1`. -/
private theorem exists_strictMono_insertNth {k : ℕ} {rows : Fin (k + 2) → Fin p}
    (hrows : StrictMono rows) (hgap : ¬∀ i : Fin (k + 1), (rows i.succ : ℕ) = rows i.castSucc + 1) :
    ∃ (i : Fin (k + 1)) (γ : Fin (k + 3) → Fin p), StrictMono γ ∧
      γ ∘ i.castSucc.succ.succAbove = rows := by
  obtain ⟨i, hi⟩ := not_forall.mp hgap
  have hlt : (rows i.castSucc : ℕ) + 1 < rows i.succ := by
    have := hrows (Fin.castSucc_lt_succ (i := i))
    rw [Fin.lt_def] at this
    omega
  let a : Fin p := ⟨rows i.castSucc + 1, by omega⟩
  refine ⟨i, Fin.insertNth (α := fun _ ↦ Fin p) i.castSucc.succ a rows,
    Fin.strictMono_insertNth hrows i a (by simp [Fin.lt_def, a])
      (by simpa [Fin.lt_def, a] using hlt),
    funext fun j ↦ Fin.insertNth_apply_succAbove _ _ _ _⟩

/-- Let `B` have positive minors of order `k + 1`, and positive minors of order `k + 2` on
consecutive rows and on any columns satisfying `P`. Then every minor of order `k + 2` on columns
satisfying `P` is positive. -/
private theorem det_submatrix_pos_of_castLE_natAdd {k : ℕ} (B : Matrix (Fin p) (Fin q) R)
    (P : (Fin (k + 2) → Fin q) → Prop)
    (hlow : ∀ ⦃rows : Fin (k + 1) → Fin p⦄ ⦃cols : Fin (k + 1) → Fin q⦄, StrictMono rows →
      StrictMono cols → 0 < (B.submatrix rows cols).det)
    (hcons : ∀ (i₀ : ℕ) (hi : i₀ + (k + 2) ≤ p) ⦃cols : Fin (k + 2) → Fin q⦄,
      StrictMono cols → P cols →
        0 < (B.submatrix (fun r ↦ Fin.castLE hi (Fin.natAdd i₀ r)) cols).det)
    ⦃rows : Fin (k + 2) → Fin p⦄ ⦃cols : Fin (k + 2) → Fin q⦄ (hrows : StrictMono rows)
    (hcols : StrictMono cols) (hP : P cols) : 0 < (B.submatrix rows cols).det := by
  -- Induction on the spread `rows (last) - rows 0` of the rows.
  suffices ∀ d (rows : Fin (k + 2) → Fin p), StrictMono rows →
      (rows (Fin.last _) : ℕ) - rows 0 = d → 0 < (B.submatrix rows cols).det from
    this _ rows hrows rfl
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro rows hrows hd
  by_cases hgap : ∀ i : Fin (k + 1), (rows i.succ : ℕ) = rows i.castSucc + 1
  · obtain ⟨i₀, hi, rfl⟩ := Fin.exists_eq_castLE_natAdd_of_succ_eq hgap
    exact hcons i₀ hi hcols hP
  -- Otherwise insert a missing row: `γ` has the same first and last entries as `rows`.
  obtain ⟨i, γ, hγ, rfl⟩ := exists_strictMono_insertNth hrows hgap
  have h0 : (γ 0 : ℕ) = γ (i.castSucc.succ.succAbove 0) := by
    rw [Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero i.castSucc)]
  have hlast : (γ (Fin.last (k + 1)).succ : ℕ) = γ (i.castSucc.succ.succAbove (Fin.last _)) := by
    rw [Fin.succAbove_ne_last_last (by simp [Fin.ext_iff]; omega), Fin.succ_last]
  have h01 : (γ 0 : ℕ) < γ 1 := hγ (by simp)
  have hpen : (γ (Fin.last (k + 1)).castSucc : ℕ) < γ (Fin.last (k + 1)).succ :=
    hγ Fin.castSucc_lt_succ
  have hr := hrows (Fin.last_pos (n := k))
  simp only [Function.comp_apply, Fin.lt_def] at hd hr
  -- The two minors of order `k + 2` that drop the first or the last row have smaller spread.
  have hsucc : 0 < (B.submatrix (γ ∘ Fin.succ) cols).det := by
    refine ih _ ?_ _ (hγ.comp Fin.strictMono_succ) rfl
    rw [Function.comp_apply, Function.comp_apply, Fin.succ_zero_eq_one]
    omega
  have hcast : 0 < (B.submatrix (γ ∘ Fin.castSucc) cols).det := by
    refine ih _ ?_ _ (hγ.comp Fin.strictMono_castSucc) rfl
    rw [Function.comp_apply, Function.comp_apply, Fin.castSucc_zero]
    omega
  -- Sylvester's identity for the rows `γ` expresses the minor on `rows` through these two and
  -- three positive minors of order `k + 1`.
  have h := det_submatrix_succAbove_mul_det_submatrix_eq_add (B.submatrix γ cols) i
  simp only [submatrix_submatrix, Function.comp_id] at h
  have hc := hcols.comp Fin.strictMono_castSucc
  have hmid := hlow (hγ.comp (Fin.strictMono_succ.comp Fin.strictMono_castSucc)) hc
  have hlast₂ := hlow (hγ.comp (Fin.strictMono_castSucc.comp (Fin.strictMono_succAbove i.succ))) hc
  have hfirst₂ :=
    hlow (hγ.comp (Fin.strictMono_succ.comp (Fin.strictMono_succAbove i.castSucc))) hc
  have hpos := add_pos (mul_pos hsucc hlast₂) (mul_pos hcast hfirst₂)
  rw [← h] at hpos
  exact pos_of_mul_pos_left hpos hmid.le

/-- **Fekete's criterion** (Fekete 1912, Schoenberg 1955): every minor of order at most `k` of a
matrix over a linearly ordered commutative ring is positive if and only if every *solid*
minor of order at most `k`, on consecutive rows `i₀, …, i₀ + m - 1` and consecutive columns
`j₀, …, j₀ + m - 1`, is positive. -/
theorem forall_minor_pos_iff_forall_solidMinor_pos (A : Matrix (Fin p) (Fin q) R) (k : ℕ) :
    (∀ ⦃m : ℕ⦄, m ≤ k → ∀ ⦃rows : Fin m → Fin p⦄ ⦃cols : Fin m → Fin q⦄, StrictMono rows →
      StrictMono cols → 0 < (A.submatrix rows cols).det) ↔
    (∀ ⦃m : ℕ⦄, m ≤ k → ∀ (i₀ j₀ : ℕ) (hi : i₀ + m ≤ p) (hj : j₀ + m ≤ q),
      0 < (A.submatrix (fun r ↦ Fin.castLE hi (Fin.natAdd i₀ r))
        (fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r))).det) := by
  refine ⟨fun h m hm i₀ j₀ hi hj ↦
    h hm ((Fin.strictMono_castLE hi).comp (Fin.strictMono_natAdd i₀))
      ((Fin.strictMono_castLE hj).comp (Fin.strictMono_natAdd j₀)), fun h m hm ↦ ?_⟩
  induction m with
  | zero => intro rows cols _ _; simp
  | succ m ih =>
    intro rows cols hrows hcols
    cases m with
    | zero =>
      -- Minors of order one are entries, which are solid minors.
      obtain ⟨i₀, hi, rfl⟩ := Fin.exists_eq_castLE_natAdd_of_succ_eq (f := rows) finZeroElim
      obtain ⟨j₀, hj, rfl⟩ := Fin.exists_eq_castLE_natAdd_of_succ_eq (f := cols) finZeroElim
      exact h hm i₀ j₀ hi hj
    | succ m =>
      have hlow := ih (by omega)
      -- First the minors on consecutive columns, then all minors, through the transpose.
      have hcons := det_submatrix_pos_of_castLE_natAdd A
        (fun cols ↦ ∃ (j₀ : ℕ) (hj : j₀ + (m + 2) ≤ q),
          cols = fun r ↦ Fin.castLE hj (Fin.natAdd j₀ r)) hlow
        (by rintro i₀ hi - - ⟨j₀, hj, rfl⟩; exact h hm i₀ j₀ hi hj)
      have hall := det_submatrix_pos_of_castLE_natAdd Aᵀ (fun _ ↦ True)
        (fun r c hr hc ↦ by rw [← transpose_submatrix, det_transpose]; exact hlow hc hr)
        (fun i₀ hi c hc _ ↦ by
          rw [← transpose_submatrix, det_transpose]
          exact hcons hc ((Fin.strictMono_castLE hi).comp (Fin.strictMono_natAdd i₀)) ⟨i₀, hi, rfl⟩)
        hcols hrows trivial
      rwa [← transpose_submatrix, det_transpose] at hall

end Matrix
