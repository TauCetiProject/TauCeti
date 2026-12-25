/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.BaseChange
public import TauCeti.Algebra.CentralSimple.Index
import TauCeti.Algebra.BrauerGroup.Division
import TauCeti.Algebra.BrauerGroup.Splitting

/-!
# Index of a Brauer class

Matrix invariance of `TauCeti.Algebra.index` lets it descend to Mathlib’s `BrauerGroup` as
`BrauerGroup.index`. The rule `BrauerGroup.index_mk` computes the index from any representative,
in particular the central division representative. The lemmas `BrauerGroup.index_one` and
`BrauerGroup.index_eq_one_iff` describe the identity class using the index, and
`BrauerGroup.index_pos` and `BrauerGroup.index_ne_zero` record positivity and nonvanishing. Scalar
extension replaces the index by a divisor (`BrauerGroup.index_baseChange_dvd`), and a class is
represented by a central simple algebra of every positive degree divisible by its index
(`BrauerGroup.exists_mk_eq_and_deg_eq_of_index_dvd`).
-/

public section

universe u v

namespace BrauerGroup

open TauCeti.BrauerGroup (mk mk_base mk_eq_one_iff_isSplittingField)

variable {K : Type u} [Field K]

/-- The index of a Brauer class is the index of its central division representative, equivalently
the index of any finite-dimensional central simple algebra in the class. See Benoist,
*The period-index problem for real surfaces*, §0.1. -/
noncomputable def index (x : BrauerGroup.{u, v} K) : ℕ :=
  Quotient.liftOn x (fun A : CSA.{u, v} K ↦ TauCeti.Algebra.index K A) <| by
    intro A B h
    obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := h
    let _ : NeZero n := ⟨hn⟩
    let _ : NeZero m := ⟨hm⟩
    exact (TauCeti.Algebra.index_matrix n).symm.trans
      ((TauCeti.Algebra.index_eq_of_algEquiv e).trans (TauCeti.Algebra.index_matrix m))

/-- The index of the class of a finite-dimensional central simple algebra `A` is the index
of `A`. -/
@[simp]
theorem index_mk (A : CSA.{u, v} K) : index (mk A) = TauCeti.Algebra.index K A := by
  rw [index, mk, Quotient.liftOn_mk]

/-- The identity Brauer class has index one. -/
@[simp]
theorem index_one : index (1 : BrauerGroup.{u, u} K) = 1 := by
  rw [← mk_base, index_mk]
  exact (TauCeti.Algebra.index_eq_deg_of_divisionRing K).trans (TauCeti.Algebra.deg_self K)

/-- A Brauer class has index one exactly when it is the identity class. -/
@[simp]
theorem index_eq_one_iff {x : BrauerGroup.{u, u} K} : index x = 1 ↔ x = 1 := by
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h A =>
    rw [index_mk, ← TauCeti.Algebra.isSplittingField_self_iff_index_eq_one]
    exact (mk_eq_one_iff_isSplittingField K A).symm

/-- The index of a Brauer class is positive. -/
theorem index_pos (x : BrauerGroup.{u, v} K) : 0 < index x := by
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h A =>
    rw [index_mk]
    exact TauCeti.Algebra.index_pos K A

/-- The index of a Brauer class is nonzero. -/
@[simp]
theorem index_ne_zero (x : BrauerGroup.{u, v} K) : index x ≠ 0 :=
  (index_pos x).ne'

/-- Scalar extension replaces the index of a Brauer class by a divisor. -/
theorem index_baseChange_dvd (L : Type u) [Field L] [Algebra K L] (x : BrauerGroup.{u, u} K) :
    index (TauCeti.BrauerGroup.baseChange K L x) ∣ index x := by
  induction x using TauCeti.BrauerGroup.inductionOn with
  | h A =>
    rw [TauCeti.BrauerGroup.baseChange_mk, index_mk, index_mk]
    exact TauCeti.Algebra.index_baseChange_dvd L

/-- **A Brauer class is represented in every degree divisible by its index**: if the index of `x`
divides `a ≠ 0`, then `x` is the class of a central simple algebra of degree `a`, a matrix algebra
over the central division algebra in `x`. -/
theorem exists_mk_eq_and_deg_eq_of_index_dvd {x : BrauerGroup.{u, v} K} {a : ℕ} (ha : a ≠ 0)
    (h : index x ∣ a) : ∃ A : CSA.{u, v} K, mk A = x ∧ TauCeti.Algebra.deg K A = a := by
  obtain ⟨D, _, _, _, _, rfl⟩ := TauCeti.BrauerGroup.exists_eq_mk_centralDivisionRing K x
  obtain ⟨n, rfl⟩ := h
  have : NeZero n := ⟨right_ne_zero_of_mul ha⟩
  refine ⟨TauCeti.CSA.matrix (TauCeti.CSA.of K D) n, TauCeti.BrauerGroup.mk_matrix _ n, ?_⟩
  rw [index_mk, TauCeti.Algebra.index_eq_deg_of_divisionRing, mul_comm]
  exact TauCeti.Algebra.deg_matrix K D n

end BrauerGroup
