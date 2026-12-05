/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BrauerGroup.Group
public import TauCeti.Algebra.CentralSimple.Index

/-!
# Index of a Brauer class

Matrix invariance of `TauCeti.Algebra.index` lets it descend to Mathlib’s `BrauerGroup` as
`BrauerGroup.index`. The rule `BrauerGroup.index_mk` computes `index x` from any representative
of the class `x`, in particular its central division representative. `BrauerGroup.index_one`
computes the index of the identity class, and `BrauerGroup.index_pos` and
`BrauerGroup.index_ne_zero` record positivity and nonvanishing.
-/

public section

universe u v

namespace _root_.BrauerGroup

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
theorem index_mk (A : CSA.{u, v} K) :
    index (TauCeti.BrauerGroup.mk A) = TauCeti.Algebra.index K A := by
  rw [index, TauCeti.BrauerGroup.mk, Quotient.liftOn_mk]

/-- The identity Brauer class has index one. -/
@[simp]
theorem index_one : index (1 : BrauerGroup.{u, u} K) = 1 := by
  rw [← TauCeti.BrauerGroup.mk_base, index_mk]
  exact (TauCeti.Algebra.index_eq_deg_of_divisionRing K).trans (TauCeti.Algebra.deg_self K)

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

end _root_.BrauerGroup
