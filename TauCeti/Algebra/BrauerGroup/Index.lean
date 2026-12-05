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

The matrix invariance of `TauCeti.Algebra.index` lets it descend to Brauer classes as
`TauCeti.BrauerGroup.index`. The computation rule `TauCeti.BrauerGroup.index_mk` identifies it
with the algebra index of any representative, in particular the central division representative.
-/

public section

universe u v

namespace TauCeti.BrauerGroup

variable {K : Type u} [Field K]

/-- The index of a Brauer class is the index of its central division representative, equivalently
the index of any finite-dimensional central simple algebra in the class. See Benoist,
*The period-index problem for real surfaces*, §0.1. -/
noncomputable def index (x : BrauerGroup.{u, v} K) : ℕ :=
  Quotient.liftOn x (fun A : CSA.{u, v} K ↦ Algebra.index K A) <| by
    intro A B h
    obtain ⟨n, m, hn, hm, ⟨e⟩⟩ := h
    let _ : NeZero n := ⟨hn⟩
    let _ : NeZero m := ⟨hm⟩
    have hAB : Algebra.index K (CSA.matrix A n) = Algebra.index K (CSA.matrix B m) :=
      Algebra.index_eq_of_algEquiv e
    calc
      Algebra.index K A = Algebra.index K (CSA.matrix A n) := (Algebra.index_matrix n).symm
      _ = Algebra.index K (CSA.matrix B m) := hAB
      _ = Algebra.index K B := Algebra.index_matrix m

/-- The index of the class of a finite-dimensional central simple algebra `A` is the index
of `A`. -/
@[simp]
theorem index_mk (A : CSA.{u, v} K) : index (mk A) = Algebra.index K A := by
  rw [index, BrauerGroup.mk, Quotient.liftOn_mk]

end TauCeti.BrauerGroup
