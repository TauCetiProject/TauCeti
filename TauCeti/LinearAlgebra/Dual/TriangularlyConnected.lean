/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.Logic.Relation

/-!
# Triangularly connected families of linear forms

Two indices `j` and `j'` of a family of linear forms `l : κ → Module.Dual R M` are
**triangle-adjacent**, `Module.Dual.TriangleAdj l j j'`, if some member of the family is a
combination `a • l j + b • l j'` with both coefficients nonzero. The family is **triangularly
connected**, `Module.Dual.IsTriangularlyConnected l`, if any two indices are joined by a chain of
triangle adjacencies.

For a decomposable form `∏ j, l j ^ e j`, triangular connectedness is the condition of Győry and
Papp under which the values of the factors are tied together by unit equations in two variables:
along a triangle `l k = a • l j + b • l j'`, at a point where all three forms take unit values,
`a (l j x / l k x) + b (l j' x / l k x) = 1`. The finiteness theorems this yields over a number
field are in `TauCeti.NumberTheory.UnitEquation.DecomposableForm`.

## References

* J.-H. Evertse and K. Győry, *Unit Equations in Diophantine Number Theory*, Cambridge Studies in
  Advanced Mathematics 146, Cambridge University Press (2015), Chapter 9, which presents the
  triangularly connected decomposable forms of Győry and Papp.
-/

public section

namespace Module.Dual

variable {R M κ : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Two indices `j` and `j'` of a family of linear forms are **triangle-adjacent** if some member
of the family is a combination `a • l j + b • l j'` with both coefficients nonzero. -/
def TriangleAdj (l : κ → Dual R M) (j j' : κ) : Prop :=
  ∃ k : κ, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ l k = a • l j + b • l j'

theorem triangleAdj_iff {l : κ → Dual R M} {j j' : κ} :
    TriangleAdj l j j' ↔ ∃ k : κ, ∃ a b : R, a ≠ 0 ∧ b ≠ 0 ∧ l k = a • l j + b • l j' :=
  Iff.rfl

theorem TriangleAdj.symm {l : κ → Dual R M} {j j' : κ} (h : TriangleAdj l j j') :
    TriangleAdj l j' j := by
  obtain ⟨k, a, b, ha, hb, hk⟩ := h
  exact ⟨k, b, a, hb, ha, hk.trans (add_comm _ _)⟩

theorem triangleAdj_comm {l : κ → Dual R M} {j j' : κ} :
    TriangleAdj l j j' ↔ TriangleAdj l j' j :=
  ⟨TriangleAdj.symm, TriangleAdj.symm⟩

/-- A family of linear forms is **triangularly connected** if any two indices are joined by a chain
of triangle adjacencies. -/
def IsTriangularlyConnected (l : κ → Dual R M) : Prop :=
  ∀ j j' : κ, Relation.ReflTransGen (TriangleAdj l) j j'

theorem isTriangularlyConnected_iff {l : κ → Dual R M} :
    IsTriangularlyConnected l ↔ ∀ j j' : κ, Relation.ReflTransGen (TriangleAdj l) j j' :=
  Iff.rfl

/-- A family in which any two distinct indices are triangle-adjacent is triangularly connected. -/
theorem isTriangularlyConnected_of_forall_ne {l : κ → Dual R M}
    (h : ∀ j j' : κ, j ≠ j' → TriangleAdj l j j') : IsTriangularlyConnected l := by
  intro j j'
  by_cases hjj' : j = j'
  · exact hjj' ▸ Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single (h j j' hjj')

end Module.Dual
