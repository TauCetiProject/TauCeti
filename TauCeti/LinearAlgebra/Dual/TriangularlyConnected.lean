/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Logic.Relation

import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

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

On a two-dimensional space, any two linearly independent forms span the dual, so a third form
is a combination of them, with both coefficients nonzero if it is independent of each. Hence a
family of at least three pairwise independent forms on a plane, such as the pairwise
non-proportional linear factors of a binary form, is triangularly connected.

## Main results

* `Module.Dual.triangleAdj_of_linearIndependent`: on a two-dimensional space, two independent
  forms are triangle-adjacent through any third form independent of each.
* `Module.Dual.isTriangularlyConnected_of_pairwise_linearIndependent`: on a two-dimensional
  space, at least three pairwise linearly independent forms are triangularly connected.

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

section Plane

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- On a two-dimensional space, if `l j` and `l j'` are linearly independent and a third form
`l k` is independent of each of them, then `j` and `j'` are triangle-adjacent through `k`. -/
theorem triangleAdj_of_linearIndependent (hV : finrank K V = 2) {l : ι → Dual K V}
    {j j' k : ι} (h : LinearIndependent K ![l j, l j']) (hkj : LinearIndependent K ![l k, l j])
    (hkj' : LinearIndependent K ![l k, l j']) : TriangleAdj l j j' := by
  -- `l j` and `l j'` span the two-dimensional dual, so `l k = a • l j + b • l j'`.
  have : FiniteDimensional K V := Module.finite_of_finrank_eq_succ hV
  have hspan : Submodule.span K {l j, l j'} = ⊤ := by
    rw [← Matrix.range_cons_cons_empty (l j) (l j')]
    exact h.span_eq_top_of_card_eq_finrank (by simp [Subspace.dual_finrank_eq, hV])
  obtain ⟨a, b, hab⟩ :=
    Submodule.mem_span_pair.mp (hspan.symm ▸ Submodule.mem_top : l k ∈ Submodule.span K _)
  -- A zero coefficient would make `l k` proportional to the other form.
  refine ⟨k, a, b, fun ha ↦ ?_, fun hb ↦ ?_, hab.symm⟩
  · exact one_ne_zero (LinearIndependent.pair_iff.mp hkj' 1 (-b) (by rw [← hab, ha]; simp)).1
  · exact one_ne_zero (LinearIndependent.pair_iff.mp hkj 1 (-a) (by rw [← hab, hb]; simp)).1

/-- On a two-dimensional space, a family of at least three pairwise linearly independent linear
forms is triangularly connected: any two of its forms are triangle-adjacent through any
third. -/
theorem isTriangularlyConnected_of_pairwise_linearIndependent (hV : finrank K V = 2)
    {l : ι → Dual K V} (hl : Pairwise fun j j' ↦ LinearIndependent K ![l j, l j'])
    (hι : 2 < Nat.card ι) : IsTriangularlyConnected l := by
  refine isTriangularlyConnected_of_forall_ne fun j j' hjj' ↦ ?_
  obtain ⟨k, hk⟩ : ∃ k, k ∉ ({j, j'} : Set ι) := by
    by_contra! hall
    have h := Set.ncard_le_ncard (s := Set.univ) (t := ({j, j'} : Set ι)) fun k _ ↦ hall k
    have h2 := Set.ncard_insert_le j ({j'} : Set ι)
    rw [Set.ncard_univ] at h
    rw [Set.ncard_singleton] at h2
    omega
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hk
  exact triangleAdj_of_linearIndependent hV (hl hjj') (hl hk.1) (hl hk.2)

end Plane

end Module.Dual
