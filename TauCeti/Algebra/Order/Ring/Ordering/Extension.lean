/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import TauCeti.Algebra.Order.Ring.Ordering.Basic
public import Mathlib.Algebra.Order.Ring.Cone
public import Mathlib.Order.Zorn
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Extending preorderings to orderings

Every preordering of a commutative ring is contained in an ordering
(`Subsemiring.IsPreordering.exists_le_isOrdering`). The proof applies Zorn's lemma to the
preorderings containing the given one; at a maximal preordering `Q`, adjoining an element outside
`Q` produces `-1`, and two such identities for `a` and `b` show that `-(a * b) ∈ Q` forces `a ∈ Q`
or `b ∈ Q`, which is Mathlib's criterion `Subsemiring.IsPreordering.isOrdering_iff`. Applied to
the sums of squares, it shows that a semireal commutative ring has an ordering.

Over a field the extension can prescribe one more nonnegative element: adjoining `a` to a
preordering not containing `-a` gives a preordering
(`Subsemiring.IsPreordering.isPreordering_adjoin`), so `a` is nonnegative in an extending ordering.
This is what orders a field extension of an already ordered field.

## References

* J. Bochnak, M. Coste, M.-F. Roy, *Real Algebraic Geometry*, Springer (1998), Theorem 4.3.7,
  (i) ⇒ (ii), p. 89.
* M. Schweighofer, *Real Algebraic Geometry, Positivity and Convexity*, lecture notes,
  arXiv:2205.04211v1, Theorem 3.2.2 and Corollary 3.2.3, p. 64.
* Salma Kuhlmann,
  [Real Algebraic Geometry, Lecture 3](https://www.math.uni-konstanz.de/algebra/WS0910/Notes03.pdf),
  Lemma 2.1 and Corollaries 3.2 and 3.4, for the case of a field.
-/

public section

namespace Subsemiring.IsPreordering

section CommRing

variable {A : Type*} [CommRing A]

/-- Every preordering of a commutative ring is contained in an ordering. -/
theorem exists_le_isOrdering {P : Subsemiring A} (hP : P.IsPreordering) :
    ∃ Q : Subsemiring A, P ≤ Q ∧ Q.IsOrdering := by
  obtain ⟨Q, hPQ, hQ, hmax⟩ := zorn_le_nonempty₀ {Q : Subsemiring A | Q.IsPreordering}
    (fun c hpre hc y hy => by
      have : Nonempty c := ⟨⟨y, hy⟩⟩
      exact ⟨⨆ P : c, P.val, .iSup (fun P : c => hpre P.property) hc.directed,
        fun z hz => le_iSup (fun P : c => P.val) ⟨z, hz⟩⟩) P hP
  -- By maximality, adjoining an element outside `Q` to `Q` produces `-1`.
  have key (a : A) (ha : a ∉ Q) : (-1 : A) ∈ hQ.adjoin a := by
    by_contra h
    exact ha (hmax ⟨fun hx => hQ.le_adjoin a (hQ.mem_of_isSquare hx), h⟩ (hQ.le_adjoin a)
      (hQ.self_mem_adjoin a))
  refine ⟨Q, hPQ, hQ.isOrdering_iff.2 fun a b hab => ?_⟩
  by_contra! hc
  obtain ⟨p₁, hp₁, q₁, hq₁, e₁⟩ := (hQ.mem_adjoin a _).1 (key a hc.1)
  obtain ⟨p₂, hp₂, q₂, hq₂, e₂⟩ := (hQ.mem_adjoin b _).1 (key b hc.2)
  -- From `-1 = p₁ + a q₁` and `-1 = p₂ + b q₂`: `(1 + p₁)(1 + p₂) = q₁ q₂ a b`.
  refine hQ.neg_one_notMem ?_
  have : (-1 : A) = p₁ + p₂ + p₁ * p₂ + q₁ * q₂ * (-(a * b)) := by
    linear_combination (-(b * q₂)) * e₁ + (1 + p₁) * e₂
  rw [this]
  exact Q.add_mem (Q.add_mem (Q.add_mem hp₁ hp₂) (Q.mul_mem hp₁ hp₂))
    (Q.mul_mem (Q.mul_mem hq₁ hq₂) hab)

end CommRing

section Field

variable {K : Type*} [Field K] {P : Subsemiring K}

/-- Adjoining an element whose negative is absent preserves properness. -/
theorem isPreordering_adjoin (hP : P.IsPreordering) {a : K} (ha : -a ∉ P) :
    (hP.adjoin a).IsPreordering where
  mem_of_isSquare hx := hP.le_adjoin a (hP.mem_of_isSquare hx)
  neg_one_notMem := by
    intro hx
    obtain ⟨u, hu, v, hv, heq⟩ := (hP.mem_adjoin a _).1 hx
    rcases eq_or_ne v 0 with rfl | hv0
    · exact hP.neg_one_notMem (by simpa [heq] using hu)
    · have hval : -a = (1 + u) * v⁻¹ := by
        field_simp
        linear_combination heq
      exact ha (hval ▸ P.mul_mem (P.add_mem P.one_mem hu) (hP.inv_mem hv))

/-- An element whose negative is absent can be made nonnegative in an extending ordering. -/
theorem exists_le_isOrdering_mem (hP : P.IsPreordering) {a : K} (ha : -a ∉ P) :
    ∃ Q : Subsemiring K, P ≤ Q ∧ Q.IsOrdering ∧ a ∈ Q := by
  obtain ⟨Q, hQ, horder⟩ := (hP.isPreordering_adjoin ha).exists_le_isOrdering
  exact ⟨Q, (hP.le_adjoin a).trans hQ, horder, hQ (hP.self_mem_adjoin a)⟩

/-- A field with a preordering `P` admits a linear order making it a strictly ordered ring
in which every element of `P` is nonnegative. -/
theorem exists_linearOrder (hP : P.IsPreordering) :
    ∃ o : LinearOrder K, letI := o
      IsStrictOrderedRing K ∧ ∀ x ∈ P, 0 ≤ x := by
  classical
  obtain ⟨Q, hPQ, hQ⟩ := hP.exists_le_isOrdering
  let := LinearOrder.ofAddSubmonoid hQ.isPreordering.isPointed hQ.isSpanning
  have : IsOrderedRing K := IsOrderedRing.ofSubsemiring hQ.isPreordering.isPointed
  exact ⟨inferInstance, inferInstance, fun x hx =>
    PartialOrder.ofAddSubmonoid_le_iff.mpr (by simpa using hPQ hx)⟩

end Field

end Subsemiring.IsPreordering
