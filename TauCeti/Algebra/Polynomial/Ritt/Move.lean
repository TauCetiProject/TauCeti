/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import TauCeti.Algebra.Polynomial.Indecomposable

/-!
# Ritt moves between decompositions of polynomials

A list `[g₁, …, gᵣ]` of polynomials is regarded as the decomposition `g₁ ∘ ⋯ ∘ gᵣ`. There are two
ways to change two adjacent entries `a`, `b` without changing the composite. If `b = c ∘ d` with `c`
of degree one, then `a`, `b` can be replaced by `a ∘ c`, `d`. If `a ∘ b = c ∘ d`, where
`deg a = deg d` and `deg b = deg c` are coprime, then `a`, `b` can be replaced by `c`, `d`. These
are the moves by which Ritt's first theorem relates any two complete decompositions of a polynomial.

## Main definitions

* `Polynomial.RittMove l l'`: the list `l'` arises from the list `l` by one of the two moves.

## Main results

* `Polynomial.RittMove.compList_eq`, `Polynomial.RittMove.map_natDegree_perm`,
  `Polynomial.RittMove.length_eq`: a move keeps the composite, the degrees of the entries up to
  order, and the length.
* `Polynomial.RittMove.reflTransGen_append_left`, `Polynomial.RittMove.reflTransGen_append_right`:
  lists connected by Ritt moves stay connected after adding the same entries at one end.
* `Polynomial.RittMove.symm`: over a field the inverse of a move is a move.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Encyclopedia of Mathematics and
  its Applications 77, Cambridge University Press, 2000, §1.3, Theorem 7, p. 21.
* B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), file
  `POLY/Composition/RittFirst.lean`, is a prior formalization, with the same definition of the
  moves over a field.
-/

public section

namespace Polynomial

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- A **Ritt move** changes two adjacent entries `a`, `b` of a list of polynomials, and keeps the
composite `a ∘ b`. Either `b = c ∘ d` with `c` of degree one, and `a`, `b` are replaced by `a ∘ c`,
`d`; or `a ∘ b = c ∘ d` with `deg a = deg d` and `deg b = deg c` coprime, and `a`, `b` are replaced
by `c`, `d`. -/
inductive RittMove : List R[X] → List R[X] → Prop
  /-- Move a polynomial `c` of degree one from the second entry to the first. -/
  | linear (l₁ l₂ : List R[X]) (a b c d : R[X]) (hc : c.natDegree = 1) (hd : c.comp d = b) :
      RittMove (l₁ ++ a :: b :: l₂) (l₁ ++ a.comp c :: d :: l₂)
  /-- Interchange the coprime degrees of two adjacent entries. -/
  | swap (l₁ l₂ : List R[X]) (a b c d : R[X]) (h : a.comp b = c.comp d)
      (had : a.natDegree = d.natDegree) (hbc : b.natDegree = c.natDegree)
      (hcop : Nat.Coprime a.natDegree b.natDegree) :
      RittMove (l₁ ++ a :: b :: l₂) (l₁ ++ c :: d :: l₂)

namespace RittMove

variable {l l' : List R[X]}

/-- A Ritt move does not change the composite. -/
theorem compList_eq (h : RittMove l l') : compList l = compList l' := by
  cases h with
  | linear l₁ l₂ a b c d _ hd => simp [← hd, comp_assoc]
  | swap l₁ l₂ a b c d h => simp [← comp_assoc, h]

/-- A Ritt move does not change the length. -/
theorem length_eq (h : RittMove l l') : l.length = l'.length := by
  cases h <;> simp

/-- A Ritt move can be applied after prepending further entries. -/
theorem append_left (h : RittMove l l') (m : List R[X]) : RittMove (m ++ l) (m ++ l') := by
  cases h with
  | linear l₁ l₂ a b c d hc hd => simpa using linear (m ++ l₁) l₂ a b c d hc hd
  | swap l₁ l₂ a b c d h had hbc hcop => simpa using swap (m ++ l₁) l₂ a b c d h had hbc hcop

/-- A Ritt move can be applied after appending further entries. -/
theorem append_right (h : RittMove l l') (m : List R[X]) : RittMove (l ++ m) (l' ++ m) := by
  cases h with
  | linear l₁ l₂ a b c d hc hd => simpa using linear l₁ (l₂ ++ m) a b c d hc hd
  | swap l₁ l₂ a b c d h had hbc hcop => simpa using swap l₁ (l₂ ++ m) a b c d h had hbc hcop

/-- Lists connected by Ritt moves stay connected after prepending further entries. -/
theorem reflTransGen_append_left (h : Relation.ReflTransGen RittMove l l') (m : List R[X]) :
    Relation.ReflTransGen RittMove (m ++ l) (m ++ l') :=
  h.lift (m ++ ·) fun _ _ h' ↦ h'.append_left m

/-- Lists connected by Ritt moves stay connected after appending further entries. -/
theorem reflTransGen_append_right (h : Relation.ReflTransGen RittMove l l') (m : List R[X]) :
    Relation.ReflTransGen RittMove (l ++ m) (l' ++ m) :=
  h.lift (· ++ m) fun _ _ h' ↦ h'.append_right m

/-- Over a domain, a Ritt move permutes the degrees of the entries. -/
theorem map_natDegree_perm [NoZeroDivisors R] (h : RittMove l l') :
    (l.map natDegree).Perm (l'.map natDegree) := by
  cases h with
  | linear l₁ l₂ a b c d hc hd => simp [← hd, natDegree_comp, hc]
  | swap l₁ l₂ a b c d _ had hbc =>
    simpa [had, hbc] using (List.Perm.swap _ _ _).append_left (l₁.map natDegree)

end RittMove

end CommSemiring

section Field

variable {F : Type*} [Field F]

/-- Over a field, the inverse of a Ritt move is a Ritt move. -/
theorem RittMove.symm {l l' : List F[X]} (h : RittMove l l') : RittMove l' l := by
  cases h with
  | linear l₁ l₂ a b c d hc hd =>
    obtain ⟨c', hc', hcc', hc'c⟩ := exists_comp_eq_X_of_natDegree_eq_one hc
    have hd' : c'.comp b = d := by rw [← hd, ← comp_assoc, hc'c, X_comp]
    simpa [comp_assoc, hcc'] using linear l₁ l₂ (a.comp c) d c' b hc' hd'
  | swap l₁ l₂ a b c d h had hbc hcop =>
    exact swap l₁ l₂ c d a b h.symm hbc.symm had.symm (had ▸ hbc ▸ hcop.symm)

/-- Over a field, Ritt moves are symmetric. -/
instance : Std.Symm (RittMove (R := F)) := ⟨fun _ _ ↦ RittMove.symm⟩

end Field

end Polynomial
