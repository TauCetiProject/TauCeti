/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Prime.Basic

/-!
# Indecomposable polynomials and complete decompositions

A decomposition `f = g ∘ h` of a polynomial is *nontrivial* if `deg g ≥ 2` and `deg h ≥ 2`.
A polynomial `f` is **indecomposable** if `deg f ≥ 2` and `f` has no nontrivial decomposition,
and a **complete decomposition** of `f` is a list `[g₁, …, gᵣ]` of indecomposable polynomials
with `f = g₁ ∘ ⋯ ∘ gᵣ`; the empty composite is `X`. Linear and constant polynomials are not
indecomposable.

## Main definitions

* `TauCeti.Indecomposable`: `f` has degree at least `2` and in every decomposition
  `f = g ∘ h` one of `g`, `h` has degree at most `1`.
* `TauCeti.compList`: the composite `g₁ ∘ ⋯ ∘ gᵣ` of a list of polynomials.
* `TauCeti.IsCompleteDecomposition`: a list of indecomposable polynomials whose composite is
  `f`.

## Main results

* `TauCeti.compList_append`: over a commutative semiring, the composite of a concatenation is
  the composite of the two composites.
* `TauCeti.natDegree_compList`: over a nontrivial semiring without zero divisors, the degree of
  a composite is the product of the degrees.
* `TauCeti.comp_right_cancel`: over a ring without zero divisors, composition on the right with
  a nonconstant polynomial is injective.
* `TauCeti.indecomposable_of_prime_natDegree`: without zero divisors, a polynomial of prime
  degree is indecomposable.
* `TauCeti.exists_isCompleteDecomposition`: over a commutative semiring without zero divisors,
  every polynomial of degree at least `2` has a complete decomposition.

Without the absence of zero divisors these fail: over `ℤ/4ℤ`, `(2X) ∘ (2X) = 0 = 0 ∘ (2X)`, and
`X² = X² ∘ (2X² + X)` is a nontrivial decomposition of a polynomial of prime degree.

## References

* A. Schinzel, *Polynomials with Special Regard to Reducibility*, Cambridge University Press
  (2000), Chapter 1, §1.3, Definition 1, p. 20.
* The definitions and proofs are adapted from B. Braams, `lean-POLY`,
  file `POLY/Composition/Basic.lean`, <https://github.com/bjbraams/lean-POLY>.
-/

public section

open Polynomial

namespace TauCeti

section Semiring

variable {R : Type*} [Semiring R]

/-- A polynomial `f` is **indecomposable** if `deg f ≥ 2` and in every decomposition
`f = g ∘ h` one of `g`, `h` has degree at most `1` (Schinzel, §1.3, Definition 1, restricted to
degree at least `2`). Linear and constant polynomials are not indecomposable. -/
def Indecomposable (f : R[X]) : Prop :=
  2 ≤ f.natDegree ∧ ∀ g h : R[X], f = g.comp h → g.natDegree ≤ 1 ∨ h.natDegree ≤ 1

/-- The defining property of an indecomposable polynomial. -/
theorem indecomposable_iff {f : R[X]} :
    Indecomposable f ↔
      2 ≤ f.natDegree ∧ ∀ g h : R[X], f = g.comp h → g.natDegree ≤ 1 ∨ h.natDegree ≤ 1 :=
  Iff.rfl

/-- An indecomposable polynomial has degree at least `2`. -/
theorem Indecomposable.two_le_natDegree {f : R[X]} (hf : Indecomposable f) :
    2 ≤ f.natDegree :=
  hf.1

/-- In a decomposition `f = g ∘ h` of an indecomposable polynomial, one of the two factors has
degree at most `1`. -/
theorem Indecomposable.natDegree_le_one_or {f g h : R[X]} (hf : Indecomposable f)
    (hfgh : f = g.comp h) : g.natDegree ≤ 1 ∨ h.natDegree ≤ 1 :=
  hf.2 g h hfgh

/-- A polynomial of degree at most `1` is not indecomposable. -/
theorem not_indecomposable_of_natDegree_le_one {f : R[X]} (hf : f.natDegree ≤ 1) :
    ¬Indecomposable f :=
  fun h ↦ by have := h.two_le_natDegree; omega

/-- The composite `g₁ ∘ g₂ ∘ ⋯ ∘ gᵣ` of a list `[g₁, …, gᵣ]` of polynomials; the empty
composite is `X`. -/
noncomputable def compList (l : List R[X]) : R[X] :=
  l.foldr Polynomial.comp X

/-- `compList l` is the right fold of `l` by composition, starting from `X`. -/
theorem compList_def (l : List R[X]) : compList l = l.foldr Polynomial.comp X :=
  (rfl)

/-- The empty composite is `X`. -/
@[simp]
theorem compList_nil : compList ([] : List R[X]) = X := by
  rw [compList_def, List.foldr_nil]

/-- The composite of `g :: l` is `g ∘ compList l`. -/
@[simp]
theorem compList_cons (g : R[X]) (l : List R[X]) : compList (g :: l) = g.comp (compList l) := by
  rw [compList_def, compList_def, List.foldr_cons]

/-- The composite of a one-element list is its element. -/
theorem compList_singleton (g : R[X]) : compList [g] = g := by
  simp

/-- `l` is a **complete decomposition** of `f` if its entries are indecomposable and their
composite is `f`. The empty list is a complete decomposition of `X` only. -/
def IsCompleteDecomposition (f : R[X]) (l : List R[X]) : Prop :=
  (∀ g ∈ l, Indecomposable g) ∧ compList l = f

/-- The defining property of a complete decomposition. -/
theorem isCompleteDecomposition_iff {f : R[X]} {l : List R[X]} :
    IsCompleteDecomposition f l ↔ (∀ g ∈ l, Indecomposable g) ∧ compList l = f :=
  Iff.rfl

/-- The empty list is a complete decomposition exactly of `X`. -/
@[simp]
theorem isCompleteDecomposition_nil_iff {f : R[X]} : IsCompleteDecomposition f [] ↔ f = X := by
  simp [isCompleteDecomposition_iff, eq_comm]

/-- `[g]` is a complete decomposition of `f` exactly when `g = f` and `f` is indecomposable. -/
@[simp]
theorem isCompleteDecomposition_singleton_iff {f g : R[X]} :
    IsCompleteDecomposition f [g] ↔ g = f ∧ Indecomposable f := by
  simp only [isCompleteDecomposition_iff, List.mem_singleton, forall_eq, compList_singleton]
  exact ⟨fun ⟨hg, hgf⟩ ↦ ⟨hgf, hgf ▸ hg⟩, fun ⟨hgf, hf⟩ ↦ ⟨hgf ▸ hf, hgf⟩⟩

/-- An indecomposable polynomial `f` has the complete decomposition `[f]`. -/
theorem Indecomposable.isCompleteDecomposition_singleton {f : R[X]} (hf : Indecomposable f) :
    IsCompleteDecomposition f [f] :=
  isCompleteDecomposition_singleton_iff.mpr ⟨rfl, hf⟩

section NoZeroDivisors

variable [NoZeroDivisors R]

/-- Over a nontrivial semiring without zero divisors, the degree of a composite is the product
of the degrees. -/
theorem natDegree_compList [Nontrivial R] (l : List R[X]) :
    (compList l).natDegree = (l.map natDegree).prod := by
  induction l with
  | nil => simp
  | cons g l ih => simp [natDegree_comp, ih]

/-- Without zero divisors, a polynomial of prime degree is indecomposable, since in a
decomposition `f = g ∘ h` the degrees multiply. -/
theorem indecomposable_of_prime_natDegree {f : R[X]} (hf : f.natDegree.Prime) :
    Indecomposable f := by
  refine ⟨hf.two_le, fun g h hfgh ↦ ?_⟩
  rw [hfgh, natDegree_comp] at hf
  rcases Nat.prime_mul_iff.mp hf with ⟨-, h1⟩ | ⟨-, h1⟩ <;> omega

end NoZeroDivisors

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over a commutative semiring, the composite of a concatenation of lists is the composite of
the two composites. -/
theorem compList_append (l₁ l₂ : List R[X]) :
    compList (l₁ ++ l₂) = (compList l₁).comp (compList l₂) := by
  induction l₁ with
  | nil => simp
  | cons g l ih => rw [List.cons_append, compList_cons, compList_cons, ih, comp_assoc]

/-- Over a commutative semiring without zero divisors, every polynomial of degree at least `2`
has a complete decomposition. -/
theorem exists_isCompleteDecomposition [NoZeroDivisors R] {f : R[X]} (hf : 2 ≤ f.natDegree) :
    ∃ l, IsCompleteDecomposition f l := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hI : Indecomposable f
    · exact ⟨[f], hI.isCompleteDecomposition_singleton⟩
    obtain ⟨g, h, rfl, hg, hh⟩ : ∃ g h : R[X], f = g.comp h ∧ 2 ≤ g.natDegree ∧
        2 ≤ h.natDegree := by
      simp only [indecomposable_iff, hf, true_and, not_forall, not_or, not_le] at hI
      obtain ⟨g, h, hgh, hg, hh⟩ := hI
      exact ⟨g, h, hgh, hg, hh⟩
    rw [natDegree_comp] at hn
    obtain ⟨lg, hlg, rfl⟩ := ih _ (by rw [← hn]; nlinarith) hg rfl
    obtain ⟨lh, hlh, rfl⟩ := ih _ (by rw [← hn]; nlinarith) hh rfl
    exact ⟨lg ++ lh, fun a ha ↦ (List.mem_append.mp ha).elim (hlg a) (hlh a),
      compList_append lg lh⟩

end CommSemiring

section Ring

variable {R : Type*} [Ring R] [NoZeroDivisors R]

/-- **Right cancellation**: over a ring without zero divisors, composition on the right with a
nonconstant polynomial is injective. -/
theorem comp_right_cancel {p q h : R[X]} (hpq : p.comp h = q.comp h) (hh : 0 < h.natDegree) :
    p = q := by
  have h0 : (p - q).comp h = 0 := by rw [sub_comp, hpq, sub_self]
  rcases comp_eq_zero_iff.mp h0 with h1 | ⟨-, h2⟩
  · exact sub_eq_zero.mp h1
  · rw [h2, natDegree_C] at hh
    exact absurd hh (lt_irrefl 0)

end Ring

end TauCeti
