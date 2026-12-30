/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Bastiaan Braams, Claude
-/
module

public import TauCeti.Algebra.Polynomial.Degree.Comp
import Mathlib.Data.Nat.Prime.Basic

/-!
# Indecomposable polynomials and complete decompositions

A polynomial `f` is *indecomposable* if it has degree at least `2` and in every decomposition
`f = g.comp h` one of `g`, `h` has degree at most `1`. A *complete decomposition* of `f` is a
list `[g₁, …, gᵣ]` of indecomposable polynomials whose composite `g₁ ∘ ⋯ ∘ gᵣ` is `f`; the empty
composite is `X`.

Over a domain every polynomial of degree at least `2` has a complete decomposition, by strong
induction on the degree, and a polynomial of prime degree is indecomposable. Over a field,
indecomposability is invariant under composition with polynomials of degree one on either side.
These are the objects compared by Ritt's first theorem, which says that in good characteristic
any two complete decompositions of `f` have the same length and the same degrees up to order.

## Main definitions

* `Polynomial.rightComponents f`: the monic polynomials `h` with `h(0) = 0` such that `f = g ∘ h`
  for some polynomial `g`.
* `Polynomial.Indecomposable`: degree at least `2`, and every decomposition has a factor of
  degree at most `1`.
* `Polynomial.compList`: the composite `g₁ ∘ ⋯ ∘ gᵣ` of a list of polynomials.
* `Polynomial.IsCompleteDecomposition f l`: the entries of `l` are indecomposable and their
  composite is `f`.

## Main results

* `Polynomial.natDegree_compList`: over a nontrivial ring without zero divisors, the degree of a
  composite is the product of the degrees.
* `Polynomial.indecomposable_of_natDegree_prime`: over a domain, a polynomial of prime degree is
  indecomposable.
* `Polynomial.isCompleteDecomposition_append_iff`: a concatenation is a complete decomposition of
  `f` exactly when `f` is a composite of polynomials with the two parts as complete decompositions.
* `Polynomial.exists_isCompleteDecomposition`: over a domain, every polynomial of degree at
  least `2` has a complete decomposition.
* `Polynomial.indecomposable_comp_iff_left`, `Polynomial.indecomposable_comp_iff_right`: over a
  field, composing with a polynomial of degree one on either side preserves indecomposability.

## References

A. Schinzel, *Polynomials with special regard to reducibility*, Encyclopedia of Mathematics and
its Applications 77, Cambridge University Press, 2000, §1.3 (Definition 1 and Corollary 2).

B. Braams, `lean-POLY` (<https://github.com/bjbraams/lean-POLY>, commit `41d413c`), file
`POLY/Composition/Basic.lean`, is a prior formalization of indecomposability, composites of
lists, complete decompositions and their existence, and invariance under linear composition, in
other forms. The definition of normalized right components is adapted from the same project,
file `POLY/Composition/Luroth.lean`.
-/

public section

namespace Polynomial

section Semiring

variable {R : Type*} [Semiring R] {f h : R[X]}

/-- The **normalized right components** of `f`: the monic polynomials `h` with `h(0) = 0` such
that `f = g.comp h` for some polynomial `g`. -/
def rightComponents (f : R[X]) : Set R[X] :=
  {h | h.Monic ∧ h.coeff 0 = 0 ∧ ∃ g : R[X], f = g.comp h}

/-- `h` is a normalized right component of `f` when it is monic, vanishes at `0`, and `f = g ∘ h`
for some `g`. -/
theorem mem_rightComponents_iff :
    h ∈ rightComponents f ↔ h.Monic ∧ h.coeff 0 = 0 ∧ ∃ g : R[X], f = g.comp h :=
  Iff.rfl

/-- `X` is a normalized right component of every polynomial. -/
@[simp]
theorem X_mem_rightComponents (f : R[X]) : X ∈ rightComponents f :=
  ⟨monic_X, coeff_X_zero, f, comp_X.symm⟩

/-- A polynomial is a normalized right component of itself exactly when it is monic and vanishes
at `0`. -/
@[simp]
theorem self_mem_rightComponents_iff : f ∈ rightComponents f ↔ f.Monic ∧ f.coeff 0 = 0 :=
  ⟨fun hf ↦ ⟨hf.1, hf.2.1⟩, fun hf ↦ ⟨hf.1, hf.2, X, X_comp.symm⟩⟩

end Semiring

section CommSemiring

variable {R : Type*} [CommSemiring R] {f g h : R[X]}

/-- A polynomial is **indecomposable** if it has degree at least `2` and in every decomposition
`f = g.comp h` one of `g`, `h` has degree at most `1`. Over a field this is Schinzel's definition
restricted to degree at least `2`; constant and linear polynomials are not indecomposable. -/
def Indecomposable (f : R[X]) : Prop :=
  2 ≤ f.natDegree ∧ ∀ g h : R[X], f = g.comp h → g.natDegree ≤ 1 ∨ h.natDegree ≤ 1

theorem indecomposable_iff :
    Indecomposable f ↔
      2 ≤ f.natDegree ∧ ∀ g h : R[X], f = g.comp h → g.natDegree ≤ 1 ∨ h.natDegree ≤ 1 :=
  Iff.rfl

theorem Indecomposable.two_le_natDegree (hf : Indecomposable f) : 2 ≤ f.natDegree :=
  hf.1

/-- In a decomposition of an indecomposable polynomial one factor has degree at most `1`. -/
theorem Indecomposable.natDegree_le_one_or_natDegree_le_one (hf : Indecomposable f)
    (hgh : f = g.comp h) : g.natDegree ≤ 1 ∨ h.natDegree ≤ 1 :=
  hf.2 g h hgh

/-- A polynomial of degree at least `2` is decomposable exactly when it is a composite of two
polynomials of degree at least `2`. -/
theorem not_indecomposable_iff (hf : 2 ≤ f.natDegree) :
    ¬Indecomposable f ↔ ∃ g h : R[X], f = g.comp h ∧ 2 ≤ g.natDegree ∧ 2 ≤ h.natDegree := by
  simp only [indecomposable_iff, hf, true_and, not_forall, not_or, not_le, exists_prop,
    Nat.lt_iff_add_one_le]

/-- Over a domain, a polynomial of prime degree is indecomposable. -/
theorem indecomposable_of_natDegree_prime [NoZeroDivisors R] (hf : f.natDegree.Prime) :
    Indecomposable f := by
  refine ⟨hf.two_le, fun g h hgh ↦ ?_⟩
  rw [hgh, natDegree_comp, Nat.prime_mul_iff] at hf
  omega

/-- The composite `g₁ ∘ g₂ ∘ ⋯ ∘ gᵣ` of a list of polynomials; the empty composite is `X`. -/
noncomputable def compList (l : List R[X]) : R[X] :=
  l.foldr comp X

@[simp]
theorem compList_nil : compList ([] : List R[X]) = X :=
  (rfl)

@[simp]
theorem compList_cons (g : R[X]) (l : List R[X]) : compList (g :: l) = g.comp (compList l) :=
  (rfl)

theorem compList_singleton (g : R[X]) : compList [g] = g := by
  simp

/-- The composite of a concatenation is the composite of the composites. -/
@[simp]
theorem compList_append (l₁ l₂ : List R[X]) :
    compList (l₁ ++ l₂) = (compList l₁).comp (compList l₂) := by
  induction l₁ with
  | nil => simp
  | cons g l ih => simp [ih, comp_assoc]

/-- Over a nontrivial ring without zero divisors, the degree of a composite is the product of the
degrees. Nontriviality is needed for the empty composite `X`. -/
@[simp]
theorem natDegree_compList [NoZeroDivisors R] [Nontrivial R] (l : List R[X]) :
    (compList l).natDegree = (l.map natDegree).prod := by
  induction l with
  | nil => simp
  | cons g l ih => simp [natDegree_comp, ih]

/-- `l` is a **complete decomposition** of `f`: its entries are indecomposable and their
composite is `f`. -/
def IsCompleteDecomposition (f : R[X]) (l : List R[X]) : Prop :=
  (∀ g ∈ l, Indecomposable g) ∧ compList l = f

theorem isCompleteDecomposition_iff {l : List R[X]} :
    IsCompleteDecomposition f l ↔ (∀ g ∈ l, Indecomposable g) ∧ compList l = f :=
  Iff.rfl

theorem IsCompleteDecomposition.indecomposable {l : List R[X]}
    (hl : IsCompleteDecomposition f l) {g : R[X]} (hg : g ∈ l) : Indecomposable g :=
  hl.1 g hg

theorem IsCompleteDecomposition.compList_eq {l : List R[X]} (hl : IsCompleteDecomposition f l) :
    compList l = f :=
  hl.2

/-- The empty list is a complete decomposition exactly of `X`. -/
@[simp]
theorem isCompleteDecomposition_nil_iff : IsCompleteDecomposition f [] ↔ f = X := by
  simp [isCompleteDecomposition_iff, eq_comm]

/-- A one-entry list `[g]` is a complete decomposition of `f` exactly when `g = f` is
indecomposable. -/
@[simp]
theorem isCompleteDecomposition_singleton_iff :
    IsCompleteDecomposition f [g] ↔ Indecomposable g ∧ g = f := by
  simp [isCompleteDecomposition_iff]

/-- Concatenating complete decompositions of `g` and `h` gives one of `g.comp h`. -/
theorem IsCompleteDecomposition.append {l₁ l₂ : List R[X]} (h₁ : IsCompleteDecomposition g l₁)
    (h₂ : IsCompleteDecomposition h l₂) : IsCompleteDecomposition (g.comp h) (l₁ ++ l₂) :=
  ⟨fun p hp ↦ (List.mem_append.mp hp).elim (h₁.indecomposable) (h₂.indecomposable), by
    rw [compList_append, h₁.compList_eq, h₂.compList_eq]⟩

/-- `l₁ ++ l₂` is a complete decomposition of `f` exactly when `f = g ∘ h` where `l₁` and `l₂` are
complete decompositions of `g` and `h`. -/
theorem isCompleteDecomposition_append_iff {l₁ l₂ : List R[X]} :
    IsCompleteDecomposition f (l₁ ++ l₂) ↔ ∃ g h : R[X], IsCompleteDecomposition g l₁ ∧
      IsCompleteDecomposition h l₂ ∧ g.comp h = f := by
  refine ⟨fun H ↦ ⟨compList l₁, compList l₂, ⟨fun p hp ↦ ?_, rfl⟩, ⟨fun p hp ↦ ?_, rfl⟩, ?_⟩, ?_⟩
  · exact H.indecomposable (List.mem_append_left l₂ hp)
  · exact H.indecomposable (List.mem_append_right l₁ hp)
  · rw [← compList_append, H.compList_eq]
  · rintro ⟨g, h, h₁, h₂, rfl⟩
    exact h₁.append h₂

/-- Over a domain, a complete decomposition of a polynomial of degree one is empty. -/
theorem IsCompleteDecomposition.eq_nil_of_natDegree_eq_one [NoZeroDivisors R] {l : List R[X]}
    (hl : IsCompleteDecomposition f l) (hf : f.natDegree = 1) : l = [] := by
  rcases l with - | ⟨g, l⟩
  · rfl
  · rw [← hl.compList_eq, compList_cons, natDegree_comp] at hf
    have := (hl.indecomposable List.mem_cons_self).two_le_natDegree
    have := Nat.eq_one_of_mul_eq_one_right hf
    omega

/-- Over a domain, every polynomial of degree at least `2` has a complete decomposition. -/
theorem exists_isCompleteDecomposition [NoZeroDivisors R] (hf : 2 ≤ f.natDegree) :
    ∃ l, IsCompleteDecomposition f l := by
  induction hn : f.natDegree using Nat.strong_induction_on generalizing f with
  | _ n ih =>
    by_cases hi : Indecomposable f
    · exact ⟨[f], by simpa using hi⟩
    obtain ⟨g, h, rfl, hg, hh⟩ := (not_indecomposable_iff hf).mp hi
    rw [natDegree_comp] at hn
    obtain ⟨lg, hlg⟩ := ih g.natDegree (by subst hn; nlinarith) hg rfl
    obtain ⟨lh, hlh⟩ := ih h.natDegree (by subst hn; nlinarith) hh rfl
    exact ⟨lg ++ lh, hlg.append hlh⟩

end CommSemiring

section Field

variable {K : Type*} [Field K] {f l : K[X]}

/-- Over a field, composing an indecomposable polynomial on the left with a polynomial of degree
one keeps it indecomposable. -/
private theorem Indecomposable.comp_left (hf : Indecomposable f) (hl : l.natDegree = 1) :
    Indecomposable (l.comp f) := by
  obtain ⟨l', hl', -, hl'l⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  refine ⟨by simpa [natDegree_comp, hl] using hf.two_le_natDegree, fun g h hgh ↦ ?_⟩
  have hf' : f = (l'.comp g).comp h := by rw [comp_assoc, ← hgh, ← comp_assoc, hl'l, X_comp]
  simpa [natDegree_comp, hl'] using hf.natDegree_le_one_or_natDegree_le_one hf'

/-- Over a field, composing an indecomposable polynomial on the right with a polynomial of degree
one keeps it indecomposable. -/
private theorem Indecomposable.comp_right (hf : Indecomposable f) (hl : l.natDegree = 1) :
    Indecomposable (f.comp l) := by
  obtain ⟨l', hl', hll', -⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  refine ⟨by simpa [natDegree_comp, hl] using hf.two_le_natDegree, fun g h hgh ↦ ?_⟩
  have hf' : f = g.comp (h.comp l') := by rw [← comp_assoc, ← hgh, comp_assoc, hll', comp_X]
  simpa [natDegree_comp, hl'] using hf.natDegree_le_one_or_natDegree_le_one hf'

/-- Over a field, `l.comp f` with `l` of degree one is indecomposable exactly when `f` is
(Schinzel, §1.3, Corollary 2). -/
theorem indecomposable_comp_iff_left (hl : l.natDegree = 1) :
    Indecomposable (l.comp f) ↔ Indecomposable f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp_left hl⟩
  obtain ⟨l', hl', -, hl'l⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  simpa [← comp_assoc, hl'l] using hf.comp_left hl'

/-- Over a field, `f.comp l` with `l` of degree one is indecomposable exactly when `f` is
(Schinzel, §1.3, Corollary 2). -/
theorem indecomposable_comp_iff_right (hl : l.natDegree = 1) :
    Indecomposable (f.comp l) ↔ Indecomposable f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.comp_right hl⟩
  obtain ⟨l', hl', hll', -⟩ := exists_comp_eq_X_of_natDegree_eq_one hl
  simpa [comp_assoc, hll'] using hf.comp_right hl'

end Field

end Polynomial
