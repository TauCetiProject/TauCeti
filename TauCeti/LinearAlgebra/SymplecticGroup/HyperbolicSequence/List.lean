/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.SymplecticGroup

/-!
# Lists of hyperbolic pairs

Let `B` be an alternating form on a module `M`. A hyperbolic sequence
`(x₁, y₁), …, (x_k, y_k)` consists of mutually orthogonal hyperbolic pairs, normalised by
`B yᵢ xᵢ = 1`. This file describes these sequences as lists of elements of `M × M`, by the predicate
`LinearMap.BilinForm.IsHyperbolicList`. Lists suit the semi-simplicial set of all hyperbolic
sequences of `B`, whose faces delete one pair: its simplices are the words in the alphabet `M × M`
which satisfy the predicate, and deleting letters stays within them
(`LinearMap.BilinForm.IsHyperbolicList.sublist`).

With the normalisation `B yᵢ xᵢ = 1`, the Gram matrix of the family `x₁, …, x_k, y₁, …, y_k` is the
standard symplectic matrix `Matrix.J`
(`LinearMap.BilinForm.IsAlt.isHyperbolicList_iff_forall_apply_eq_J`), so that hyperbolic lists in
`R^{2g}` are the hyperbolic sequences on which the symplectic group acts transitively
(`TauCeti.exists_mem_symplecticGroup_mulVec_eq`).

## Main definitions

* `LinearMap.BilinForm.IsHyperbolicList B l`: the list `l` of pairs of vectors consists of mutually
  orthogonal hyperbolic pairs.

## Main results

* `LinearMap.BilinForm.isHyperbolicList_append`: a concatenation is hyperbolic exactly when both
  lists are and their pairs are mutually orthogonal.
* `LinearMap.BilinForm.IsHyperbolicList.sublist`: the condition passes to sublists.
* `LinearMap.BilinForm.IsRefl.isHyperbolicList_perm`: for a reflexive form it does not depend on the
  order of the list.
* `LinearMap.BilinForm.IsAlt.isHyperbolicList_ofFn_iff`: a family indexed by `Fin k ⊕ Fin k` gives a
  hyperbolic list exactly when its Gram matrix is `Matrix.J`.

## References

* B. Mirzaii and W. van der Kallen, *Homology stability for unitary groups*, Doc. Math. 7 (2002),
  143–166, Section 3.
-/

public section

namespace LinearMap.BilinForm

section Semiring

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {B : LinearMap.BilinForm R M} {l l' : List (M × M)}

variable (B) in
/-- A list of pairs of vectors `(xᵢ, yᵢ)` is a **hyperbolic list** for the form `B` when
`B yᵢ xᵢ = 1` for every `i` and, for `i < j`, both vectors `xᵢ` and `yᵢ` are orthogonal to both
vectors `xⱼ` and `yⱼ`. For an alternating form this says that the pairs are hyperbolic and mutually
orthogonal. -/
def IsHyperbolicList (l : List (M × M)) : Prop :=
  (∀ a ∈ l, B a.2 a.1 = 1) ∧
    l.Pairwise fun a b ↦ (B a.1 b.1 = 0 ∧ B a.1 b.2 = 0) ∧ B a.2 b.1 = 0 ∧ B a.2 b.2 = 0

theorem isHyperbolicList_iff :
    B.IsHyperbolicList l ↔ (∀ a ∈ l, B a.2 a.1 = 1) ∧
      l.Pairwise fun a b ↦ (B a.1 b.1 = 0 ∧ B a.1 b.2 = 0) ∧ B a.2 b.1 = 0 ∧ B a.2 b.2 = 0 :=
  Iff.rfl

variable (B) in
@[simp]
theorem isHyperbolicList_nil : B.IsHyperbolicList [] := by
  simp [isHyperbolicList_iff]

/-- Prepending a pair to a hyperbolic list. -/
@[simp]
theorem isHyperbolicList_cons {a : M × M} :
    B.IsHyperbolicList (a :: l) ↔ B a.2 a.1 = 1 ∧
      (∀ b ∈ l, (B a.1 b.1 = 0 ∧ B a.1 b.2 = 0) ∧ B a.2 b.1 = 0 ∧ B a.2 b.2 = 0) ∧
        B.IsHyperbolicList l := by
  simp only [isHyperbolicList_iff, List.forall_mem_cons, List.pairwise_cons]
  tauto

theorem isHyperbolicList_singleton {a : M × M} : B.IsHyperbolicList [a] ↔ B a.2 a.1 = 1 := by
  simp

/-- The concatenation of two lists is hyperbolic exactly when both lists are and every pair of the
first is orthogonal to every pair of the second. -/
theorem isHyperbolicList_append :
    B.IsHyperbolicList (l ++ l') ↔ B.IsHyperbolicList l ∧ B.IsHyperbolicList l' ∧
      ∀ a ∈ l, ∀ b ∈ l', (B a.1 b.1 = 0 ∧ B a.1 b.2 = 0) ∧ B a.2 b.1 = 0 ∧ B a.2 b.2 = 0 := by
  simp only [isHyperbolicList_iff, List.forall_mem_append, List.pairwise_append]
  tauto

/-- A sublist of a hyperbolic list is hyperbolic. -/
theorem IsHyperbolicList.sublist (h : B.IsHyperbolicList l) (hl : l'.Sublist l) :
    B.IsHyperbolicList l' :=
  ⟨fun a ha ↦ h.1 a (hl.subset ha), h.2.sublist hl⟩

/-- For a reflexive form, such as an alternating one, whether a list is hyperbolic does not depend
on the order of its pairs. -/
theorem IsRefl.isHyperbolicList_perm (hB : B.IsRefl) (hl : l.Perm l') :
    B.IsHyperbolicList l ↔ B.IsHyperbolicList l' := by
  rw [isHyperbolicList_iff, isHyperbolicList_iff, hl.pairwise_iff fun h ↦
    ⟨⟨hB _ _ h.1.1, hB _ _ h.2.1⟩, hB _ _ h.1.2, hB _ _ h.2.2⟩]
  simp [hl.mem_iff]

/-- A map which preserves the forms on a set containing the vectors of a list preserves and reflects
whether the list is hyperbolic. -/
theorem isHyperbolicList_map_iff {C : LinearMap.BilinForm R N} {f : M → N} {s : Set M}
    (hl : ∀ a ∈ l, a.1 ∈ s ∧ a.2 ∈ s) (hf : ∀ x ∈ s, ∀ y ∈ s, C (f x) (f y) = B x y) :
    C.IsHyperbolicList (l.map (Prod.map f f)) ↔ B.IsHyperbolicList l := by
  rw [isHyperbolicList_iff, isHyperbolicList_iff, List.forall_mem_map, List.pairwise_map]
  refine and_congr (forall₂_congr fun a ha ↦ ?_) (List.Pairwise.iff_of_mem fun {a b} ha hb ↦ ?_)
  · simp [hf _ (hl a ha).2 _ (hl a ha).1]
  · simp [hf _ (hl a ha).1 _ (hl b hb).1, hf _ (hl a ha).1 _ (hl b hb).2,
      hf _ (hl a ha).2 _ (hl b hb).1, hf _ (hl a ha).2 _ (hl b hb).2]

end Semiring

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {B : LinearMap.BilinForm R M}
  {l : List (M × M)}

/-- **The Gram matrix of a hyperbolic list.** A family `v` of vectors indexed by `Fin k ⊕ Fin k`
defines a hyperbolic list of pairs `(v (inl i), v (inr i))` for an alternating form exactly when its
Gram matrix is the standard symplectic matrix `Matrix.J`. -/
theorem IsAlt.isHyperbolicList_ofFn_iff (hB : B.IsAlt) {k : ℕ} {v : Fin k ⊕ Fin k → M} :
    B.IsHyperbolicList (List.ofFn fun i ↦ (v (.inl i), v (.inr i))) ↔
      ∀ a b, B (v a) (v b) = Matrix.J (Fin k) R a b := by
  simp only [isHyperbolicList_iff, List.forall_mem_ofFn_iff, List.pairwise_ofFn]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h ↦ ⟨fun i ↦ by simp [h, Matrix.J], fun i j hij ↦ by
    simp [h, Matrix.J, hij.ne]⟩⟩
  have h₃ (i : Fin k) : B (v (.inl i)) (v (.inr i)) = -1 := by rw [← hB.neg_eq, h₁]
  have h₄ {i j : Fin k} (hij : i ≠ j) : (B (v (.inl i)) (v (.inl j)) = 0 ∧
      B (v (.inl i)) (v (.inr j)) = 0) ∧ B (v (.inr i)) (v (.inl j)) = 0 ∧
        B (v (.inr i)) (v (.inr j)) = 0 := by
    obtain hij | hij := hij.lt_or_gt
    · exact h₂ hij
    · have h := h₂ hij
      exact ⟨⟨hB.isRefl _ _ h.1.1, hB.isRefl _ _ h.2.1⟩, hB.isRefl _ _ h.1.2, hB.isRefl _ _ h.2.2⟩
  rintro (i | i) (j | j) <;> obtain rfl | hij := eq_or_ne i j <;>
    simp [Matrix.J, hB.self_eq_zero, *]

/-- A list of pairs is hyperbolic for an alternating form exactly when the Gram matrix of the family
of its first and second components is the standard symplectic matrix `Matrix.J`. -/
theorem IsAlt.isHyperbolicList_iff_forall_apply_eq_J (hB : B.IsAlt) :
    B.IsHyperbolicList l ↔ ∀ a b : Fin l.length ⊕ Fin l.length,
      B (Sum.elim (fun i ↦ l[i].1) (fun i ↦ l[i].2) a)
        (Sum.elim (fun i ↦ l[i].1) (fun i ↦ l[i].2) b) = Matrix.J (Fin l.length) R a b := by
  rw [← hB.isHyperbolicList_ofFn_iff]
  simp

end LinearMap.BilinForm
