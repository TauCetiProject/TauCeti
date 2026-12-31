/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.Data.Set.Finite.Lattice

/-!
# Partial elementary sets of pairs

A set `G ⊆ M × N` of pairs is *partial elementary*
(`FirstOrder.Language.PartialElementary`) when the first coordinates of finitely many pairs of
`G` satisfy a formula exactly when their second coordinates do. Such a set is the graph of an
injective partial map preserving all formulas with parameters in its domain, a *partial elementary
map* in the sense of Marker, *Model Theory: An Introduction*, §4.3.

Tuples of first and second coordinates of pairs of a partial elementary set satisfy the same
formulas, and the pairs of two tuples satisfying the same formulas form a partial elementary set.
The empty set is partial elementary exactly between elementarily equivalent structures. Passing to
a subset and swapping coordinates preserve the notion, and the union of a nonempty directed family
of partial elementary sets is partial elementary. The graph of an elementary embedding is partial
elementary, and a partial elementary set defined at every point contains such a graph.
-/

public section

namespace FirstOrder.Language

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]

variable (L) in
/-- A set `G` of pairs is partial elementary when the first coordinates of the pairs satisfy a
formula with variables in `G` exactly when the second coordinates do. -/
def PartialElementary (G : Set (M × N)) : Prop :=
  ∀ φ : L.Formula G, φ.Realize (fun p => p.val.1) ↔ φ.Realize (fun p => p.val.2)

/-- Unfolds `FirstOrder.Language.PartialElementary`. -/
theorem partialElementary_iff {G : Set (M × N)} :
    L.PartialElementary G ↔
      ∀ φ : L.Formula G, φ.Realize (fun p => p.val.1) ↔ φ.Realize (fun p => p.val.2) :=
  Iff.rfl

/-- Tuples of first and second coordinates of pairs of a partial elementary set satisfy the same
formulas. -/
theorem PartialElementary.realize_iff {G : Set (M × N)} (hG : L.PartialElementary G) {α : Type*}
    (φ : L.Formula α) {a : α → M} {b : α → N} (h : ∀ i, (a i, b i) ∈ G) :
    φ.Realize a ↔ φ.Realize b := by
  have hφ := hG (φ.relabel fun i => ⟨(a i, b i), h i⟩)
  rw [Formula.realize_relabel, Formula.realize_relabel] at hφ
  exact hφ

/-- The set of pairs `(a i, b i)` is partial elementary exactly when the tuples `a` and `b` satisfy
the same formulas. -/
theorem partialElementary_range_iff {ι : Type*} {a : ι → M} {b : ι → N} :
    L.PartialElementary (Set.range fun i => (a i, b i)) ↔
      ∀ φ : L.Formula ι, φ.Realize a ↔ φ.Realize b := by
  refine ⟨fun hG φ => hG.realize_iff φ fun i => ⟨i, rfl⟩, fun h φ => ?_⟩
  choose s hs using fun p : Set.range (fun i => (a i, b i)) => p.property
  have hφ := h (φ.relabel s)
  rw [Formula.realize_relabel, Formula.realize_relabel] at hφ
  convert hφ using 2 <;> funext p <;> rw [← hs p] <;> rfl

/-- A subset of a partial elementary set is partial elementary. -/
theorem PartialElementary.mono {G H : Set (M × N)} (hG : L.PartialElementary G) (hHG : H ⊆ G) :
    L.PartialElementary H := fun φ =>
  hG.realize_iff φ fun p => hHG p.property

/-- Structures with a partial elementary set of pairs between them are elementarily equivalent. -/
theorem PartialElementary.elementarilyEquivalent {G : Set (M × N)} (hG : L.PartialElementary G) :
    M ≅[L] N := elementarilyEquivalent_iff.2 fun φ => by
  have hφ := hG (φ.relabel Empty.elim)
  simpa only [Sentence.Realize, Formula.realize_relabel, Unique.eq_default] using hφ

/-- The empty set of pairs is partial elementary exactly when the structures are elementarily
equivalent. -/
@[simp]
theorem partialElementary_empty_iff :
    L.PartialElementary (∅ : Set (M × N)) ↔ M ≅[L] N := by
  refine ⟨PartialElementary.elementarilyEquivalent, fun h φ => ?_⟩
  have hφ := h.realize_sentence (φ.relabel fun p => p.property.elim)
  simp only [Sentence.Realize, Formula.realize_relabel] at hφ
  convert hφ using 2 <;> exact funext fun p => p.property.elim

/-- Two pairs of a partial elementary set have the same first coordinate exactly when they have
the same second coordinate. -/
theorem PartialElementary.fst_eq_iff {G : Set (M × N)} (hG : L.PartialElementary G)
    {p q : M × N} (hp : p ∈ G) (hq : q ∈ G) : p.1 = q.1 ↔ p.2 = q.2 := by
  simpa using hG ((Term.var ⟨p, hp⟩).equal (Term.var ⟨q, hq⟩))

/-- Swapping the coordinates of a partial elementary set gives a partial elementary set. -/
theorem PartialElementary.swap {G : Set (M × N)} (hG : L.PartialElementary G) :
    L.PartialElementary (Prod.swap ⁻¹' G) := fun φ =>
  (hG.realize_iff φ (a := fun p => p.val.2) (b := fun p => p.val.1) fun p => p.property).symm

/-- Swapping the coordinates of a set of pairs does not change whether it is partial elementary. -/
@[simp]
theorem partialElementary_preimage_swap_iff {G : Set (M × N)} :
    L.PartialElementary (Prod.swap ⁻¹' G) ↔ L.PartialElementary G :=
  ⟨fun hG => hG.swap, PartialElementary.swap⟩

/-- The union of a nonempty directed family of partial elementary sets is partial elementary: a
formula has finitely many free variables, which lie in one member of the family. -/
theorem partialElementary_sUnion {C : Set (Set (M × N))} (hC : DirectedOn (· ⊆ ·) C)
    (hne : C.Nonempty) (h : ∀ G ∈ C, L.PartialElementary G) :
    L.PartialElementary (⋃₀ C) := by
  classical
  intro φ
  obtain ⟨G, hGC, hsG⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
    hC ((φ.freeVarFinset.finite_toSet).image Subtype.val)
    (by rintro _ ⟨x, -, rfl⟩; exact x.property)
  let f : φ.freeVarFinset → G := fun x => ⟨x.val.val, hsG ⟨x.val, x.property, rfl⟩⟩
  have hφ := h G hGC (φ.restrictFreeVar f)
  exact (BoundedFormula.realize_restrictFreeVar (f := f) _ fun _ => rfl).symm.trans
    (hφ.trans (BoundedFormula.realize_restrictFreeVar (f := f) _ fun _ => rfl))

/-- The graph of an elementary embedding is partial elementary. -/
theorem ElementaryEmbedding.partialElementary_range (f : M ↪ₑ[L] N) :
    L.PartialElementary (Set.range fun x => (x, f x)) := fun φ => by
  rw [← f.map_formula φ]
  convert Iff.rfl using 2
  funext ⟨_, x, rfl⟩
  rfl

/-- A partial elementary set of pairs defined at every point of `M` contains the graph of an
elementary embedding. -/
theorem PartialElementary.exists_elementaryEmbedding {G : Set (M × N)}
    (hG : L.PartialElementary G) (hdom : ∀ x, ∃ y, (x, y) ∈ G) :
    ∃ f : M ↪ₑ[L] N, ∀ x, (x, f x) ∈ G := by
  choose f hf using hdom
  exact ⟨⟨f, fun n φ v => (hG.realize_iff φ fun i => hf (v i)).symm⟩, hf⟩

end FirstOrder.Language
