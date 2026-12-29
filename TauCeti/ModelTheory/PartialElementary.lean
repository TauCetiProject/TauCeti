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

The empty set is partial elementary between elementarily equivalent structures, swapping
coordinates preserves the notion, the union of a nonempty chain of partial elementary sets is
partial elementary, and a partial elementary set defined at every point contains the graph of an
elementary embedding.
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

/-- The empty set of pairs is partial elementary between elementarily equivalent structures. -/
theorem partialElementary_empty (h : M ≅[L] N) :
    L.PartialElementary (∅ : Set (M × N)) := fun φ => by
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
    L.PartialElementary (Prod.swap ⁻¹' G) := fun φ => by
  have hφ := hG (φ.relabel fun p => ⟨p.val.swap, p.property⟩)
  rw [Formula.realize_relabel, Formula.realize_relabel] at hφ
  exact hφ.symm

/-- The union of a nonempty chain of partial elementary sets is partial elementary: a formula
has finitely many free variables, which lie in one member of the chain. -/
theorem partialElementary_sUnion {C : Set (Set (M × N))} (hC : IsChain (· ⊆ ·) C)
    (hne : C.Nonempty) (h : ∀ G ∈ C, L.PartialElementary G) :
    L.PartialElementary (⋃₀ C) := by
  classical
  intro φ
  obtain ⟨G, hGC, hsG⟩ := DirectedOn.exists_mem_subset_of_finite_of_subset_sUnion hne
    hC.directedOn ((φ.freeVarFinset.finite_toSet).image Subtype.val)
    (by rintro _ ⟨x, -, rfl⟩; exact x.property)
  let f : φ.freeVarFinset → G := fun x => ⟨x.val.val, hsG ⟨x.val, x.property, rfl⟩⟩
  have hφ := h G hGC (φ.restrictFreeVar f)
  exact (BoundedFormula.realize_restrictFreeVar (f := f) _ fun _ => rfl).symm.trans
    (hφ.trans (BoundedFormula.realize_restrictFreeVar (f := f) _ fun _ => rfl))

/-- A partial elementary set of pairs defined at every point of `M` contains the graph of an
elementary embedding. -/
theorem PartialElementary.exists_elementaryEmbedding {G : Set (M × N)}
    (hG : L.PartialElementary G) (hdom : ∀ x, ∃ y, (x, y) ∈ G) :
    ∃ f : M ↪ₑ[L] N, ∀ x, (x, f x) ∈ G := by
  choose f hf using hdom
  refine ⟨⟨f, fun n φ v => ?_⟩, hf⟩
  have hφ := hG (φ.relabel fun i => ⟨(v i, f (v i)), hf (v i)⟩)
  rw [Formula.realize_relabel, Formula.realize_relabel] at hφ
  exact hφ.symm

end FirstOrder.Language
