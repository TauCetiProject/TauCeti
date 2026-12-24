/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.EulerPoincare
public import Mathlib.Data.Finset.Grade

/-!
# Collapse preserves the Euler characteristic

An elementary collapse deletes a free pair `σ ⋖ τ`: two faces whose numbers of vertices differ by
one, so their contributions `(-1) ^ dim σ` and `(-1) ^ dim τ` to the Euler characteristic cancel.
Hence collapses preserve `PreAbstractSimplicialComplex.eulerChar`, and a collapsible complex has
Euler characteristic `1`. Collapse is not used to compare complexes beyond this count.

## Main results

* `PreAbstractSimplicialComplex.ElementaryCollapsesTo.eulerChar_eq`: an elementary collapse
  preserves the Euler characteristic.
* `PreAbstractSimplicialComplex.CollapsesTo.eulerChar_eq`: so does a collapse sequence.
* `PreAbstractSimplicialComplex.Collapsible.eulerChar_eq_one`: a collapsible complex has Euler
  characteristic `1`.

## References

* D. Kozlov, *Combinatorial Algebraic Topology*, Springer (2008), Definition 3.18 (Euler
  characteristic as the alternating count of simplices) and Definition 6.13 (elementary collapse:
  removing a maximal simplex together with a codimension-one face lying in no other maximal
  simplex).
-/

public section

namespace PreAbstractSimplicialComplex

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι}

/-- An elementary collapse preserves the Euler characteristic: the deleted free pair `σ ⋖ τ`
contributes `(-1) ^ (#σ + 1) + (-1) ^ (#σ + 2) = 0`. -/
theorem ElementaryCollapsesTo.eulerChar_eq (h : ElementaryCollapsesTo K L) :
    L.eulerChar = K.eulerChar := by
  obtain ⟨σ, τ, hfree, hcov, hmem⟩ := h.exists_pair
  replace hcov : σ ⋖ τ := hcov
  have hK : K.faces = insert σ (insert τ L.faces) := by
    ext ω
    rw [Set.mem_insert_iff, Set.mem_insert_iff, mem_faces, mem_faces, hmem]
    constructor
    · intro hω
      by_cases h₁ : ω = σ
      · exact Or.inl h₁
      by_cases h₂ : ω = τ
      · exact Or.inr (Or.inl h₂)
      exact Or.inr (Or.inr ⟨hω, h₁, h₂⟩)
    · rintro (rfl | rfl | ⟨hω, -, -⟩)
      exacts [hfree.lower_mem, hfree.upper_mem, hω]
  have hτL : τ ∉ L.faces := fun hτ => ((hmem τ).mp hτ).2.2 rfl
  have hσ : σ ∉ insert τ L.faces := by
    rw [Set.mem_insert_iff]
    exact fun h' => h'.elim (CovBy.lt hcov).ne fun hσ => ((hmem σ).mp hσ).2.1 rfl
  have hcard : τ.card = σ.card + 1 := (Nat.covBy_iff_add_one_eq.mp (CovBy.card_finset hcov)).symm
  have hsupp : Function.support (fun ω : Finset ι => (-1 : ℤ) ^ (ω.card + 1)) = Set.univ :=
    Set.eq_univ_of_forall fun ω => by simp
  by_cases hL : L.faces.Finite
  · rw [eulerChar_def, eulerChar_def, hK, finsum_mem_insert _ hσ (hL.insert τ),
      finsum_mem_insert _ hτL hL, hcard]
    ring
  · have hKinf : K.faces.Infinite := fun hKf =>
      hL (hKf.subset (hK ▸ (Set.subset_insert τ _).trans (Set.subset_insert σ _)))
    rw [eulerChar_def, eulerChar_def,
      finsum_mem_eq_zero_of_infinite (s := L.faces) (by rwa [hsupp, Set.inter_univ]),
      finsum_mem_eq_zero_of_infinite (s := K.faces) (by rwa [hsupp, Set.inter_univ])]

/-- A collapse sequence preserves the Euler characteristic. -/
theorem CollapsesTo.eulerChar_eq (h : CollapsesTo K L) : L.eulerChar = K.eulerChar :=
  h.property_of_elementaryCollapsesTo (p := fun B => B.eulerChar = K.eulerChar)
    (fun _ _ hAB hA => hAB.eulerChar_eq.trans hA) rfl

/-- The one-vertex complex has Euler characteristic `1`. -/
theorem eulerChar_point (v : ι) : (point v).eulerChar = 1 := by
  have hfaces : (point v).faces = {{v}} := Set.ext fun _ => mem_point
  rw [eulerChar_def, hfaces, finsum_mem_singleton]
  simp

/-- A collapsible complex has Euler characteristic `1`. -/
theorem Collapsible.eulerChar_eq_one (h : Collapsible K) : K.eulerChar = 1 := by
  obtain ⟨v, hv⟩ := collapsible_iff.mp h
  rw [← hv.eulerChar_eq, eulerChar_point]

end PreAbstractSimplicialComplex
