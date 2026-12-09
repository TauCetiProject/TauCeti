/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Matching.Polynomial

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Matching polynomials of disjoint unions

Matching polynomials multiply over finite disjoint unions. Deleting a vertex changes only the
factor of its summand. These formulas apply to the branches of a rooted path tree.
-/

public section

open Set

namespace SimpleGraph

variable {V W : Type*}

/-- In an induced subgraph of a disjoint sum, the matching polynomial is the product of the
matching polynomials of the induced subgraphs in each summand. -/
theorem matchingPolynomial_induce_sum [Finite V] [Finite W] (G : SimpleGraph V)
    (H : SimpleGraph W) (s : Set (V ⊕ W)) :
    ((G ⊕g H).induce s).matchingPolynomial =
      (G.induce (Sum.inl ⁻¹' s)).matchingPolynomial *
        (H.induce (Sum.inr ⁻¹' s)).matchingPolynomial := by
  let e : (G ⊕g H).induce s ≃g (G.induce (Sum.inl ⁻¹' s) ⊕g H.induce (Sum.inr ⁻¹' s)) :=
    { toEquiv := Equiv.subtypeSum
      map_rel_iff' := by rintro ⟨x | x, hx⟩ ⟨y | y, hy⟩ <;> rfl }
  rw [e.matchingPolynomial_eq, matchingPolynomial_sum]

section Sigma

variable {ι : Type*} {A : ι → Type*} (F : ∀ i, SimpleGraph (A i))

/-- The matching polynomial of a finite disjoint union is the product of those of its summands. -/
theorem matchingPolynomial_iSup_map_sigmaMk [Fintype ι] [∀ i, Finite (A i)] :
    (⨆ i, (F i).map (Function.Embedding.sigmaMk i)).matchingPolynomial =
      ∏ i, (F i).matchingPolynomial := by
  classical
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing ι with
  | ind n ih =>
    by_cases he : Nonempty ι
    · obtain ⟨i⟩ := he
      have hlt : Nat.card {j : ι // j ≠ i} < n := by
        rw [← hn]
        exact Set.ncard_lt_card (s := ({i}ᶜ : Set ι)) (by simp)
      rw [← (sumIsoiSupMapSigmaMk F i).matchingPolynomial_eq, matchingPolynomial_sum,
        Fintype.prod_eq_mul_prod_subtype_ne _ i]
      rw [ih _ hlt (fun j : {j : ι // j ≠ i} ↦ F j.val) rfl]
    · have : IsEmpty ι := not_nonempty_iff.mp he
      rw [matchingPolynomial_of_isEmpty, Finset.prod_of_isEmpty]

/-- Deleting a vertex of a finite disjoint union affects only the matching polynomial of
the summand containing that vertex. -/
theorem matchingPolynomial_induce_compl_singleton_iSup_map_sigmaMk [Finite ι]
    [∀ i, Finite (A i)] (i : ι) (a : A i) :
    ((⨆ j, (F j).map (Function.Embedding.sigmaMk j)).induce
      ({⟨i, a⟩}ᶜ : Set (Σ j, A j))).matchingPolynomial =
        ((F i).induce ({a}ᶜ : Set (A i))).matchingPolynomial *
          ∏ᶠ j : {j // j ≠ i}, (F j.val).matchingPolynomial := by
  classical
  have := Fintype.ofFinite ι
  let e := sumIsoiSupMapSigmaMk F i
  have he : e '' ({Sum.inl a}ᶜ : Set (A i ⊕ Σ j : {j // j ≠ i}, A j.val)) =
      ({⟨i, a⟩}ᶜ : Set (Σ j, A j)) := by
    rw [image_compl_eq e.bijective, image_singleton, sumIsoiSupMapSigmaMk_apply_inl]
  have hbij : Set.BijOn e ({Sum.inl a}ᶜ) ({⟨i, a⟩}ᶜ) :=
    he ▸ e.injective.injOn.bijOn_image
  rw [← (e.induce hbij).matchingPolynomial_eq,
    matchingPolynomial_induce_sum]
  have hinl : Sum.inl ⁻¹' ({Sum.inl a}ᶜ : Set (A i ⊕ Σ j : {j // j ≠ i}, A j.val)) =
      ({a}ᶜ : Set (A i)) := by ext; simp
  have hinr : Sum.inr ⁻¹' ({Sum.inl a}ᶜ : Set (A i ⊕ Σ j : {j // j ≠ i}, A j.val)) =
      Set.univ := by ext; simp
  rw [hinl, hinr, (induceUnivIso _).matchingPolynomial_eq,
    matchingPolynomial_iSup_map_sigmaMk, finprod_eq_prod_of_fintype]

end Sigma

end SimpleGraph
