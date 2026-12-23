/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Isomorphisms in preadditive categories

In a preadditive category the negative `-f` of an isomorphism `f` is an isomorphism, with
inverse `-inv f` (`CategoryTheory.Preadditive.isIso_neg`).

Bijective precomposition on a family detects an isomorphism when both endpoint identities
are finite sums of composites through its members
(`CategoryTheory.Preadditive.isIso_of_bijective_comp_of_sum_comp_eq_id`).
-/

public section

namespace CategoryTheory.Preadditive

variable {C : Type*} [Category* C] [Preadditive C]

/-- The negative of an isomorphism in a preadditive category is an isomorphism. -/
instance isIso_neg {P Q : C} (f : P ⟶ Q) [IsIso f] : IsIso (-f) :=
  ⟨-inv f, by simp, by simp⟩

/-- A morphism is an isomorphism if precomposition with it is bijective on morphisms to
members of a family through which both identities have finite decompositions. -/
theorem isIso_of_bijective_comp_of_sum_comp_eq_id {ι : Type*} {S : ι → C} {U V : C}
    (m : U ⟶ V)
    (hU : ∃ (K : Type) (_ : Fintype K) (s : K → ι)
      (p : ∀ k, U ⟶ S (s k)) (q : ∀ k, S (s k) ⟶ U), ∑ k, p k ≫ q k = 𝟙 U)
    (hV : ∃ (L : Type) (_ : Fintype L) (s : L → ι)
      (p : ∀ k, V ⟶ S (s k)) (q : ∀ k, S (s k) ⟶ V), ∑ k, p k ≫ q k = 𝟙 V)
    (hf : ∀ c, Function.Bijective (fun x : V ⟶ S c ↦ m ≫ x)) : IsIso m := by
  classical
  obtain ⟨K, _, s, p, q, hpq⟩ := hU
  let t (k : K) := Classical.choose ((hf (s k)).surjective (p k))
  have ht (k : K) : m ≫ t k = p k := Classical.choose_spec ((hf (s k)).surjective (p k))
  let g : V ⟶ U := ∑ k : K, t k ≫ q k
  have hleft : m ≫ g = 𝟙 U := by
    simp only [g, Preadditive.comp_sum, ← Category.assoc, ht]
    exact hpq
  have hright : g ≫ m = 𝟙 V := by
    obtain ⟨L, _, s', p', q', hpq'⟩ := hV
    have hc (k : L) : (g ≫ m) ≫ p' k = p' k := by
      apply (hf (s' k)).injective
      simp only [← Category.assoc, hleft, Category.id_comp]
    calc
      g ≫ m = (g ≫ m) ≫ 𝟙 V := (Category.comp_id _).symm
      _ = ∑ k : L, p' k ≫ q' k := by
        rw [← hpq']
        simp only [Preadditive.comp_sum, ← Category.assoc, hc]
      _ = 𝟙 V := hpq'
  exact ⟨g, hleft, hright⟩

end CategoryTheory.Preadditive
