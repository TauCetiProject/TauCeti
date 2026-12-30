/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-!
# Isomorphisms in preadditive categories

In a preadditive category the negative `-f` of an isomorphism `f` is an isomorphism, with
inverse `-inv f` (`CategoryTheory.Preadditive.isIso_neg`).

Bijective precomposition on a family detects an isomorphism when both endpoint identities
are finite sums of composites through its members
(`CategoryTheory.Preadditive.isIso_of_bijective_comp_of_sum_comp_eq_id`).

The direct sum of two morphisms, formed with any choice of binary biproducts, is an isomorphism if
and only if both morphisms are (`CategoryTheory.Preadditive.isIso_add_iff_of_isBilimit`). For
the chosen biproducts, `biprod.map f g` is an isomorphism if `f` and `g` are
(`CategoryTheory.Limits.isIso_biprod_map`), and `biprod.map f f' + biprod.map g g'` is one if
`f + g` and `f' + g'` are (`CategoryTheory.Preadditive.isIso_biprod_map_add_biprod_map`).
-/

public section

open CategoryTheory CategoryTheory.Limits

/-- The direct sum `f ⊞ g` of two isomorphisms is an isomorphism. This needs only zero morphisms,
and is the converse of `CategoryTheory.Limits.isIso_left_of_isIso_biprod_map` and
`CategoryTheory.Limits.isIso_right_of_isIso_biprod_map`. -/
instance CategoryTheory.Limits.isIso_biprod_map {C : Type*} [Category* C] [HasZeroMorphisms C]
    {X₁ X₂ Y₁ Y₂ : C} [HasBinaryBiproduct X₁ X₂] [HasBinaryBiproduct Y₁ Y₂] (f : X₁ ⟶ Y₁)
    (g : X₂ ⟶ Y₂) [IsIso f] [IsIso g] : IsIso (biprod.map f g) :=
  (biprod.mapIso (asIso f) (asIso g)).isIso_hom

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

/-- The direct sum `fst ≫ f₁ ≫ inl + snd ≫ f₂ ≫ inr` of two morphisms, between binary biproducts `b`
and `b'` of their sources and targets, is an isomorphism if and only if both morphisms are. -/
theorem isIso_add_iff_of_isBilimit {X₁ X₂ Y₁ Y₂ : C} {b : BinaryBicone X₁ X₂} (hb : b.IsBilimit)
    {b' : BinaryBicone Y₁ Y₂} (hb' : b'.IsBilimit) (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) :
    IsIso (b.fst ≫ f₁ ≫ b'.inl + b.snd ≫ f₂ ≫ b'.inr) ↔ IsIso f₁ ∧ IsIso f₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _⟩ ↦ ⟨b'.fst ≫ inv f₁ ≫ b.inl + b'.snd ≫ inv f₂ ≫ b.inr, ?_, ?_⟩⟩
  · obtain ⟨g, h₁, h₂⟩ := h
    refine ⟨⟨b'.inl ≫ g ≫ b.fst, ?_, ?_⟩, ⟨b'.inr ≫ g ≫ b.snd, ?_, ?_⟩⟩
    · simpa using congr(b.inl ≫ $h₁ ≫ b.fst)
    · simpa using congr(b'.inl ≫ $h₂ ≫ b'.fst)
    · simpa using congr(b.inr ≫ $h₁ ≫ b.snd)
    · simpa using congr(b'.inr ≫ $h₂ ≫ b'.snd)
  · simpa using IsBilimit.binary_total hb
  · simpa using IsBilimit.binary_total hb'

/-- If `f + g` and `f' + g'` are isomorphisms, so is the sum of `f ⊞ f'` and `g ⊞ g'`. -/
instance isIso_biprod_map_add_biprod_map {X₁ X₂ Y₁ Y₂ : C} [HasBinaryBiproduct X₁ X₂]
    [HasBinaryBiproduct Y₁ Y₂] (f g : X₁ ⟶ Y₁) (f' g' : X₂ ⟶ Y₂) [IsIso (f + g)]
    [IsIso (f' + g')] : IsIso (biprod.map f f' + biprod.map g g') := by
  have h : biprod.map f f' + biprod.map g g' = biprod.map (f + g) (f' + g') := by
    apply biprod.hom_ext <;> simp
  rw [h]
  infer_instance

end CategoryTheory.Preadditive
