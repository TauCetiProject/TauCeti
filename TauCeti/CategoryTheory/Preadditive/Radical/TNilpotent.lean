/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Functor.Factorizable
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.TNilpotent.Basic
public import TauCeti.CategoryTheory.Preadditive.Radical.Basic

/-!
# T-nilpotence of the Jacobson radical

Eventual factorizability of sequences of radical arrows forces the Jacobson radical
to be T-nilpotent. This is the T-nilpotence part of (5) implying (6) in D. Simson,
*On pure global dimension of locally finitely presented Grothendieck categories*,
Fund. Math. 96 (1977), Theorem 5.4, with arrows reversed.
-/

public section

open CategoryTheory Category

namespace TauCeti

variable {C : Type*} [Category* C] [Preadditive C]

/-- If every sequence of radical arrows is factorizable, the Jacobson radical is T-nilpotent. -/
theorem isTNilpotent_jacobsonRadicalIdeal_of_forall_isFactorizable
    (h : ∀ (c : ℕ → C) (f : ∀ i, c i ⟶ c (i + 1)), (∀ i, f i ∈ jacobsonRadical (c i) (c (i + 1))) →
      (Functor.ofSequence f).IsFactorizable) :
    (jacobsonRadicalIdeal C).toLeftMorphismIdeal.IsTNilpotent := by
  rw [LeftMorphismIdeal.isTNilpotent_iff]
  intro c f hf
  have hrad (i : ℕ) : f i ∈ jacobsonRadical (c i) (c (i + 1)) := by simpa using hf i
  obtain ⟨j, hj, hfac⟩ := (Functor.isFactorizable_iff.mp (h c f hrad)) 0
  obtain ⟨t, ht⟩ := hfac (j + 1) (j.le_add_right 1)
  let back : c (j + 1) ⟶ c j := t
  let q : c 0 ⟶ c j := (Functor.ofSequence f).map (homOfLE hj)
  have hq : q ≫ f j ≫ back = q := by
    rwa [← homOfLE_comp hj (j.le_add_right 1), Functor.map_comp,
      Functor.ofSequence_map_homOfLE_succ, assoc] at ht
  -- Radicality makes `𝟙 - f j ≫ back` invertible, so the composite it annihilates vanishes.
  have := mem_jacobsonRadical_iff_isIso_id_sub_comp_right.mp (hrad j) back
  have hz : q ≫ (𝟙 (c j) - f j ≫ back) = 0 ≫ (𝟙 (c j) - f j ≫ back) := by
    simp [Preadditive.comp_sub, hq]
  exact ⟨j, (cancel_mono _).mp hz⟩

end TauCeti
